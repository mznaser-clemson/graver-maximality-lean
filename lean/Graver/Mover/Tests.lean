import Graver.Mover.Transfer

/-! # The pair of residual rows and the test at a fixed neighbor -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Finset
open scoped Classical

structure Tests (I L : Type) [Field L] where
  x : Vec L
  e : I → Vec L
  a : I → Vec L
  D : I → Fin 3 → Vec L

namespace Tests
variable {I K L : Type} [Field K] [Field L] (S : Tests I L)

def b (u : I) (z : Vec L) := (z - S.e u) ⬝ᵥ S.a u
def R (u : I) (z : Vec L) := row (S.D u) (z-S.e u)
def OK (z y : Vec L) (t : L) := ∀ u, S.R u z ⬝ᵥ y + S.b u z * t = 0
def Exact (z : Vec L) := ∀ y, (∃ t, S.OK z y t) ↔ z ⬝ᵥ y = 0
def Good (u : I) := ∀ h, h ⬝ᵥ S.a u = 0 → row (S.D u) h = 0
def PropTo (u : I) := ∀ z, S.b u z = 0 → ∀ v, S.b v z = 0

structure Data : Prop where
  nz : ∀ v, S.e v ≠ 0
  restores : ∀ y, S.x ⬝ᵥ y = 0 → ∃ t, S.OK S.x y t
  coeff : ∀ v, S.a v ≠ 0 → S.b v S.x ≠ 0
  fixed : ∀ u, S.a u = 0 → ∀ z, Along (S.R u z) z
  mixed : ∀ u v z, Along (S.b v z • S.R u z - S.b u z • S.R v z) z

variable {S}

theorem data {f : Poly K →+* L} (inj : Function.Injective f)
    (nz : ∀ u, S.e u ≠ 0) (restores : ∀ y, S.x ⬝ᵥ y = 0 → ∃ t, S.OK S.x y t)
    (fresh : ∀ z j, Lift f z (S.x j) (z j))
    (old : ∀ z u j, Lift f z (S.e u j) (S.e u j) ∧ Lift f z (S.a u j) (S.a u j) ∧
      ∀ i, Lift f z (S.D u i j) (S.D u i j)) :
    S.Data := by
  have rowT (z u i) : Lift f z (S.R u S.x i) (S.R u z i) := Lift.dot
    (fun j => (fresh z j).sub (old z u j).1) (fun j => (old z u j).2.2 i)
  have bar (z u) : Lift f z (S.b u S.x) (S.b u z) := Lift.dot
    (fun j => (fresh z j).sub (old z u j).1) (fun j => (old z u j).2.1)
  have parallel (z r s) (h : ∀ i, Lift f z (r i) (s i)) (e : Along r S.x) : Along s z := by
    intro i j
    apply sub_eq_zero.mp
    exact (((h i).mul (fresh z j)).sub ((h j).mul (fresh z i))).zero inj
      (sub_eq_zero.mpr (e i j))
  refine ⟨nz,restores,?_,?_,?_⟩
  · intro u ne h
    apply ne
    funext j
    have eq := (bar (Pi.single j 1 + S.e u) u).zero inj h
    simpa [b] using eq
  · intro u zero z
    apply parallel _ _ _ (rowT z u)
    apply along_of_annihilates
    intro y hy
    obtain ⟨t,ok⟩ := restores y hy
    simpa [b,zero] using ok u
  intro u v z
  apply parallel z _ _ (fun i => ((bar z v).mul (rowT z u i)).sub ((bar z u).mul (rowT z v i)))
  apply along_of_annihilates
  intro y hy
  obtain ⟨t,ok⟩ := restores y hy
  change (S.b v S.x • S.R u S.x - S.b u S.x • S.R v S.x) ⬝ᵥ y = 0
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  linear_combination S.b v S.x * ok u - S.b u S.x * ok v

variable [CharZero L]

theorem Data.good_of_zero (H : S.Data) {v : I} (zero : S.a v = 0) : S.Good v :=
  along_zero (H.nz v) (fun z _ => H.fixed v zero z)

theorem Data.alternative (H : S.Data) : (∀ u, S.Good u) ∨
    ∃ u, S.a u ≠ 0 ∧ S.PropTo u := by
  by_cases h : ∀ u, S.Good u
  · exact .inl h
  push_neg at h
  obtain ⟨u,bad⟩ := h
  refine .inr ⟨u,fun zero => bad (H.good_of_zero zero),?_⟩
  intro w hw v
  by_contra ne
  apply bad
  apply along_zero (H.nz u)
  apply along_strip (D:=S.D u) w hw ne
  intro z hz nz i j
  have eq := H.mixed u v z i j
  unfold b R at eq
  simp only [hz,zero_smul,sub_zero,Pi.smul_apply,smul_eq_mul,mul_assoc] at eq
  exact mul_left_cancel₀ nz eq


omit [CharZero L] in
theorem PropTo.factor {u : I} (h : S.PropTo u) (ne : S.b u S.x ≠ 0) (v : I) :
    ∃ c : L, ∀ z, S.b v z = c * S.b u z := by
  refine ⟨S.b v S.x / S.b u S.x,fun z => ?_⟩
  let t := S.b u z / S.b u S.x
  have slide (i : I) :
      S.b i (z - t • (S.x-S.e u)) = S.b i z - t * (S.b i S.x - S.b i (S.e u)) := by
    simp only [b,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  have hu : S.b u (S.e u) = 0 := by simp [b]
  have eq := h _ (by rw [slide,hu,sub_zero,show t * S.b u S.x = S.b u z from div_mul_cancel₀ _ ne,sub_self]) v
  rw [slide,h _ hu v,sub_zero] at eq
  rw [sub_eq_zero.mp eq]
  unfold t
  ring

omit [CharZero L] in
theorem PropTo.outside {u v : I} (h : S.PropTo u) (ne : S.b u S.x ≠ 0)
    (off : S.b u (S.e v) ≠ 0) : S.a v = 0 := by
  obtain ⟨c,hc⟩ := h.factor ne v
  have z : c = 0 := (mul_eq_zero.mp (by rw [← hc];simp [b] : c * S.b u (S.e v) = 0)).resolve_right off
  funext i
  have k := hc (Pi.single i 1 + S.e v)
  rw [b,add_sub_cancel_right,single_dotProduct,one_mul,z,zero_mul] at k
  exact k

theorem Data.reduce (H : S.Data) {u : I} (prop : S.PropTo u) (ne : S.b u S.x ≠ 0)
    (v : I) : ∃ c r : L, (∀ z, S.b v z = c * S.b u z) ∧
      ∀ z, S.R v z - c • S.R u z = r • z := by
  obtain ⟨c,hc⟩ := prop.factor ne v
  let A := fun z => S.R v z - c • S.R u z
  have coeff (i) : ∃ a : L, ∃ d : Vec L, ∀ z, A z i = a + z ⬝ᵥ d := by
    refine ⟨-(S.e v ⬝ᵥ S.D v i) + c * (S.e u ⬝ᵥ S.D u i), S.D v i - c • S.D u i,fun z => ?_⟩
    simp only [A,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,R,row,sub_dotProduct,dotProduct_sub,dotProduct_smul]
    ring
  have aux (z) (nz : S.b u z ≠ 0) : Along (A z) z := by
    have k := H.mixed v u z
    rw [hc,mul_comm c,MulAction.mul_smul,← smul_sub] at k
    intro i j
    have e := k i j
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc] at e
    exact mul_left_cancel₀ nz e
  have allz (z : Vec L) : Along (A z) z := by
    by_cases h : S.b u z = 0
    · let y := S.x-S.e u
      have hit (t : L) (nt : t ≠ 0) : Along (A (z+t • y)) (z+t • y) := by
        apply aux
        unfold b at *
        rw [add_sub_right_comm,add_dotProduct,h,zero_add,smul_dotProduct,smul_eq_mul]
        exact mul_ne_zero nt ne
      intro i j
      obtain ⟨p,d,hi⟩ := coeff i
      obtain ⟨q,e,hj⟩ := coeff j
      have h₁ := hit 1 one_ne_zero i j
      have h₂ := hit 2 (by norm_num) i j
      have h₃ := hit 3 (by norm_num) i j
      simp only [hi,hj,add_dotProduct,smul_dotProduct,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul] at h₁ h₂ h₃ ⊢
      linear_combination 3 * h₁ - 3 * h₂ + h₃
    exact aux z h
  obtain ⟨r,hr⟩ := along_affine coeff allz
  exact ⟨c,r,hc,hr⟩


theorem Data.transfer (H : S.Data) {u : I} (prop : S.PropTo u) (ne : S.b u S.x ≠ 0)
    (ex : S.Exact S.x) (nx : S.x ≠ 0) {z : Vec L} (off : S.b u z ≠ 0) : S.Exact z := by
  choose c r hc hr using H.reduce prop ne
  have sub (v) (p y : Vec L) (t : L) (ok : S.R u p ⬝ᵥ y + S.b u p * t = 0) :
      S.R v p ⬝ᵥ y + S.b v p * t = r v * (p ⬝ᵥ y) := by
    have e := congrArg (fun q => q ⬝ᵥ y) (hr v p)
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at e
    rw [hc]
    linear_combination e + c v * ok
  have start (p : Vec L) (hp : S.b u p ≠ 0) (y : Vec L) :
      ∃ t, S.R u p ⬝ᵥ y + S.b u p * t = 0 :=
    ⟨-(S.R u p ⬝ᵥ y) / S.b u p,by rw [mul_div_cancel₀ _ hp,add_neg_cancel]⟩
  intro y
  constructor
  · rintro ⟨t,ok⟩
    by_contra hn
    have zero (v) : r v = 0 :=
      (mul_eq_zero.mp ((sub v z y t (ok u)).symm.trans (ok v))).resolve_right hn
    obtain ⟨j,nj⟩ := Function.ne_iff.mp nx
    change S.x j ≠ 0 at nj
    obtain ⟨t',ht⟩ := start S.x ne (Pi.single j 1)
    have m := (ex (Pi.single j 1)).mp ⟨t',fun v => by rw [sub v _ _ _ ht,zero,zero_mul]⟩
    exact nj (by simpa using m)
  intro hy
  obtain ⟨t,ht⟩ := start z off y
  exact ⟨t,fun v => by rw [sub v _ _ _ ht,hy,mul_zero]⟩

end Tests
end Graver.Mover
