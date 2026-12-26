import Graver.Mover.Fixed
/-! # Transporting identities in the fresh coordinates -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Spokes Bridge Isolated Finset
open scoped Classical

variable {K L : Type} [Field K] [Field L]
abbrev Vec (L : Type) := Fin 3 → L
def Lift (f : Poly K →+* L) (z : Vec L) (a b : L) :=
  ∃ p : Poly K, f p = a ∧ eval₂ (f.comp C) z p = b

namespace Lift
variable {f : Poly K →+* L} {z : Vec L} {a b c d : L}

theorem add (h : Lift f z a b) (g : Lift f z c d) : Lift f z (a+c) (b+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,map_add _ _ _,eval₂_add _ _⟩

theorem sub (h : Lift f z a b) (g : Lift f z c d) : Lift f z (a-c) (b-d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p-q,map_sub _ _ _,eval₂_sub _ _ _⟩

theorem mul (h : Lift f z a b) (g : Lift f z c d) : Lift f z (a*c) (b*d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p*q,map_mul _ _ _,eval₂_mul _ _⟩

theorem zero (h : Lift f z a b) (inj : Function.Injective f) (e : a = 0) : b = 0 := by
  obtain ⟨p,rfl,rfl⟩ := h
  simp [inj (e.trans (map_zero _).symm)]

theorem dot {a b c d : Vec L} (h : ∀ i, Lift f z (a i) (b i))
    (g : ∀ i, Lift f z (c i) (d i)) : Lift f z (a ⬝ᵥ c) (b ⬝ᵥ d) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

theorem old (a : K) : Lift f z (f (C a)) (f (C a)) :=
  ⟨C a,rfl,eval₂_C _ _ _⟩

theorem coord (j : Fin 3) : Lift f z (f (X j)) (z j) :=
  ⟨X j,rfl,eval₂_X _ _ _⟩

end Lift

def Along (r x : Vec L) := ∀ i j, r i * x j = r j * x i

theorem along_of_annihilates {r x : Vec L}
    (h : ∀ y, x ⬝ᵥ y = 0 → r ⬝ᵥ y = 0) : Along r x := by
  intro i j
  let y : Vec L := Pi.single i (x j) - Pi.single j (x i)
  have e := h y (by simp [y,dotProduct_sub,mul_comm])
  simpa [y,dotProduct_sub,sub_eq_zero] using e



def row (D : Fin 3 → Vec L) (h : Vec L) : Vec L := fun j => h ⬝ᵥ D j

theorem along_scale {u v : Vec L} (h : Along u v) (ne : v ≠ 0) :
    ∃ c : L, u = c • v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change v i ≠ 0 at hi
  refine ⟨u i / v i,funext fun j => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (eq_div_iff hi).mpr (h j i)

theorem along_affine [CharZero L] {A : Vec L → Vec L} (coeff : ∀ i,
    ∃ a : L, ∃ d : Vec L, ∀ x, A x i = a + x ⬝ᵥ d)
    (along : ∀ x, Along (A x) x) :
    ∃ c : L, ∀ x, A x = c • x := by
  have lin (i : Fin 3) : ∃ e : L, ∀ x, A x i = e * x i := by
    obtain ⟨a,d,eq⟩ := coeff i
    obtain ⟨j,ne⟩ := exists_ne i
    have vanish (x : Vec L) (hi : x i = 0) (hj : x j ≠ 0) : A x i = 0 :=
      (mul_eq_zero.mp (by simpa [hi] using along x i j : A x i * x j = 0)).resolve_right hj
    have zs (k : Fin 3) (nk : k ≠ i) : a + d k = 0 := by
      have h := along (Pi.single k 1) i k
      simpa [eq,Pi.single_apply,nk.symm] using h
    have h₁ := zs j ne
    have a0 : a = 0 := by
      have hh := vanish (Pi.single j (1+1)) (by simp [Pi.single_apply,ne.symm]) (by simp)
      simp only [eq,single_dotProduct] at hh
      linear_combination 2 * h₁ - hh
    have d0 : d = Pi.single i (d i) := by
      funext k
      by_cases hk : k = i
      · subst k; simp
      simpa [a0,Pi.single_apply,hk] using zs k hk
    refine ⟨d i,fun x => ?_⟩
    rw [eq,a0,zero_add,show x ⬝ᵥ d = x i * d i from by conv => lhs; rw [d0,dotProduct_single]]
    exact mul_comm _ _
  choose c hc using lin
  refine ⟨c 0,fun x => funext fun j => ?_⟩
  have e := along (fun _ => 1) j 0
  simp [hc] at e
  simp [hc,e]


theorem along_strip [CharZero L] {D : Fin 3 → Vec L} {a b e r : Vec L}
    (w : Vec L) (ha : (w-e) ⬝ᵥ a = 0) (hb : (w-r) ⬝ᵥ b ≠ 0)
    (along : ∀ x : Vec L, (x-e) ⬝ᵥ a = 0 → (x-r) ⬝ᵥ b ≠ 0 →
      Along (row D (x-e)) x) :
    ∀ x : Vec L, (x-e) ⬝ᵥ a = 0 → Along (row D (x-e)) x := by
  intro x hx
  by_cases hz : (x-r) ⬝ᵥ b = 0
  · let y := w - x
    have ya : y ⬝ᵥ a = 0 := by
      unfold y
      simp only [sub_dotProduct] at *
      exact (sub_eq_zero.mp hx ▸ ha)
    have yb : y ⬝ᵥ b ≠ 0 := by
      unfold y
      simp only [sub_dotProduct] at *
      exact (sub_eq_zero.mp hz ▸ hb)
    have h (t : L) (ht : t ≠ 0) : Along (row D ((x + t • y) - e)) (x + t • y) := by
      apply along
      · rw [add_sub_right_comm,add_dotProduct,smul_dotProduct,ya,hx,smul_zero,add_zero]
      rw [add_sub_right_comm,add_dotProduct,smul_dotProduct,hz,zero_add,smul_eq_mul]
      exact mul_ne_zero ht yb
    intro i j
    have h₁ := h 1 one_ne_zero i j
    have h₂ := h 2 (by norm_num) i j
    have h₃ := h 3 (by norm_num) i j
    simp only [row,add_sub_right_comm,add_dotProduct,smul_dotProduct,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul] at h₁ h₂ h₃ ⊢
    linear_combination 3 * h₁ - 3 * h₂ + h₃
  exact along x hx hz

theorem transverse {e a : Vec L} (ne : e ≠ 0) :
    ∃ z : Vec L, z ⬝ᵥ a = 0 ∧ ¬ Along z e := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change e i ≠ 0 at hi
  obtain ⟨j,k,h,h',h''⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i <;> decide
  by_cases z : a j = 0
  · refine ⟨Pi.single j 1,by simp [z],fun g => hi ?_⟩
    simpa [Pi.single_apply,h] using g j i
  refine ⟨Pi.single k (a j) - Pi.single j (a k),by simp [sub_dotProduct,mul_comm],fun g => ?_⟩
  have eq := g k i
  simp [Pi.single_apply,h,h',h''.symm,z,hi] at eq

theorem along_zero [CharZero L] {e a : Vec L} {D : Fin 3 → Vec L} (ne : e ≠ 0)
    (along : ∀ x, (x-e) ⬝ᵥ a = 0 → Along (row D (x-e)) x) :
    ∀ h, h ⬝ᵥ a = 0 → row D h = 0 := by
  have vanish (h : Vec L) (ha : h ⬝ᵥ a = 0) (off : ¬ Along h e) : row D h = 0 := by
    have k := along (h+e) (by simpa using ha)
    have j := along ((2:L) • h + e) (by simp [smul_dotProduct,ha])
    apply Classical.byContradiction
    intro nz
    have ne' : (2:L) • (row D h) ≠ 0 := smul_ne_zero (by norm_num : (2:L) ≠ 0) nz
    have eq : row D ((2:L) • h) = (2:L) • row D h := by funext i;simp [row,smul_dotProduct]
    rw [add_sub_cancel_right,eq] at j
    rw [add_sub_cancel_right] at k
    obtain ⟨r,hr⟩ := along_scale (u:=h+e) (v:=row D h)
      (fun i l => by simpa [mul_comm] using k l i) nz
    obtain ⟨s,hs⟩ := along_scale (u:=(2:L) • h + e) (v:=(2:L) • row D h)
      (fun i l => by simpa [mul_comm] using j l i) ne'
    have hh : h = (s*2-r) • row D h := by
      rw [sub_smul,← smul_smul,← hs,← hr]
      simp [two_smul]
    have he : e = (r-(s*2-r)) • row D h := by
      rw [sub_smul,← hr,← hh,add_sub_cancel_left]
    apply off
    rw [hh,he]
    intro i l
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h ha
  by_cases t : Along h e
  · obtain ⟨z,hz,nz⟩ := transverse (a:=a) ne
    have u := vanish z hz nz
    have w := vanish (z+h) (by rw [add_dotProduct,hz,ha,zero_add]) (by
      intro g
      apply nz
      intro i l
      have eq := g i l
      simp only [Pi.add_apply] at eq
      linear_combination eq - t i l)
    funext i
    have h₁ : z ⬝ᵥ D i = 0 := congrFun u i
    have h₂ : (z+h) ⬝ᵥ D i = 0 := congrFun w i
    rw [add_dotProduct,h₁,zero_add] at h₂
    exact h₂
  exact vanish h ha t

theorem row_vanish {D : Fin 3 → Vec L} {a h : Vec L}
    (ann : ∀ z, z ⬝ᵥ a = 0 → row D z = 0)
    (y : Vec L) (t : L) (test : row D h ⬝ᵥ y + h ⬝ᵥ a * t = 0)
    (nz : a ≠ 0 → h ⬝ᵥ a ≠ 0) :
    ∀ z : Vec L, row D z ⬝ᵥ y + z ⬝ᵥ a * t = 0 := by
  intro z
  by_cases ha : a = 0
  · rw [ann z (by simp [ha]),ha]
    simp
  have aux := ann ((h ⬝ᵥ a) • z - (z ⬝ᵥ a) • h)
    (by simp [sub_dotProduct,smul_dotProduct,mul_comm])
  have eq : (h ⬝ᵥ a) • row D z - (z ⬝ᵥ a) • row D h = 0 := by
    rw [← aux]
    funext i
    simp [row,sub_dotProduct,smul_dotProduct]
  have e := congrArg (fun x => x ⬝ᵥ y) eq
  simp only [sub_dotProduct,smul_dotProduct,zero_dotProduct,smul_eq_mul] at e
  apply mul_left_cancel₀ (nz ha)
  linear_combination e + (z ⬝ᵥ a) * test

end Graver.Mover
