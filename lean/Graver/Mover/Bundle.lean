import Graver.Mover.Tests
/-! # Residual tests extracted from the actual pinned graph -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Spokes Isolated Bridge Finset
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {A : Family (Edge n)} {T : Finset (Fin n)}
    {i k l v : Fin n} {s : FieldAt n}

abbrev others (A : Family (Edge n)) (k l : Fin n) := (neighbors A k).erase l
abbrev Other (A : Family (Edge n)) (k l : Fin n) := ↥(others A k l)

theorem rel_ne (h : v ≠ l) : rel v l ≠ 0 := fun e =>
  pos_ne h 0 (sub_eq_zero.mp (congrFun e 0))

theorem old_full {w : Loads n} (h : w ∈ Full A T) : w ∈ Full (without A k) T :=
  pinned_iff.mpr ⟨(pinned_iff.mp h).1,fun e he => (pinned_iff.mp h).2 e he.1⟩

theorem old_kept (H : Site A T i k l s) {w : Loads n} (h : w ∈ Full (without A k) T) :
    ∃ u ∈ kept A T i k, ∀ v ∈ Stack.remain i k, ∀ j, u (v,j) = w (v,j) := by
  let u : Loads n := fun p => if p.1 ∈ Stack.remain i k then w p else 0
  refine ⟨u,pinned_iff.mpr ⟨?_,?_⟩,fun v hv j => by simp [u,hv]⟩
  · rintro v (hv|hv) j
    · simp [u,hv]
    simp [u,(pinned_iff.mp h).1 v (.inr hv) j]
  intro e he
  have old := away.mp (H.old _ he.1)
  have p : e.val.1 ∈ Stack.remain i k :=
    (Stack.rest_iff _).mpr ⟨fun a => old (.inl a),fun a => he.2 (.inl a)⟩
  have q : e.val.2 ∈ Stack.remain i k :=
    (Stack.rest_iff _).mpr ⟨fun a => old (.inr a),fun a => he.2 (.inr a)⟩
  rw [bar_components]
  simpa only [bar_components,u,if_pos p,if_pos q] using (pinned_iff.mp h).2 e he

theorem rigid_bar (β : FieldAt n) (ψ : Vec (FieldAt n)) (l v w : Fin n) (y : Vec (FieldAt n)) :
    rel v w ⬝ᵥ (rigid β ψ l v y - rigid β ψ l w y) = 0 := by
  unfold rigid ratio rel
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm ψ (pos v),dotProduct_comm ψ (pos w)]
  ring

structure Bundle (A : Family (Edge n)) (T : Finset (Fin n)) (i k l : Fin n)
    (s : FieldAt n) where
  H : Site A T i k l s
  β : FieldAt n
  ψ : Vec (FieldAt n)
  U : Fin 3 → Loads n
  a : Loads n
  affine : s = ratio β ψ k l
  section_mem : ∀ j, U j ∈ kept A T i k
  kernel_mem : a ∈ kept A T i k
  section_eq : ∀ r j, U j (l,r) = if r = j then 1 else 0
  kernel_eq : ∀ j, a (l,j) = 0
  expand : ∀ w : kept A T i k, ∃ t : FieldAt n, ∀ p, w.val p =
    (∑ j, U j p * w.val (l,j)) + a p * t

namespace Bundle
variable (B : Bundle A T i k l s)

def F (v : Fin n) := rigid B.β B.ψ l v
def S : Tests (Other A k l) (FieldAt n) where
  x := rel k l
  e v := rel v.val l
  a v := vel B.a v.val
  D v j := vel (B.U j) v.val - B.F v.val (Pi.single j 1)

def mix (y : Vec (FieldAt n)) (t : FieldAt n) := (∑ j, y j • B.U j) + t • B.a

theorem mix_val (y : Vec (FieldAt n)) (t : FieldAt n) (p : Slot n) :
    B.mix y t p = (∑ j, B.U j p * y j) + B.a p * t := by
  simp [mix,Finset.sum_apply,mul_comm]

theorem mix_mem (y : Vec (FieldAt n)) (t : FieldAt n) :
    B.mix y t ∈ Full (without A k) T ∧ vel (B.mix y t) l = y := by
  refine ⟨full_keep (i:=i) (Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (B.section_mem j)) (Submodule.smul_mem _ _ B.kernel_mem)),?_⟩
  funext j
  simp [vel,mix_val,B.kernel_eq,B.section_eq]

include B in
theorem retained (v : Other A k l) : v.val ∈ Stack.remain i k := by
  obtain ⟨ne,e,he,_,m⟩ := (One.graph_adj _ _ _).mp (mem_erase.mp v.property).2
  exact (Stack.rest_iff _).mpr ⟨fun hi => away.mp (B.H.old e he) (hi ▸ m),ne.symm⟩

theorem split {w : Loads n} (h : w ∈ Full (without A k) T) :
    ∃ t, ∀ v : Other A k l, vel (B.mix (vel w l) t) v.val = vel w v.val := by
  obtain ⟨u,hu,eq⟩ := old_kept B.H h
  obtain ⟨t,ht⟩ := B.expand ⟨u,hu⟩
  refine ⟨t,fun v => funext fun j => ?_⟩
  have r := ht (v.val,j)
  have old := eq l ((Stack.rest_iff _).mpr ⟨B.H.li,B.H.lk⟩)
  have p := eq v.val (B.retained v) j
  simpa only [vel,mix_val,old,p] using r.symm


theorem residual (v : Other A k l) (h y : Vec (FieldAt n)) (t : FieldAt n) :
    h ⬝ᵥ (vel (B.mix y t) v.val - B.F v.val y) =
      row (B.S.D v) h ⬝ᵥ y + h ⬝ᵥ B.S.a v * t := by
  have eq (j) : B.F v.val (Pi.single j 1) =
      ratio B.β B.ψ v.val l • (Pi.single j 1 : Vec (FieldAt n)) + rel v.val l j • B.ψ := by
    simp [F,rigid]
  have hmix : h ⬝ᵥ vel (B.mix y t) v.val =
      (∑ j, h ⬝ᵥ vel (B.U j) v.val * y j) + h ⬝ᵥ vel B.a v.val * t := by
    simp only [vel,dotProduct,mix_val,Fin.sum_univ_three]
    ring
  rw [dotProduct_sub,hmix]
  rw [show row (B.S.D v) h ⬝ᵥ y = ∑ j, row (B.S.D v) h j * y j from rfl]
  simp only [S,row,dotProduct_sub,eq,dotProduct_add,dotProduct_smul,
    dotProduct_single,smul_eq_mul,mul_one]
  unfold F rigid
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,Fin.sum_univ_three]
  ring

theorem row_eval (v : Other A k l) (r : Fin n) (y : Vec (FieldAt n)) (t : FieldAt n) :
    rel r v.val ⬝ᵥ (vel (B.mix y t) v.val - B.F v.val y) =
      B.S.R v (rel r l) ⬝ᵥ y + B.S.b v (rel r l) * t := by
  rw [B.residual,Tests.R,Tests.b]
  have e : rel r l - B.S.e v = rel r v.val := by simp only [rel,S,sub_sub_sub_cancel_right]
  rw [e]

theorem restore {w : Loads n} (hw : w ∈ Full A T)
    (motion : vel w k = B.F k (vel w l)) :
    ∃ t, B.S.OK B.S.x (vel w l) t ∧
      ∀ v : Other A k l, vel (B.mix (vel w l) t) v.val = vel w v.val := by
  obtain ⟨t,ht⟩ := B.split (old_full hw)
  refine ⟨t,fun v => ?_,ht⟩
  change B.S.R v (rel k l) ⬝ᵥ vel w l + B.S.b v (rel k l) * t = 0
  rw [← B.row_eval,ht]
  have rigid_eq := rigid_bar B.β B.ψ l k v.val (vel w l)
  change rel k v.val ⬝ᵥ (B.F k (vel w l) - B.F v.val (vel w l)) = 0 at rigid_eq
  rw [← motion,dotProduct_sub] at rigid_eq
  have bar : rel k v.val ⬝ᵥ (vel w k - vel w v.val) = 0 := by
    obtain ⟨ne,e,he,hk,hv⟩ := (One.graph_adj _ _ _).mp (mem_erase.mp v.property).2
    have eq := (pinned_iff.mp hw).2 e he
    rw [bar_components] at eq
    rcases hk with hk|hk <;> rcases hv with hv|hv
    · exact (ne (hk.symm.trans hv)).elim
    · rwa [hk,hv] at eq
    · rw [hk,hv] at eq
      change rel v.val k ⬝ᵥ (vel w v.val - vel w k) = 0 at eq
      rwa [rel,← neg_sub,← neg_sub (vel w k),neg_dotProduct,dotProduct_neg,neg_neg] at eq
    · exact (ne (hk.symm.trans hv)).elim
  rw [dotProduct_sub] at bar ⊢
  linear_combination rigid_eq - bar

end Bundle
end Graver.Mover
