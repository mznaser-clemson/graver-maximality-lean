import Graver.Mover.Install
/-! # Forcing a fixed neighbor in the low-loss case -/
noncomputable section
namespace Graver.Mover
open Matrix Spokes Isolated Bridge Finset Module Complete
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {A : Family (Edge n)} {T : Finset (Fin n)}
    {i k l : Fin n} {s : FieldAt n}

theorem other_count (A : Family (Edge n)) (k l : Fin n) :
    spatial n A ≤ spatial n (without A k) + (others A k l).card + 1 := by
  have a := extend_size (spatial n) (without A k) (B:=A) (fun _ h => h.1)
  have b := partition A k
  unfold others
  by_cases m : l ∈ neighbors A k
  · rw [card_erase_of_mem m,card_neighbors];omega
  rw [erase_eq_of_not_mem m,card_neighbors];omega

namespace Bundle
variable (B : Bundle A T i k l s)

theorem outside (size : 4 ≤ (others A k l).card)
    {u : Other A k l} (ne : B.S.a u ≠ 0) :
    ∃ v, B.S.b u (B.S.e v) ≠ 0 := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin 3)) ≤ Fintype.card (Other A k l) by
      simpa only [Fintype.card_option,Fintype.card_fin,Fintype.card_coe] using size)
  let p : Option (Fin 3) → Fin n := fun j => (q j).val
  have inj : Function.Injective p := Subtype.val_injective.comp q.injective
  by_contra! h
  have eq (j) : rel (p j) u.val ⬝ᵥ B.S.a u = 0 := by
    have g := h (q j)
    change (rel (p j) l - rel u.val l) ⬝ᵥ B.S.a u = 0 at g
    rw [rel,rel,sub_sub_sub_cancel_right] at g
    exact g
  apply ne
  apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (difference_det p inj)))
  rw [mulVec_zero]
  funext j
  change rel (p none) (p (some j)) ⬝ᵥ B.S.a u = 0
  rw [show rel (p none) (p (some j)) = rel (p none) u.val - rel (p (some j)) u.val from
    by simp only [rel,sub_sub_sub_cancel_right],sub_dotProduct,eq,eq,sub_zero]

theorem clique (data : B.S.Data) (im : Image A T k l s) (g : ∀ u, B.S.Good u) :
    ∀ w ∈ Full A T, ∀ u v : Other A k l, test w u.val v.val = 0 := by
  intro w hw u v
  obtain ⟨z,y⟩ := (im _ _).mp ⟨w,hw,rfl,rfl⟩
  obtain ⟨t,ok,eq⟩ := B.restore hw (by rw [F,rigid,y,zero_smul,add_zero,← B.affine,z])
  rw [test,← eq u,← eq v,B.good data (g u) ok,B.good data (g v) ok]
  exact rigid_bar _ _ _ _ _ _

theorem no_smaller (ext : Comparison.XandV) (h : FirstFailure n) (size : T.card = 3)
    (v : Other A k l) {R : Finset (Fin n)} (oldR : R ⊆ Stack.remain i k)
    (nz : ratio B.β B.ψ v.val l ≠ 0)
    (im : Image (patch (without A k) v.val R) T v.val l (ratio B.β B.ψ v.val l)) :
    False := by
  have cl : incl (onSet T) (without A k) := fun e he =>
    ⟨B.H.clique _ he,fun t => ((Stack.rest_iff _).mp (B.H.inside (inside he t))).2 rfl⟩
  exact (B.all_others v (fun _ he => B.H.old _ he.1) (fun _ he => away.mpr he.2) cl
    size (fun m => ((Stack.rest_iff _).mp (oldR m)).1 rfl)
    (fun m => ((Stack.rest_iff _).mp (oldR m)).2 rfl) nz im).no_image ext h

theorem one_at_fixed (ext : Comparison.XandV) (h : FirstFailure n) (size : T.card = 3)
    (v : Other A k l) (fixed : Fixed A T k l v.val B.β B.ψ)
    (nz : ratio B.β B.ψ v.val l ≠ 0) : B.β = 1 := by
  by_contra ne
  exact B.no_smaller ext h size v (singleton_subset_iff.mpr
    ((Stack.rest_iff _).mpr ⟨B.H.li,B.H.lk⟩)) nz (B.mate_image v fixed ne)

theorem not_four (ext : Comparison.XandV) (h : FirstFailure n) (size : T.card = 3)
    (data : B.S.Data) (im : Image A T k l s)
    (valid : ∀ v : Other A k l, Fixed A T k l v.val B.β B.ψ → ratio B.β B.ψ v.val l ≠ 0)
    (b : spatial n A ≤ spatial n (without A k) + 4) : False := by
  have lo := other_count A k l
  have low : spatial n (without A k) + 4 ≤ spatial n A := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ n => exact loss_four B.H
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (others A k l).card by omega)
  have zero (u : Other A k l) : B.S.a u = 0 := by
    change vel B.a u.val = 0
    rw [B.kernel_zero b]
    rfl
  have fixed := B.fixed data (zero ⟨v,hv⟩)
  have one := B.one_at_fixed ext h size _ fixed (valid _ fixed)
  have nx : B.S.x ≠ 0 := rel_ne B.H.lk.symm
  apply norm_ne nx
  apply (B.exact im one B.S.x).mp
  refine ⟨0,fun u => ?_⟩
  rw [Tests.R,data.good_of_zero (zero u) _ (by simp [zero]),zero_dotProduct,mul_zero,add_zero]

end Bundle
theorem loss_six (ext : Comparison.XandV) (h : FirstFailure n) {G : Family (Edge n)}
    (H : Site (W G i) T i k l s) (size : T.card = 3) (im : Image (W G i) T k l s)
    (ns : s ≠ 0) :
    spatial n (without (W G i) k) + 6 ≤ spatial n (W G i) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    by_contra! small
    obtain ⟨B,data,old⟩ := assemble H (by omega)
    have cp : Couples (W G i) T k l s := fun w hw => ((im _ _).mp ⟨w,hw,rfl,rfl⟩).1
    have valid (v : Other (W G i) k l) (fixed : Fixed (W G i) T k l v.val B.β B.ψ) :
        ratio B.β B.ψ v.val l ≠ 0 :=
      fixed_nonzero H cp ns B.affine old (mem_erase.mp v.property).1
        ((Stack.rest_iff _).mp (B.retained v)).2 fixed
    have five := B.not_four ext h size data im valid
    rcases data.alternative with good|⟨u,ne,prop⟩
    · exact five (clique_small H (B.clique data im good))
    have count : 4 ≤ (others (W G i) k l).card := by
      have bound := other_count (W G i) k l
      by_contra! fail
      exact five (by omega)
    obtain ⟨v,hv⟩ := B.outside count ne
    have coeff := data.coeff u ne
    have fixed := B.fixed data (prop.outside coeff hv)
    have nz := valid _ fixed
    have one := B.one_at_fixed ext h size v fixed nz
    have ex := data.transfer prop coeff (B.exact im one) (rel_ne H.lk.symm) hv
    exact B.no_smaller ext h size v (fun r hr => B.retained ⟨r,hr⟩) nz
      (B.rim_image v fixed ex)

end Graver.Mover
