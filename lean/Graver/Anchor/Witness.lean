import Graver.Anchor.Strip
import Graver.Anchor.Unpin
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {S R T : Finset (Fin n)} {a b j k l z : Fin n}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

theorem pin_self {A : Family (Edge n)} {w : Loads n} (hw : w ∈ Full A T) (size : T.card = 3)
    (out : b ∉ T) (cl : ∀ a ∈ T, test w b a = 0) : vel w b = 0 := by
  let r := (equivFinOfCardEq size).symm
  let p : Option (Fin 3) → Fin n := fun q => Option.elim q b (fun i => (r i).val)
  have inj : Function.Injective p := by
    rintro (_|i) (_|d) eq
    · rfl
    · exact (out ((show (r d).val = b from eq.symm) ▸ (r d).property)).elim
    · exact (out ((show (r i).val = b from eq) ▸ (r i).property)).elim
    exact congrArg some (r.injective (Subtype.ext eq))
  apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (difference_det p inj)))
  rw [mulVec_zero]
  funext i
  have eq := cl (r i).val (r i).property
  rw [Mover.test,(full_iff.mp hw).2 _ (r i).property,sub_zero] at eq
  exact eq

theorem witness (h : FirstFailure n) (w : Witness B) (lo : Lows B S)
    (dis : Disjoint S T) (mb : b ∈ S) (mj : j ∈ S) (bj : b ≠ j)
    (off : j ∉ neighbors B b) (sub : T ⊆ neighbors B b)
    (size : T.card = 3) (cl : incl (onSet T) (W B b))
    (hk : k ∈ neighbors B b) (hl : l ∈ neighbors B b) (kl : k ≠ l) (kt : k ∉ T)
    (assumePair : ∀ u ∈ velocities (doubleDelete B b j), pairRate k z u = s * pairRate l z u) :
    ∃ u ∈ Full (pad B S T) T, omegaRow k l b s u ≠ 0 ∧ gap k l z s u = 0 := by
  obtain ⟨bk,e,he,eb,ek⟩ := (One.graph_adj _ _ _).mp hk
  have ej : ¬ touches e j := fun t => off ((One.graph_adj _ _ _).mpr ⟨bj,e,he,eb,t⟩)
  let D := Spokes.erase (without B j) e
  let F := join D (onSet T)
  have subD : incl (doubleDelete B b j) D := fun _ m =>
    ⟨⟨m.1.1,m.2⟩,fun eq => m.1.2 (eq.symm ▸ eb)⟩
  have old : ∀ g, onSet T g → (spatial n).spans (doubleDelete B b j) g := by
    rw [← strip_two]
    have ss : ({b,j} : Finset _) ⊆ S := by
      intro i mi
      simp only [mem_insert, mem_singleton] at mi
      rcases mi with rfl|rfl <;> assumption
    exact triangle w (fun i hi => lo i (ss hi)) (Disjoint.mono_left ss dis) cl
  have rank : spatial n F = spatial n D := (spatial n).join_spanned (listing n)
    (by simp [listing]) (fun g m => (spatial n).spans_mono subD (old _ m))
  have miss : ¬ (spatial n).spans F e := by
    intro eq
    have full : incl (without B j) (Spokes.add F e) :=
      fun _ m => (incl_erase_add _ _ _ m).imp .inl id
    have le := (spatial n).mono full
    unfold Spokes.Rank.spans at eq
    rw [eq,rank] at le
    have a := h.isolated (without B j) j (fun _ g => g.2)
    have d := h.isolated D j (fun _ g => g.1.2)
    have free := w.hereditary (show incl D B from fun _ g => g.1.1)
    have f := w.hereditary (show incl (without B j) B from fun _ g => g.1)
    have plus := size_mono (show incl (Spokes.add D e) (without B j) by
      intro g m
      rcases m with m|m
      · exact m.1
      subst g
      exact ⟨he,ej⟩)
    rw [grows (show ¬ D e from fun m => m.2 rfl)] at plus
    omega
  have ex : ∃ u ∈ Full F T, loadRow e ⬝ᵥ u ≠ 0 := by
    by_contra eq
    push_neg at eq
    exact miss (pin_spans size.ge (fun _ m => .inr m) eq)
  obtain ⟨u,hu,nz⟩ := ex
  have base := (full_iff.mp hu).1
  have subF : incl (doubleDelete B b j) F := fun _ m => .inl (subD _ m)
  have rest := vel_anti subF base
  have fixed (x) (mx : x ∈ neighbors B b) (nx : x ≠ k) : test u b x = 0 := by
    obtain ⟨bx,g,hg,tb,tx⟩ := (One.graph_adj _ _ _).mp mx
    have ng : g ≠ e := by
      intro ee
      subst g
      have ends : onSet ({b,k} : Finset _) e :=
        Mover.endpoints (p:=fun i => i ∈ ({b,k} : Finset _)) bk eb ek (by simp) (by simp)
      have bad := inside ends tx
      simp [Ne.symm bx,nx] at bad
    have gj : ¬ touches g j := fun t => off ((One.graph_adj _ _ _).mpr ⟨bj,g,hg,tb,t⟩)
    rw [test_eval _ bx tb tx]
    exact (pinned_iff.mp hu).2 _ (.inl ⟨⟨hg,gj⟩,ng⟩)
  have zero := pin_self hu size (fun t => Finset.disjoint_left.mp dis mb t)
    (fun i hi => fixed i (sub hi) (fun eq => kt (eq ▸ hi)))
  have ok : u ∈ Full (pad B S T) T := full_iff.mpr
    ⟨by rw [padded w lo dis cl]; exact vel_anti (double_sub mb mj) rest,(full_iff.mp hu).2⟩
  refine ⟨u,ok,?_,(gap_rate u).mpr (assumePair _ rest)⟩
  have kill := fixed l hl kl.symm
  rw [← test_eval _ bk eb ek] at nz
  rw [Mover.test,zero,zero_sub,dotProduct_neg,neg_eq_zero] at kill
  rw [Mover.test,zero,zero_sub,dotProduct_neg,Ne,neg_eq_zero] at nz
  change rel b k ⬝ᵥ vel u k - s * (rel b l ⬝ᵥ vel u l) ≠ 0
  rwa [kill,mul_zero,sub_zero]

end Graver.Anchor
