import Graver.Mixed.Pivot
import Graver.Several.Gain
import Graver.Comparison.FromFlat

/-! # Restoration at counted lows -/
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Twin
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {B A : Family (Graver.Edge n)} {x c j v : Fin n}

theorem affine_restore (u : Velocity n) {S T : Finset (Fin n)} (sub : T ⊆ S) (four : T.card = 4)
    (D : Col n →ₗ[FieldAt n] Generic.V n) (form : ∀ i ∈ S, D (P i) = augment i u)
    (kill : ∀ e, onSet T e → u (loadRow e) = 0) (e : Graver.Edge n) (he : onSet S e) :
    u (loadRow e) = 0 := by
  let Q := dualize D + (dualize D).flip
  have val (i j) (hi : i ∈ S) (hj : j ∈ S) : Q (P i) (P j) = -pairRate i j u := by
    change P j (D (P i)) + P i (D (P j)) = _
    rw [add_comm,form _ hi,form _ hj,P_apply,P_apply]
    exact mixed i j u
  have zero (i j) (hi : i ∈ T) (hj : j ∈ T) : pairRate i j u = 0 := by
    rcases lt_trichotomy i j with lt|eq|gt
    · let a : Graver.Edge n := ⟨(i,j),lt⟩
      exact (pair_value a u).trans (kill a ⟨hi,hj⟩)
    · simp [pairRate,eq]
    rw [exchange]
    let a : Graver.Edge n := ⟨(j,i),gt⟩
    exact (pair_value a u).trans (kill a ⟨hj,hi⟩)
  have z : Q = 0 := by
    apply span_four T four
    intro i hi
    apply span_four T four
    intro j hj
    rw [val _ _ (sub hi) (sub hj),zero _ _ hi hj,neg_zero]
    rfl
  have eq := val _ _ he.1 he.2
  rw [z,pair_value] at eq
  exact neg_eq_zero.mp eq.symm

theorem restore (h : FirstFailure n) (b : Witness B)
    (low : valence B x = 5) (a : ¬ HasPivot B x)
    (other : valence B j = 5) (ne : j ≠ x) (inc : incl (without B x) A)
    {T : Finset (Fin n)} (sub : T ⊆ neighbors B j) (four : T.card = 4)
    (fix : ∀ e, onSet T e → (spatial n).spans A e)
    (e : Graver.Edge n) (he : onSet (neighbors B j) e) : (spatial n).spans A e := by
  by_cases pv : HasPivot B j
  · have gain := Several.pivot_gain h b other low ne (outside h b low a other) pv
    obtain ⟨f,hf,miss⟩ := no_four h b sub four
    have no : ¬ (spatial n).spans (without B x) f := by
      intro yes
      apply miss
      apply (retained_one b other (pair_old ⟨sub hf.1,sub hf.2⟩)).mp
      exact (spatial n).spans_mono (fun _ h => h.1) yes
    have inc' : incl (add (without B x) f) (plus B x j) := by
      rintro _ (g|rfl)
      · exact .inl g
      exact .inr ⟨sub hf.1,sub hf.2⟩
    have eq : spatial n (add (without B x) f) = spatial n (plus B x j) := by
      have up := (spatial n).mono inc'
      have := (spatial n).self_le (without B x) f
      unfold Spokes.Rank.spans at no
      omega
    have olde : oldPairs j e := pair_old he
    have sp := (in_close olde inc' eq (.inr he)).2
    have sp' := (spatial n).spans_mono
      (show incl (add (without B x) f) (add A f) from fun e g => g.imp (inc e) id) sp
    have up := (spatial n).mono (show incl (add A e) (add (add A f) e)
      from fun e g => g.imp .inl id)
    exact le_antisymm (up.trans_eq (sp'.trans (fix f hf))) ((spatial n).self_le _ _)
  by_contra bad
  obtain ⟨u,hu,one⟩ := separate bad
  obtain ⟨D,hD⟩ := twin_interpolation h b ne other low pv a u (vel_anti inc hu)
  have zero := affine_restore u sub four D (fun i hi => hD ⟨i,hi⟩)
    (fun f hf => (Submodule.mem_dualAnnihilator _).mp hu _
      ((Isolated.spans_iff (Zero.row false) _ _).mp (fix f hf))) e he
  exact one_ne_zero (one.symm.trans zero)

end Graver.Mixed
