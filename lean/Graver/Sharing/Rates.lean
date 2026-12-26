import Graver.Sharing.Degree
noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Module Stack Bridge Generic Spatial
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {x c v : Fin (n+1)}

theorem old_rates (low : valence B c = 5) (vc : v ∈ neighbors B c)
    (h : FirstFailure (n+1)) (w : Witness B) (small : loss B x c v ≤ 1) :
    ∃ u ∈ velocities B, (∃ e, onSet ((neighbors B c).erase v) e ∧ u (loadRow e) = 1) ∧
    ∀ i ∈ (neighbors B c).erase v, ∀ j ∈ (neighbors B c).erase v,
      -pairRate i j u ∈ Set.range (Isolated.renameField v) := by
  let S := (neighbors B c).erase v
  let H := doubleDelete B x v
  have sub := erase_subset v (neighbors B c)
  obtain ⟨e,he,miss⟩ := no_four h w sub (by rw [card_erase_of_mem vc,card_neighbors,low])
  have no : ¬ (spatial _).spans B e :=
    fun ok => miss ((retained_one w low (pair_old ⟨sub he.1,sub he.2⟩)).mp ok)
  obtain ⟨u,hu,one⟩ := separate no
  refine ⟨u,hu,⟨e,he,one⟩,?_⟩
  have old : incl (onSet S) (oldPairs v) :=
    fun _ hf => away.mpr fun hv => (mem_erase.mp (inside hf hv)).1 rfl
  have inc : incl (add H e) (Hplus B x c v) := by
    rintro f (hf|rfl)
    · exact .inl hf
    exact .inr he
  have eq : spatial _ (add H e) = spatial _ (Hplus B x c v) := by
    have m := (spatial _).mono inc
    have a := (spatial _).self_le H e
    have b : ¬ (spatial _).spans H e :=
      fun hz => no ((spatial _).spans_mono (fun _ a => a.1.1) hz)
    unfold Spokes.Rank.spans at b
    change spatial _ (Hplus B x c v) - spatial _ H ≤ 1 at small
    omega
  have off : incl (add H e) (oldPairs v) := by
    rintro f (hf|rfl)
    · exact away.mpr hf.2
    exact old _ he
  have val : ∀ f, add H e f → u (loadRow f) ∈ Set.range (Isolated.renameField v) := by
    rintro f (hf|rfl)
    · exact ⟨0,by rw [map_zero]; exact ((Submodule.mem_dualAnnihilator _).mp hu _
        (Submodule.subset_span ⟨f,hf.1.1,rfl⟩)).symm⟩
    exact ⟨1,by rw [map_one,one]⟩
  have aux (i j : Fin (n+1)) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
      -pairRate i j u ∈ Set.range (Isolated.renameField v) := by
    let f : Edge (n+1) := ⟨(i,j),lt⟩
    have mem : onSet S f := ⟨hi,hj⟩
    have sp := (in_close (old f mem) inc eq (.inr mem)).2
    obtain ⟨r,hr⟩ := old_eval v _ off u val f (old _ mem)
      ((Isolated.spans_iff (Zero.row false) _ _).mp sp)
    exact ⟨-r,by rw [map_neg,hr,← pair_value]⟩
  intro i hi j hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact aux i j hi hj lt
  · exact ⟨0,by simp [pairRate,eq]⟩
  rw [exchange]
  exact aux j i hj hi gt

end Graver.Sharing
