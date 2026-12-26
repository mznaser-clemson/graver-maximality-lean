import Graver.Recipients.RankThree

/-! Degree bounds on the two sides of a rank-three cross system. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ} {F : Family (Edge n)} {i a b : Fin n} {A B : Finset (Fin n)}
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    {Q : W →ₗ[FieldAt n] Form n} {c : B → FieldAt n}
    {d : W →ₗ[FieldAt n] DualCol n}

section Counts
variable (law : FlatFormula n) (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (dis : Disjoint A B)
    (model : CrossModel F A B Q c d) (two : 2 ≤ (active c).card)

include law h off ia ib dis model two

theorem live_high (five : B.card = 5) (ha : a ∈ A) (live : Live d a)
    (sparse : Sparse (expansion F A B) B) : 7 ≤ valence F a := by
  let H := expansion F A B
  have sub : active c ⊆ B ∩ shell H a := fun b hb => mem_inter.mpr ⟨active_sub c hb,
    (on_body law h off ia ib dis model two ha live hb).1⟩
  have count : 2 ≤ (Comparison.through H a).card :=
    two.trans ((card_le_card sub).trans (shell_slots sparse))
  have cap := loss_many (F:=H) law (cl_closed _) count
  have sl := slots (v:=a) (cross_subset (added F A B) dis ha) sparse
  obtain ⟨b,hb,ne⟩ := other_active two a
  have up := generated_cap (generator_sub (active_sub c hb))
    (generator_rank h off ia ib dis model hb) a
  have inc := card_le_card (generator_neighbors (F:=F) (A:=A) (d:=d) ne)
  have low := inc.trans (card_insert_le _ _)
  rw [card_neighbors,card_neighbors] at low
  unfold H at count cap
  omega

theorem dead_isolated (five : B.card = 5) (ha : a ∈ A) (zero : ¬ Live d a)
    (sparse : Sparse (expansion F A B) B) (degree : valence F a = 5) :
    (Comparison.through (expansion F A B) a).card = 0 ∧ neighbors F a = B := by
  let H := expansion F A B
  have sub : B ⊆ neighbors H a := cross_subset (added F A B) dis ha
  have sl := slots sub sparse
  obtain ⟨b,hb,ne⟩ := other_active two a
  have up := generated_cap (generator_sub (active_sub c hb))
    (generator_rank h off ia ib dis model hb) a
  have inc := card_le_card (generator_unchanged (F:=F) (A:=A) (d:=d) ne (.inr zero))
  rw [card_neighbors,card_neighbors] at inc
  have none : (Comparison.through H a).card = 0 := by
    by_contra nz
    by_cases single : (Comparison.through H a).card = 1
    · have cap := loss_single (F:=H) law (cl_closed _) single
      unfold H at *
      omega
    have count : 2 ≤ (Comparison.through H a).card := by omega
    have cap := loss_many (F:=H) law (cl_closed _) count
    unfold H at *
    omega
  refine ⟨none,?_⟩
  have cap := loss_none (F:=H) law (cl_closed _) none
  have small : (neighbors H a).card ≤ 5 := by
    rw [card_neighbors]
    unfold H at *
    omega
  have eq : neighbors F a = neighbors H a := eq_of_subset_of_card_le
    (neighbor_mono (enlarged _ _ _) _) (by rw [card_neighbors (B:=F),degree]; exact small)
  exact eq.trans (eq_of_subset_of_card_le sub (small.trans five.ge)).symm

theorem active_high (four : A.card = 4) (ha : a ∈ A)
    (no : (Comparison.through (expansion F A B) a).card = 0)
    (live : ∀ z ∈ A, z ≠ a → Live d z)
    (sparse : Sparse (expansion F A B) A) (hb : b ∈ active c) :
    8 ≤ valence F b := by
  let H := expansion F A B
  have sub : A.erase a ⊆ A ∩ shell H b := by
    intro z hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact mem_inter.mpr ⟨mem,(on_body law h off ia ib dis model two mem (live _ mem ne) hb).2⟩
  have count : 3 ≤ (Comparison.through H b).card := by
    have le := (card_le_card sub).trans (shell_slots sparse)
    rwa [card_erase_of_mem ha,four] at le
  have vacancy : 1 ≤ (vacant H b).card := by
    apply card_pos.mpr
    refine ⟨a,mem_sdiff.mpr ⟨reverse_subset (added _ _ _) dis (active_sub c hb) ha,?_⟩⟩
    intro bad
    obtain ⟨U,hU,au⟩ := Deletion.Cone.covered_iff.mp bad
    have m : U ∈ Comparison.through H a := mem_filter.mpr ⟨(mem_filter.mp hU).1,au⟩
    exact (card_pos.mpr ⟨U,m⟩).ne' no
  have cap := loss_many (F:=H) law (cl_closed _) (show 2 ≤ (Comparison.through H b).card by omega)
  obtain ⟨y,hy,ne⟩ := other_active two b
  have up := generated_cap (generator_sub (active_sub c hy))
    (generator_rank h off ia ib dis model hy) b
  have out : b ∉ A := fun mem => Finset.disjoint_left.mp dis mem (active_sub c hb)
  have inc := card_le_card (generator_unchanged (F:=F) (A:=A) (d:=d) ne (.inl out))
  rw [card_neighbors,card_neighbors] at inc
  unfold H at *
  omega

variable [FiniteDimensional (FieldAt n) W]
    {x : Col n} {M : B → W →ₗ[FieldAt n] DualCol n}

theorem rank_three_degrees (g : StackHyp A B x Q M) (eq : ∀ b, M b = c b • d)
    (rank : finrank (FieldAt n) (LinearMap.range d) = 3) (ha : a ∈ A)
    (degree : valence F a = 5) :
    neighbors F a = B ∧ (∀ z ∈ A, z ≠ a → 7 ≤ valence F z) ∧
      ∀ b ∈ active c, 8 ≤ valence F b := by
  obtain ⟨sa,sb⟩ := sparse_three h off ia ib dis g eq model rank
  have high := fun z (hz : z ∈ A) (live : Live d z) =>
    live_high law h off ia ib dis model two g.five hz live sb
  have zero : ¬ Live d a := fun live => (show ¬ 7 ≤ valence F a by omega) (high a ha live)
  obtain ⟨none,neigh⟩ := dead_isolated law h off ia ib dis model two g.five ha zero sb degree
  have live (z) (_ : z ∈ A) (ne : z ≠ a) := active_except g.four rank zero ne
  exact ⟨neigh,fun z hz ne => high _ hz (live z hz ne),
    fun _ hb => active_high law h off ia ib dis model two g.four ha none live sa hb⟩
end Counts

end Graver.Recipients
