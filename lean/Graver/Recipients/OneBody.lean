import Graver.Recipients.PairRates

/-! The one-body alternative for a five-star with a single extra generator. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {F H : Family (Edge n)} {i a b : Fin n} {A B : Finset (Fin n)}
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    {Q : W →ₗ[FieldAt n] Form n} {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}

theorem six_cap (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ≠ a) (ib : i ∉ B) (dis : a ∉ B)
    (model : CrossModel F {a} B Q c d) (hb : b ∈ active c)
    (degree : valence F a = 5) :
    cofactor n (expansion F {a} B) ≤ cofactor n (without F a) + 6 := by
  let D := generator F {a} d b
  have eq : cofactor n (expansion F {a} B) = cofactor n D :=
    generator_rank h off (by simp [ia]) ib (by simp [dis]) model hb
  have inc : incl (without D a) (without F a) := by
    rintro e ⟨(m|⟨y,hy,_,_,_,t,_⟩),no⟩
    · exact ⟨m,no⟩
    exact (no (mem_singleton.mp (mem_filter.mp hy).1 ▸ t)).elim
  have ab : a ≠ b := fun eq => dis (eq.symm ▸ active_sub c hb)
  have near : (neighbors D a).card ≤ (insert b (neighbors F a)).card :=
    card_le_card (generator_neighbors ab)
  have bound := near.trans (card_insert_le _ _)
  rw [card_neighbors,card_neighbors,degree] at bound
  have := (cofactor n).mono inc
  have := extend_size (cofactor n) (without D a) (B:=D) (fun _ h => h.1)
  have := Graver.partition D a
  omega

theorem sparse_four (five : B.card = 5)
    (unique : ∀ e f, onSet B e → onSet B f → H e → H f → e = f) :
    ∃ T ⊆ B, T.card = 4 ∧ Sparse H T := by
  by_cases any : ∃ e, onSet B e ∧ H e
  · obtain ⟨e,m,h⟩ := any
    refine ⟨B.erase e.val.1,erase_subset _ _,by rw [card_erase_of_mem m.1,five],?_⟩
    intro f mf hf
    have eq := unique e f m ⟨(mem_erase.mp mf.1).2,(mem_erase.mp mf.2).2⟩ h hf
    subst f
    exact (mem_erase.mp mf.1).1 rfl
  obtain ⟨T,sub,cnt⟩ := exists_subset_card_eq (s:=B) (n:=4) (by omega)
  exact ⟨T,sub,cnt,fun e m h => any ⟨e,⟨sub m.1,sub m.2⟩,h⟩⟩

theorem single_shell (law : FlatFormula n) (closed : Closed H)
    (inc : incl F H) (degree : valence F a = 5)
    (upper : cofactor n H ≤ cofactor n (without F a) + 6)
    (five : B.card = 5) (near : B ⊆ neighbors H a)
    (unique : ∀ e f, onSet B e → onSet B f → H e → H f → e = f)
    (present : b ∈ shell H a) :
    cofactor n (without H a) = cofactor n (without F a) ∧
    incl (onSet (shell H a)) H ∧ 2 ≤ (neighbors F a ∩ shell H a).card := by
  have mono := (cofactor n).mono (show incl (without F a) (without H a)
    from fun _ h => ⟨inc _ h.1,h.2⟩)
  obtain ⟨T,sub,cnt,sparse⟩ := sparse_four five unique
  have slots' := slots (sub.trans near) sparse
  obtain ⟨D,hD,_⟩ := Deletion.Cone.covered_iff.mp present
  have pos : 0 < (Comparison.through H a).card := card_pos.mpr ⟨D,hD⟩
  have one : (Comparison.through H a).card = 1 := by
    by_contra bad
    have := loss_many law closed (show 2 ≤ (Comparison.through H a).card by omega)
    omega
  have loss := loss_single law closed one
  refine ⟨by omega,?_,?_⟩
  · have all (t) (ht : t ∈ shell H a) : t ∈ D := by
      obtain ⟨Y,hY,mem⟩ := Deletion.Cone.covered_iff.mp ht
      obtain ⟨R,hR⟩ := card_eq_one.mp one
      rw [hR,mem_singleton] at hY hD
      rwa [hD,← hY]
    exact fun e m => (Deletion.Cone.mem.mp (mem_filter.mp hD).1).2.2.1 e ⟨all _ m.1,all _ m.2⟩
  have small : (neighbors F a \ shell H a).card ≤ (vacant H a).card :=
    card_le_card (sdiff_subset_sdiff (neighbor_mono inc a) (Subset.refl _))
  have count := card_sdiff_add_card_inter (neighbors F a) (shell H a)
  rw [card_neighbors,degree] at count
  omega

end Graver.Recipients
