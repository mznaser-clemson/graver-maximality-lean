import Graver.Distribution.Prune
noncomputable section
namespace Graver.Distribution
open Spokes Complete Finset
open scoped Classical
variable {n : ℕ} {A : Family (Edge n)} {v : Fin n} {S : Finset (Fin n)}

theorem all_free {H : Family (Edge n)} (sub : incl H A)
    (each : ∀ e, A e → ¬ H e → ∃ j, touches e j ∧
      spatial n A = spatial n (without A j) + valence A j) :
    spatial n A + size H = spatial n H + size A := by
  suffices aux : ∀ fuel : ℕ, ∀ T : Family (Edge n), incl H T → incl T A →
      spatial n A ≤ spatial n T + fuel → spatial n A + size T = spatial n T + size A from
    aux (spatial n A) H (fun _ h => h) sub (by omega)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h f ih =>
    intro T ht ta enough
    by_cases lt : spatial n T < spatial n A
    · obtain ⟨e,he,inc⟩ := (spatial n).augment (listing n) (by simp [listing]) lt
      have missing : ¬ T e := by
        intro hh
        have g := (spatial n).spans_of_mem hh
        unfold Spokes.Rank.spans at g
        omega
      have step := (spatial n).unit T e
      have larger : incl (add T e) A := by
        rintro g (h|rfl)
        · exact ta _ h
        exact he
      have next := ih (f-1) (by omega) (add T e) (fun g hg => .inl (ht _ hg)) larger (by omega)
      rw [grows missing] at next
      omega
    have full : incl A T := by
      intro e he
      apply Classical.byContradiction
      intro ne
      obtain ⟨j,hj,eq⟩ := each e he (fun g => ne (ht e g))
      let U := join (without A j) T
      have miss : ¬ U e := by rintro (m|m); exact m.2 hj; exact ne m
      have inc : incl (add U e) A := by
        rintro g ((m|m)|rfl)
        · exact m.1
        · exact ta _ m
        exact he
      have sm := size_mono inc
      rw [grows miss] at sm
      have increase := extend_size (spatial n) (without A j)
        (B:=U) (fun _ g => .inl g)
      have bound := (spatial n).mono (show incl T U from fun _ g => .inr g)
      have := partition A j
      omega
    have := size_mono full
    have := size_mono ta
    have := (spatial n).mono ta
    omega

theorem free_count (d : valence A v = 7) (gain : spatial n A = spatial n (without A v) + 6)
    (sub : S ⊆ neighbors A v)
    (free : ∀ j ∈ S, spatial n A = spatial n (without A j) + valence A j) : S.card ≤ 3 := by
  by_contra! big
  let T := neighbors A v \ S
  let H := keep A v T
  have val : valence H v = T.card := by
    rw [← card_neighbors,keep_neighbors sdiff_subset]
  have small : valence H v ≤ 3 := by
    rw [val,show T = neighbors A v \ S from rfl,card_sdiff sub,card_neighbors,d]
    omega
  have same : without H v = without A v := keep_old _ _ _
  have eq := restore small
  rw [same] at eq
  have num := partition H v
  rw [same] at num
  have fact : spatial n A + size H = spatial n H + size A := by
    apply all_free (fun _ m => m.1)
    intro e he ne
    by_contra! nope
    apply ne
    refine ⟨he,fun hv j jv hj => mem_sdiff.mpr ⟨?_,fun m => nope j hj (free j m)⟩⟩
    exact (One.graph_adj _ _ _).mpr ⟨jv.symm,e,he,hv,hj⟩
  have := partition A v
  omega

end Graver.Distribution
