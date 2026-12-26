import Graver.FlatProof.Ears

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem unchanged (i : Fin n) (m : i ∉ active G) :
    cost (join F G) i ≤ cost F i := by
  let U := without (join F G) i
  have sub : incl (join F G) (join F U) := by
    rintro e (h|h)
    · exact .inl h
    exact .inr ⟨.inr h,fun t => m (has.mpr ⟨e,h,t⟩)⟩
  have meetF : incl (without F i) (meet F U) := fun _ h => ⟨h.1,.inl h.1,h.2⟩
  have a := (cofactor n).mono sub
  have b := (cofactor n).mono meetF
  have c := (cofactor n).submod F U
  unfold U at *
  unfold cost
  omega

theorem tight_grow (tight : Tight F) (two : 2 ≤ (active F ∩ active G).card)
    (step : cofactor n (join F G) + 1 = cofactor n F + size G)
    (each : ∀ e, G e → cofactor n (join F (Spokes.erase G e)) =
      cofactor n F + size (Spokes.erase G e)) : Tight (join F G) := by
  have at_label (i) : cost (join F G) i + (if i ∈ active G then 1 else 0) ≤
      cost F i + valence G i := by
    by_cases m : i ∈ active G
    · rw [if_pos m]
      obtain ⟨e,he,ti⟩ := has.mp m
      have eq := joined_sub (each _ he) (show incl (without F i) F from fun _ h => h.1)
        (show incl (without G i) (Spokes.erase G e) from fun _ h =>
          ⟨h.1,fun t => h.2 (t ▸ ti)⟩)
      have del : without (join F G) i = join (without F i) (without G i) := by
        funext f
        apply propext
        simp only [join,without,removeVertex]
        tauto
      have cf := cost_eq F i
      have cj := cost_eq (join F G) i
      rw [del,eq] at cj
      have d := Graver.partition G i
      omega
    rw [if_neg m,add_zero]
    exact (unchanged i m).trans (Nat.le_add_right _ _)
  have le := sum_le_sum (s:=univ) (fun i _ => at_label i)
  rw [sum_add_distrib,sum_add_distrib,handshake,← sum_filter] at le
  simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at le
  have cov := card_union_add_card_inter (active F) (active G)
  unfold Tight at *
  rw [active_join]
  omega

theorem more_edges (inc : incl G F) (p : F e) (q : ¬ G e) : size G < size F := by
  have sub : incl (add G e) F := fun _ h => h.elim (inc _) (fun t => t ▸ p)
  have h := size_mono sub
  rwa [grows q] at h

/-- If a maximal tight union of ears is proper, the complement has
additive rank. Otherwise a minimal interacting set supplies a new ear. -/
theorem tight_or_split (cyc : Cyclic F) (ne : ∃ e, F e) :
    Tight F ∨ ∃ A D, F = join A D ∧ size A < size F ∧ size D < size F ∧
      (∃ e, A e) ∧ (∃ e, D e) ∧ cofactor n (join A D) = cofactor n A + cofactor n D := by
  let pool := univ.filter (fun A : Family (Graver.Edge n) =>
    incl A F ∧ (∃ e, A e) ∧ Tight A)
  have ex : pool.Nonempty := by
    obtain ⟨A,hA⟩ := first_piece cyc ne
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  obtain ⟨A,hA,maximal⟩ := exists_max_image pool size ex
  obtain ⟨sub,nonempty,tight⟩ := (mem_filter.mp hA).2
  by_cases equal : F = A
  · exact .inl (equal.symm ▸ tight)
  let D : Family (Graver.Edge n) := fun e => F e ∧ ¬ A e
  have dn : ∃ e, D e := by
    by_contra bad
    apply equal
    funext e
    exact propext ⟨fun h => Classical.byContradiction (fun no => bad ⟨e,h,no⟩),sub e⟩
  have eq : F = join A D := by
    funext e
    apply propext
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun no => ⟨h,no⟩),
      fun h => h.elim (sub _) And.left⟩
  right
  refine ⟨A,D,eq,?_,?_,nonempty,dn,?_⟩
  · obtain ⟨e,h,m⟩ := dn
    exact more_edges sub h m
  · obtain ⟨e,h⟩ := nonempty
    exact more_edges (fun _ m => m.1) (sub _ h) (fun g => g.2 h)
  apply le_antisymm (union_bound _ _)
  apply le_of_not_gt
  intro link
  obtain ⟨Z,inc,⟨e,he⟩,two,step,each⟩ := next_piece link
  have mem : join A Z ∈ pool := mem_filter.mpr ⟨mem_univ _,fun f m =>
    m.elim (sub _) (fun z => (inc _ z).1),⟨e,.inr he⟩,tight_grow tight two step each⟩
  exact (not_lt_of_ge (maximal _ mem))
    (more_edges (fun _ h => .inl h) (.inr he) (inc _ he).2)

/-- A split induction with a one-unit mark on low vertices replaces
the component-counting part of the ear argument. -/
theorem score (cyc : Cyclic F) (ne : ∃ e, F e) : Score F := by
  suffices aux : ∀ d, ∀ A : Family (Graver.Edge n), size A = d → Cyclic A →
      (∃ e, A e) → Score A from aux _ F rfl cyc ne
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A sizeA c m
    rcases tight_or_split c m with tight|⟨B,D,eq,b,d,nb,nd,split⟩
    · exact score_of_tight c m tight
    rw [eq] at c ⊢
    apply split_score split
    · exact ih _ (b.trans_eq sizeA) _ rfl (split_cyclic c split) nb
    rw [flip] at c split
    rw [add_comm] at split
    exact ih _ (d.trans_eq sizeA) _ rfl (split_cyclic c split) nd

theorem low_drop (n : ℕ) : LowDrop n :=
  fun _ _ ne cyc => score_low cyc ne (score cyc ne)

theorem formula_of_doubleV (dv : DoubleV) (n : ℕ) : FlatFormula n :=
  (low_drop n).of_doubleV dv

theorem formula_of_cover (cover : BodyAtEach n) : FlatFormula n :=
  (low_drop n).of_cover cover

end Graver.FlatProof
