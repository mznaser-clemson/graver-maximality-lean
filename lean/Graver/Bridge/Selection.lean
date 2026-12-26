import Graver.Bridge.GraphLoss

/-! Restoration tests on an actual pinned graph. -/
noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset
open Graver.Placement Realization
variable {n : ℕ} {U X : Finset (Fin n)} {A F : Family (Edge n)}
  {v : Fin n} {p : Slot n → ℝ}

theorem test_value (e : BasisAt p U X A) (i v : Fin n) (s : Three) :
    test e i (columnAt p v) s = ∑ k : Fin 3, (p (v,k) - p (i,k)) * (e s).val (i,k) := by
  have eq (j : Fin 3) :
      test e i (columnAt p v) (Pi.single j 1) =
      ∑ k : Fin 3, (p (v,k) - p (i,k)) * (e (Pi.single j 1)).val (i,k) := by
    change Divisor.testRows p (fun x => (e x).val) (slots i) (columnAt p v) ⬝ᵥ Pi.single j 1 = _
    simp [Divisor.testRows,columnAt,Divisor.point,Divisor.selectSlots,slots,vec3_dotProduct,Fin.sum_univ_three]
  have decomp : ∑ j, s j • (Pi.single j (1 : ℝ) : Three) = s := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← decomp]
  conv => rhs; arg 2; ext j; rhs; rw [← decomp]
  simp only [map_sum,map_smul,smul_eq_mul,eq,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply,Pi.smul_apply,Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem rate_formula (p w : Slot n → ℝ) (f : Edge n) :
    (Divisor.Equation.distance (slots f.val.1) (slots f.val.2)).linear p w =
      2 * ∑ k, (p (f.val.1,k) - p (f.val.2,k)) * (w (f.val.1,k) - w (f.val.2,k)) := by
  simp [Divisor.Equation.linear,Divisor.Equation.proj,slots,
    ContinuousLinearMap.sum_apply,Finset.mul_sum,mul_assoc]

theorem restored_mem (e : BasisAt p (U.erase v) X (without F v)) (s : Three)
    (kill : ∀ i ∈ neighbors F v, test e i (columnAt p v) s = 0) :
    (e s).val ∈ Divisor.pinnedKernel (equations U (insert v X) F) p := by
  have old := Divisor.mem_pinnedKernel.mp (e s).property
  have zero (k : Fin 3) : (e s).val (v,k) = 0 :=
    old ⟨.inl (v,k),.inl (by simp)⟩
  rw [Divisor.mem_pinnedKernel]
  rintro ⟨j|f,h⟩
  · change j.1 ∉ U ∨ j.1 ∈ insert v X at h
    have row : j.1 ∉ U.erase v ∨ j.1 ∈ X := by
      simp only [mem_erase,mem_insert] at *
      tauto
    exact old ⟨.inl j,row⟩
  · change F f at h
    by_cases t : touches f v
    · have adj (i) (ne : i ≠ v) (hi : touches f i) : i ∈ neighbors F v :=
        (One.graph_adj _ _ _).mpr ⟨Ne.symm ne,f,h,t,hi⟩
      change (Divisor.Equation.distance (slots f.val.1) (slots f.val.2)).linear p (e s).val = 0
      rw [rate_formula]
      have ne := f.property.ne
      rcases t with t|t
      · have a := kill f.val.2 (adj _ (by omega) (.inr rfl))
        rw [test_value] at a
        simp only [t,zero,zero_sub,mul_neg,sum_neg_distrib,a,neg_zero,mul_zero]
      · have a := kill f.val.1 (adj _ (by omega) (.inl rfl))
        rw [test_value] at a
        rw [t]
        simp only [zero,sub_zero]
        have eq (k : Fin 3) : p (f.val.1,k) - p (v,k) = -(p (v,k) - p (f.val.1,k)) := by ring
        simp only [eq,neg_mul,sum_neg_distrib,a,neg_zero,mul_zero]
    · exact old ⟨.inr f,⟨h,t⟩⟩


def restoredSpace (e : BasisAt p (U.erase v) X (without F v)) : Submodule ℝ Three :=
  (Divisor.pinnedKernel (equations U (insert v X) F) p).comap
    ((Divisor.pinnedKernel (equations (U.erase v) X (without F v)) p).subtype.comp e.toLinearMap)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem restored_bound (gen : AlgebraicIndependent ℚ p) (sub : incl F (onSet U))
    (hv : v ∈ U) (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (inside : X ⊆ U.erase v) (big : 3 ≤ X.card) (clique : incl (onSet (insert v X)) F)
    (e : BasisAt p (U.erase v) X (without F v)) :
    finrank ℝ (restoredSpace e) ≤ 1 := by
  have inc : insert v X ⊆ U := insert_subset hv (fun _ h => (mem_erase.mp (inside h)).2)
  have size := card_le_card (subset_insert v X)
  have d := kernel_dim gen inc (le_trans big size) clique sub
  let D := Divisor.pinnedKernel (equations U (insert v X) F) p
  let V := Divisor.pinnedKernel (equations (U.erase v) X (without F v)) p
  let f : restoredSpace e →ₗ[ℝ] D :=
    ((V.subtype.comp e.toLinearMap).comp (restoredSpace e).subtype).codRestrict _
      (fun x => x.property)
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun x : D => x.val) h)))
  have ht : finrank ℝ (restoredSpace e) ≤ finrank ℝ D :=
    LinearMap.finrank_le_finrank_of_injective inj
  exact ht.trans (d.trans line).le


set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem choose_at_vertex (gen : AlgebraicIndependent ℚ p) (sub : incl F (onSet U))
    (hv : v ∈ U) (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (inside : X ⊆ U.erase v) (big : 3 ≤ X.card) (clique : incl (onSet (insert v X)) F)
    (e : BasisAt p (U.erase v) X (without F v)) :
    ∃ i ∈ neighbors F v, ∃ j ∈ neighbors F v,
      IndependentAt (test e i) (test e j) (columnAt p v) := by
  let T := fun i : ↥(neighbors F v) =>
    Divisor.testRows p (fun x => (e x).val) (slots i.val) (columnAt p v)
  have b := restored_bound gen sub hv line inside big clique e
  have d (s) (h : ∀ i, T i ⬝ᵥ s = 0) : s ∈ restoredSpace e :=
    restored_mem e s (fun i hi => h ⟨i,hi⟩)
  obtain ⟨i,j,ij⟩ := Divisor.choose_tests T _ b d
  refine ⟨i.val,i.property,j.val,j.property,?_⟩
  unfold IndependentAt test
  rw [← test_eval,← test_eval]
  exact ij

theorem test_homogeneous (e : BasisAt p U X A) (i : Fin n) (z : Vec) (s : Three) :
    test e i z s = ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * (e s).val (i,k) := by
  have eq (j : Fin 3) :
      test e i z (Pi.single j 1) =
      ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * (e (Pi.single j 1)).val (i,k) := by
    change Divisor.testRows p (fun x => (e x).val) (slots i) z ⬝ᵥ Pi.single j 1 = _
    rw [dotProduct_single,mul_one]
    rfl
  have decomp : ∑ j, s j • (Pi.single j (1 : ℝ) : Three) = s := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← decomp]
  conv => rhs; arg 2; ext j; rhs; rw [← decomp]
  simp only [map_sum,map_smul,smul_eq_mul,eq,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply,Pi.smul_apply,Finset.mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 900000 in
theorem graph_loss_of_restored (gen : AlgebraicIndependent ℚ p) (sub : incl F (onSet U))
    (hv : v ∈ U) (line : finrank (FieldAt n) (Motions F (onSet U)) = 1)
    (inside : X ⊆ U.erase v) (big : 3 ≤ X.card) (clique : incl (onSet (insert v X)) F)
    (H : Realization p (U.erase v) X (without F v)) (base : H.G (columnAt p v))
    (spokes : ∀ z, H.G z → ∀ i ∈ neighbors F v,
      ∑ k : Fin 3, (z k.castSucc - z 3 * p (i,k)) * (H.g z).val (i,k) = 0)
    (vary : ∀ d : Divisor.Selection (equations (U.erase v) X (without F v)) p,
      let e := d.frame
      ∀ i ∈ neighbors F v, ∀ j ∈ neighbors F v,
      IndependentAt (test e i) (test e j) (columnAt p v) → H.Variations e i j) :
    spatial n (without F v) + 6 ≤ spatial n F := by
  have cl : incl (onSet X) F := fun f h =>
    clique f ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2⟩
  apply graph_loss gen sub hv line inside big cl H
  intro d
  let e := d.frame
  obtain ⟨i,hi,j,hj,ind⟩ := choose_at_vertex gen sub hv line inside big clique e
  have sat (k) (hk : k ∈ neighbors F v) (z) (hz : H.G z) :
      test e k z (e.symm (H.g z)) = 0 := by
    rw [test_homogeneous,e.apply_symm_apply]
    exact spokes z hz k hk
  exact ⟨⟨i,j,⟨_,base,ind⟩,sat i hi,sat j hj,vary d i hi j hj ind⟩⟩

end Graver.Deletion
