import Graver.BadLine.Collapse

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

abbrev Dual (n : ℕ) := (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n

theorem old_le (A : Extra v) (G : Family (Graver.Edge n)) (l : Fin n) :
    A.system (without G v) ≤ A.placed G (pos l) := by
  refine sup_le_sup_left (span_le.mpr ?_) _
  rintro _ ⟨e,h,rfl⟩
  exact Crossing.preserve _ h

theorem off_old (A : Extra v) (G : Family (Graver.Edge n)) :
    A.system (without G v) ≤ LinearMap.ker (project v) := by
  refine sup_le A.silent (span_le.mpr ?_)
  rintro _ ⟨e,h,rfl⟩
  exact block_off true h.2

theorem apex_eq (A : Extra v) (G : Family (Graver.Edge n)) :
    A.placed G (pos v) = A.system G := by
  have eq : Crossing.draw v (pos v) = generic := by
    funext s
    simp [Crossing.draw,generic]
    intro e; rw [e]
  unfold Extra.placed Crossing.placed
  rw [eq]
  rfl

theorem axes (A : Extra v) (l : Fin n) (D : Fan G v) :
    LinearMap.range ((project v).domRestrict (A.placed G (pos l))) = ⊤ := by
  have count : (neighbors G v).card = 5 := by
    rw [← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
    rfl
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s:=(neighbors G v).erase l) (n:=3)
    (by by_cases m : l ∈ neighbors G v
        · rw [card_erase_of_mem m,count]; decide
        rw [erase_eq_of_not_mem m,count]; decide)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ct
  have ma := mem_erase.mp (sub (show a ∈ ({a,b,c} : Finset _) by simp))
  have mb := mem_erase.mp (sub (show b ∈ ({a,b,c} : Finset _) by simp))
  have mc := mem_erase.mp (sub (show c ∈ ({a,b,c} : Finset _) by simp))
  let u := fun t => square (pos l - pos t)
  let M : Matrix (Fin 3) (Fin 3) (FieldAt n) := Matrix.of ![u a,u b,u c]
  have h := generic_test true l a b c ma.1 ab.symm ac.symm (fun _ => bc.symm)
  rw [Zero.test,if_neg mb.1,if_neg mc.1] at h
  have li : LinearIndependent (FieldAt n) ![u a,u b,u c] := by
    change LinearIndependent (FieldAt n) M.row
    rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero,Matrix.det_fin_three]
    change Zero.det (u a) (u b) (u c) ≠ 0 at h
    convert h using 1
    simp only [M,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Zero.det,show ![u a,u b,u c] 2 = u c from rfl]
    ring
  let L := (project v).domRestrict (A.placed G (pos l))
  have mem (t) (ht : t ∈ neighbors G v) : u t ∈ LinearMap.range L := by
    obtain ⟨y,hy,eq⟩ := Crossing.axis (pos l) t ((graph_adj _ _ _).mp ht)
      (z:=u t) ⟨1,by rw [one_smul]⟩
    exact ⟨⟨y,mem_sup_right hy⟩,eq⟩
  have sub' : span (FieldAt n) (Set.range ![u a,u b,u c]) ≤ LinearMap.range L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact mem a ma.2
    · exact mem b mb.2
    exact mem c mc.2
  have lo := Submodule.finrank_mono sub'
  rw [finrank_span_eq_card li] at lo
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by rw [Module.finrank_pi]; exact lo)

end Graver.BadLine
