import Graver.BadLine.Quad

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

def put (i : Fin n) : (Fin 3 → FieldAt n) →ₗ[FieldAt n] (Slot n → FieldAt n) where
  toFun x := fun s => if s.1 = i then x s.2 else 0
  map_add' x y := by funext s; split <;> simp [*]
  map_smul' x y := by funext s; split <;> simp [*]

def arc (i j : Fin n) (x : Fin 3 → FieldAt n) := put i (square x) - put j (square x)
def edge (i j : Fin n) := arc i j (pos i - pos j)

theorem arc_direct (ne : i ≠ j) (x : Fin 3 → FieldAt n) :
    arc i j x = direct i j (square x) := by
  funext s
  simp [arc,put,direct]
  split_ifs <;> first | omega | simp

theorem arc_rev (i j : Fin n) (x : Fin 3 → FieldAt n) : arc j i (-x) = -arc i j x := by
  have same : square (-x) = square x := by funext t; simp [square]
  rw [arc,arc,same,neg_sub]

theorem edge_rev (i j : Fin n) : edge j i = -edge i j := by
  rw [edge,edge,← neg_sub,arc_rev]

theorem edge_eq (e : Graver.Edge n) : edge e.val.1 e.val.2 = row true e := by
  rw [edge,arc_direct e.property.ne]
  rfl

theorem edge_off (a : i ≠ v) (b : j ≠ v) : project v (edge i j) = 0 := by
  funext t
  change (edge i j) (v,t) = _
  simp [edge,arc,put,a.symm,b.symm]

theorem placed_spoke (A : Extra v) (l : Fin n) (h : i ∈ neighbors G v) :
    arc v i (pos l - pos i) ∈ A.placed G (pos l) := by
  have a := (graph_adj _ _ _).mp h
  rw [arc_direct a.1]
  exact mem_sup_right (Crossing.ray _ _ a ⟨1,by rw [one_smul]⟩)

theorem fixed_edge (A : Extra v) (l : Fin n) (a : i ∈ neighbors G v) (b : j ∈ neighbors G v)
    (fixed : ∀ e, onSet (neighbors G v) e → touches e j → A.spans (without G v) e) :
    edge i j ∈ A.placed G (pos l) := by
  apply old_le
  rcases lt_trichotomy i j with p|p|p
  · let e : Graver.Edge n := ⟨(i,j),p⟩
    exact (edge_eq e).symm ▸ (show row true e ∈ A.system (without G v) from
      fixed e ⟨a,b⟩ (.inr rfl))
  · subst j
    simp [edge,arc]
  let e : Graver.Edge n := ⟨(j,i),p⟩
  rw [edge_rev]
  exact neg_mem ((edge_eq e).symm ▸ (show row true e ∈ A.system (without G v) from
    fixed e ⟨b,a⟩ (.inl rfl)))

end Graver.BadLine
