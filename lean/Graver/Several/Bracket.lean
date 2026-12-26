import Graver.Several.Jet
import Graver.Twin.Defect

noncomputable section
namespace Graver.Several
open Spokes Complete Bridge Twin Module
variable {n : ℕ} {A : Family (Edge n)}
set_option maxHeartbeats 700000

abbrev Flow (n : ℕ) := Diff (FieldAt n)

def tracks (D : Flow n) (u : Velocity n) : Prop :=
  ∀ i j, D.toAddMonoidHom (pos i j) = component u i j

theorem lift_flow (u : Velocity n) : ∃ D : Flow n, tracks D u :=
  differential fun t => component u t.1 t.2

def bracket (D E : Flow n) (u w : Velocity n) : Velocity n :=
  (Pi.basisFun (FieldAt n) (Slot n)).constr (FieldAt n)
    (fun t => D.toAddMonoidHom (component w t.1 t.2) -
      E.toAddMonoidHom (component u t.1 t.2))

theorem bracket_apply (D E : Flow n) (u w : Velocity n) (a : Fin n) (j : Fin 3) :
    component (bracket D E u w) a j =
      D.toAddMonoidHom (component w a j) - E.toAddMonoidHom (component u a j) := by
  simpa [component,bracket] using Basis.constr_basis (Pi.basisFun (FieldAt n) (Slot n)) (FieldAt n)
    (fun t => D.toAddMonoidHom (component w t.1 t.2) - E.toAddMonoidHom (component u t.1 t.2)) (a,j)

variable {D E : Flow n} {u w : Velocity n}

theorem tangent (du : tracks D u) (ew : tracks E w) (a b : Fin n) :
    pairRate a b (bracket D E u w) =
      D.toAddMonoidHom (pairRate a b w) - E.toAddMonoidHom (pairRate a b u) := by
  simp only [pairRate,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [bracket_apply,bracket_apply,D.product,E.product]
  simp only [map_sub,du a,du b,ew a,ew b]
  ring

theorem closed (du : tracks D u) (ew : tracks E w) (hu : u ∈ velocities A)
    (hw : w ∈ velocities A) : bracket D E u w ∈ velocities A := by
  apply (vel_iff _ _).mpr
  intro e he
  rw [← pair_value,tangent du ew,pair_value,pair_value,
    (vel_iff _ _).mp hw _ he,(vel_iff _ _).mp hu _ he,map_zero,map_zero,sub_zero]

theorem pin (D E : Flow n) {a : Fin n} (hu : component u a = 0) (hw : component w a = 0) :
    component (bracket D E u w) a = 0 := by
  funext j
  rw [bracket_apply,hu,hw]
  simp

def turn (k l : Fin n) (u : Velocity n) :=
  ∑ j, (pos k j - pos l j) * component u k j

theorem curl (du : tracks D u) (ew : tracks E w) (k l : Fin n) :
    D.toAddMonoidHom (turn k l w) - E.toAddMonoidHom (turn k l u) =
    turn k l (bracket D E u w) +
    ∑ j, (component u k j * component w l j - component w k j * component u l j) := by
  simp only [turn,map_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [bracket_apply,D.product,E.product]
  simp only [map_sub,du k,du l,ew k,ew l]
  ring

end Graver.Several
