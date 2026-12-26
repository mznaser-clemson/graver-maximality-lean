import Graver.BadLine.Lift
import Graver.BadLine.Pin

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

structure Setup (G : Family (Graver.Edge n)) (A : Extra v) (c : Fin n) where
  scene : Scene G A
  mem : c ∈ neighbors G v
  law : ∀ g, onSet (neighbors G v) g → (A.spans (without G v) g ↔ touches g c)

abbrev leaves (G : Family (Graver.Edge n)) (v c : Fin n) := (neighbors G v).erase c
abbrev labels (G : Family (Graver.Edge n)) (v : Fin n) := insert v (neighbors G v)

namespace Setup
variable (S : Setup G A c)
include S

theorem act (m : i ∈ leaves G v c) : CofactorFan.active G A i := by
  obtain ⟨z,hz,a⟩ := S.scene.center
  obtain ⟨ne,h⟩ := mem_erase.mp m
  apply (a _ h).mpr
  have cz : c = z := by
    by_contra n
    obtain ⟨e,t,u⟩ := (a _ S.mem).mpr n
    exact t.2 ((S.law _ t.1).mpr u)
  exact cz ▸ ne

theorem placed_lift (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (posn : l = v ∨ l ∈ leaves G v c) :
    ∃ Q' : Dual n, (∀ x ∈ A.placed G (pos l), Q' x = 0) ∧
      ∀ x, project v x = 0 → Q' x = Q x := by
  rcases posn with rfl|m
  · exact ⟨Q,by rw [apex_eq]; exact kill,fun _ _ => rfl⟩
  obtain ⟨e,a,b⟩ := S.act m
  obtain ⟨f,_,p,_,u,_⟩ := S.scene.both a b
  apply extend S.scene p b u Q
  intro x hx
  exact kill x ((show A.system (without G v) ≤ A.system G from
    sup_le_sup_left (rows_mono _ (fun _ h => h.1)) _) hx)

theorem choose :
    ∃ Q : Dual n, (∀ x ∈ A.system G, Q x = 0) ∧
      ∃ e, onSet (leaves G v c) e ∧ Q (row true e) ≠ 0 := by
  obtain ⟨e,f,p⟩ := S.scene.base
  have free : ∃ g, live G A g ∧ row true g ∉ A.system G := by
    by_contra no
    have hit (g) (m : live G A g) : row true g ∈ A.placed G (pos v) := by
      rw [apex_eq]
      by_contra miss
      exact no ⟨g,m,miss⟩
    exact excludes S.scene.fan p v (by rw [apex_eq];exact S.scene.low)
      (hit _ p.left) (hit _ p.right)
  obtain ⟨g,m,notin⟩ := free
  obtain ⟨Q,q,zero⟩ := Submodule.exists_dual_map_eq_bot_of_nmem notin inferInstance
  have out : ¬ touches g c := fun h => m.2 ((S.law _ m.1).mpr h)
  refine ⟨Q,?_,g,⟨mem_erase.mpr ⟨fun h => out (.inl h),m.1.1⟩,
    mem_erase.mpr ⟨fun h => out (.inr h),m.1.2⟩⟩,q⟩
  intro x hx
  have z : Q x ∈ (A.system G).map Q := ⟨x,hx,rfl⟩
  simpa [zero] using z

end Setup
end Graver.BadLine
