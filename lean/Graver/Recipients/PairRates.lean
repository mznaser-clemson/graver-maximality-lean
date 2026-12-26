import Graver.Recipients.Internal
import Graver.Recipients.TenTests

/-! Consequence of an internal edge in the one-anchor expansion. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {F : Family (Edge n)} {i a : Fin n} {A B : Finset (Fin n)}
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    {Q : W →ₗ[FieldAt n] Form n} {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}
    {e : Edge n}

def extendByZero (c : B → FieldAt n) (i : Fin n) :=
  if h : i ∈ B then c ⟨i,h⟩ else 0

theorem pair_rates (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (ha : a ∈ A)
    (rates : InternalRates F A B Q c d) (he : onSet B e)
    (mem : expansion F {a} B e) (w : W) (z : d w (P a) = 0) :
    Q w (P e.val.1) (P e.val.2) = mixed (extendByZero c) (d w) e.val.1 e.val.2 := by
  have na : i ∉ ({a} : Finset (Fin n)) := fun m => ia ((mem_singleton.mp m).symm ▸ ha)
  obtain ⟨u,hu,cross,inside'⟩ := rates w
  have keep : u ∈ velocities (join F (crosses {a} B)) := by
    apply (vel_iff _ _).mpr
    rintro g (hg|⟨y,hy,b,hb,ne,s,t⟩)
    · exact killEdge hu hg
    obtain rfl := mem_singleton.mp hy
    have val : -pairRate y b u = _ := cross y ha ⟨b,hb⟩
    rw [edge_rate ne s t,z,mul_zero] at val
    exact neg_eq_zero.mp val
  have off' : incl (join F (crosses {a} B)) (oldPairs i) :=
    fun g m => m.elim (off g) (fun t => away.mpr (off_cross na ib t))
  have kill : pairRate e.val.1 e.val.2 u = 0 :=
    (pair_value e u).trans ((compare_edge h off' (away.mpr fun t => ib (inside he t))).mp mem u keep)
  rw [mixed,extendByZero,extendByZero,dif_pos he.1,dif_pos he.2]
  have test := inside' ⟨e.val.1,he.1⟩ ⟨e.val.2,he.2⟩
  dsimp only at test
  rw [kill] at test
  linear_combination -test

theorem restrict_model (model : CrossModel F A B Q c d) (ha : a ∈ A) :
    CrossModel F {a} B Q c d := by
  constructor
  · intro u hu
    obtain ⟨w,r⟩ := model.covers u hu
    exact ⟨w,fun x hx => r x ((mem_singleton.mp hx).symm ▸ ha)⟩
  intro w
  obtain ⟨u,hu,r,s,t⟩ := model.realizes w
  have sub : ({a} : Finset (Fin n)) ⊆ A := singleton_subset_iff.mpr ha
  exact ⟨u,hu,fun y hy => r y (sub hy),fun x hx y hy => s x (sub hx) y (sub hy),t⟩

variable {x : Col n} {M : B → W →ₗ[FieldAt n] DualCol n}

theorem extra_rates (g : StackHyp A B x Q M) (eq : ∀ b, M b = c b • d)
    (dis : Disjoint A B) (w : W) (i : Fin n) (hi : i ∈ A ∪ B) :
    Q w (P i) (P i) = mixed (extendByZero c) (d w) i i := by
  rcases mem_union.mp hi with m|m
  · have out := Finset.disjoint_left.mp dis m
    simp [mixed,extendByZero,out,g.diag _ _ m]
  have z : Q w (P i) (P i) = _ := g.extra w ⟨i,m⟩
  rw [eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul] at z
  simpa [mixed,extendByZero,m,two_mul] using z

end Graver.Recipients
