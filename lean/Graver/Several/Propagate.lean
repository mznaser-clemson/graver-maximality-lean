import Graver.Several.Fresh
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Twin Isolated Stack Generic
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {b : Fin (n+1)} {e g : Edge (n+1)}

theorem coefficient {K L : Type} [Field K] [Field L] {f : K →+* L} {t : L}
    (fresh : t ∉ Set.range f) {x y : L} (a : x ∈ Set.range f)
    (d : y ∈ Set.range f) (z : x + t*y = 0) : x = 0 ∧ y = 0 := by
  by_cases h : y = 0
  · exact ⟨by simpa [h] using z,h⟩
  exfalso
  apply fresh
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := d
  refine ⟨-u/v,?_⟩
  rw [map_div₀,map_neg,div_eq_iff h]
  linear_combination -z

theorem propagate (low : valence B b = 5) (chart : Chart B b)
    (eg : oldPairs b e) (gg : oldPairs b g)
    {s : FieldAt (n+1)} (hs : s ∈ Set.range (renameField b))
    (rel : ∀ u ∈ velocities B, u (loadRow g) = s * u (loadRow e)) :
    ∀ u ∈ velocities (without B b), u (loadRow g) = s * u (loadRow e) := by
  let q := chart
  obtain ⟨x,hx⟩ := (q.descend e eg).1
  obtain ⟨y,hy⟩ := (q.descend e eg).2
  obtain ⟨x',hx'⟩ := (q.descend g gg).1
  obtain ⟨y',hy'⟩ := (q.descend g gg).2
  obtain ⟨r,hr⟩ := hs
  have eq := rel _ q.extendsBars
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eq
  have old1 : q.X (loadRow g) - s * q.X (loadRow e) ∈ Set.range (renameField b) :=
    ⟨x'-r*x,by rw [map_sub,map_mul,hx',hr,hx]⟩
  have old2 : q.Y (loadRow g) - s * q.Y (loadRow e) ∈ Set.range (renameField b) :=
    ⟨y'-r*y,by rw [map_sub,map_mul,hy',hr,hy]⟩
  obtain ⟨xx,yy⟩ := coefficient (fresh q low) old1 old2 (by linear_combination eq)
  intro u hu
  have res := q.residual u hu
  have a := (vel_iff _ _).mp res g gg
  have d := (vel_iff _ _).mp res e eg
  simp only [Chart.motion,LinearMap.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at a d
  rw [sub_eq_zero.mp a,sub_eq_zero.mp d,sub_eq_zero.mp xx,sub_eq_zero.mp yy]
  ring

end Graver.Several
