import Graver.Bridge.Descent
import Graver.Spatial.Classification

/-! Represent a functional on loads by actual coordinates of a velocity.
Augmentation uses the last entry minus p dot u. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial Module Submodule
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

section
variable {K E W : Type} [Field K] [AddCommGroup W] [Module K W]

private theorem detect_pair (f : E → W) (D : Family E) (e g z : E)
    (X Y : Dual K W) (hx : X ∈ (rows K f D).dualAnnihilator)
    (hy : Y ∈ (rows K f D).dualAnnihilator)
    (xe : X (f e) = 1) (xg : X (f g) = 0)
    (ye : Y (f e) = 0) (yg : Y (f g) = 1)
    (hz : f z ∈ rows K f (add (add D e) g)) :
    f z ∈ rows K f D ↔ X (f z) = 0 ∧ Y (f z) = 0 := by
  constructor
  · intro m
    exact ⟨(mem_dualAnnihilator _).mp hx _ m,(mem_dualAnnihilator _).mp hy _ m⟩
  rintro ⟨x,y⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=rows K f D)]
  apply (mem_dualCoannihilator _).mpr
  intro u hu
  let t := u - u (f e) • X - u (f g) • Y
  have old : t ∈ (rows K f D).dualAnnihilator := by
    exact sub_mem (sub_mem hu (Submodule.smul_mem _ _ hx)) (Submodule.smul_mem _ _ hy)
  have aux : rows K f (add (add D e) g) ≤ LinearMap.ker t := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    rcases ha with (ha|ha)|ha
    · exact (mem_dualAnnihilator _).mp old _ (subset_span ⟨a,ha,rfl⟩)
    · subst a
      change t (f e) = 0
      simp [t,xe,ye]
    · subst a
      change t (f g) = 0
      simp [t,xg,yg]
  have m : t (f z) = 0 := aux hz
  simpa [t,x,y] using m
end

theorem Chart.spanned (q : Chart B v) (g : Edge n) (hg : oldPairs v g) :
    (spatial n).spans (without B v) g ↔ q.X (loadRow g) = 0 ∧ q.Y (loadRow g) = 0 := by
  apply (Isolated.spans_iff (Zero.row false) (without B v) g).trans
  apply detect_pair loadRow _ q.e q.f _ q.X q.Y q.hx q.hy q.xe q.xf q.ye q.yf
  rw [show rows (FieldAt n) loadRow (add (add (without B v) q.e) q.f) = bars (oldPairs v) from q.full]
  exact subset_span ⟨g,hg,rfl⟩

abbrev Aug (n : ℕ) := Frame.Axis → FieldAt n
abbrev Plane (n : ℕ) := FieldAt n × FieldAt n

def component (u : Velocity n) (a : Fin n) (i : Fin 3) : FieldAt n :=
  u (Pi.single (a,i) 1)

set_option maxHeartbeats 650000 in
def augment (a : Fin n) : Velocity n →ₗ[FieldAt n] Aug n where
  toFun u k := match k with
    | none => -∑ j, pos a j * component u a j
    | some j => component u a j
  map_add' := by
    intro x y
    funext k
    cases k
    · change -∑ i, pos a i * (component x a i + component y a i) =
        -(∑ i, pos a i * component x a i) + -(∑ i, pos a i * component y a i)
      simp only [mul_add,Finset.sum_add_distrib,neg_add]
    · rfl
  map_smul' := by
    intro c y
    funext k
    cases k
    · change -(∑ i, pos a i * (c * component y a i)) =
        c * -(∑ i, pos a i * component y a i)
      rw [mul_neg,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rfl

def pairRate (a b : Fin n) (u : Velocity n) : FieldAt n :=
  ∑ i, (pos a i - pos b i) * (component u a i - component u b i)

theorem sum_blocks (u : Velocity n) (a : Fin n) (x : Fin 3 → FieldAt n) :
    u (fun j => if j.1 = a then x j.2 else 0) = ∑ i, x i * component u a i := by
  have h : (fun j : Slot n => if j.1 = a then x j.2 else 0) =
      ∑ i, x i • (Pi.single (a,i) 1 : Loads n) := by
    funext j
    obtain ⟨b,k⟩ := j
    by_cases eq : b = a
    · subst b
      simp [Finset.sum_apply,Pi.single_apply]
    · simp [Finset.sum_apply,Pi.single_apply,eq]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,component]

theorem pair_value (e : Edge n) (u : Velocity n) :
    pairRate e.val.1 e.val.2 u = u (loadRow e) := by
  have rep : loadRow e =
      (fun j : Slot n => if j.1 = e.val.1 then diff e j.2 else 0) -
      (fun j : Slot n => if j.1 = e.val.2 then diff e j.2 else 0) := by
    funext j
    have lt := e.property
    simp only [loadRow,Zero.row,bar,Zero.direction,Pi.sub_apply]
    split_ifs <;> first | contradiction | omega | ring
  rw [rep,map_sub,sum_blocks,sum_blocks,← Finset.sum_sub_distrib]
  simp [pairRate,diff,mul_sub]

theorem exchange (a b : Fin n) (u : Velocity n) : pairRate a b u = pairRate b a u := by
  apply Finset.sum_congr rfl
  intro _ _
  ring

def evaluate (a : Fin n) (x : Aug n) := x none + ∑ i, pos a i * x (some i)

theorem mixed (a b : Fin n) (u : Velocity n) :
    evaluate a (augment b u) + evaluate b (augment a u) = -pairRate a b u := by
  simp only [evaluate,augment,LinearMap.coe_mk,AddHom.coe_mk,pairRate,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem diagonal (a : Fin n) (u : Velocity n) : evaluate a (augment a u) = 0 := by
  simp [evaluate,augment]

end Graver.Bridge

