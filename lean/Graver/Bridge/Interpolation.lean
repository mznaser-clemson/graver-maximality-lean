import Graver.Bridge.Flex

noncomputable section
namespace Graver.Deletion
open Common Cross Coprime Matrix Module Spokes Complete Finset Filter Topology Submodule
open Graver.Placement Divisor

variable {n : ℕ} {F B : Family (Edge n)} {v x : Fin n} {p : Slot n → ℝ}

def Last : Dual ℝ Vec := LinearMap.proj 3

def dehom (Q : Fin n → Vec) (s : Slot n) := Q s.1 s.2.castSucc

def ordinary (u : Fin n → Covector) (s : Slot n) := u s.1 (basisFrame s.2.castSucc)

theorem reconstruct (Q : Fin n → Vec) (h : ∀ i, Last (Q i) = 1) :
    columnAt (dehom Q) = Q := by
  funext i k
  have e : Q i 3 = 1 := h i
  fin_cases k <;> simp [columnAt,slots,selectSlots,point,dehom,e]

theorem unlift (u : Fin n → Covector) (hu : ∀ i, u i (columnAt p i) = 0) :
    field p (ordinary u) = u := by
  funext i
  have hz := expand (u i) (columnAt p i)
  rw [hu] at hz
  apply LinearMap.ext
  intro z
  have eq := expand (u i) z
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,zero_add,smul_eq_mul] at eq hz
  rw [eq]
  simp [field,vcol,ordinary,Fin.sum_univ_three]
  simp [columnAt,Divisor.point,selectSlots,slots] at hz
  linear_combination z 3 * hz

def endpoints (F : Family (Edge n)) (e : {f // F f}) := e.val.val

def Base (B F : Family (Edge n)) (x : Fin n) : Set {f // F f} :=
  {e | without B x e.val}

def Interpolates (B : Family (Edge n)) (x : Fin n) (p : Slot n → ℝ) : Prop :=
  ∀ u ∈ vel p (without B x), ∃ M : Vec →ₗ[ℝ] Covector, ∀ j ∈ neighbors B x,
    M (columnAt p j) = vcol p j (fun t => u (Pi.single t 1))

theorem physical_interpolation (interp : Interpolates B x p)
    (u : Fin n → Covector) (hu : ∀ i, u i (columnAt p i) = 0)
    (old : ∀ e : Edge n, without B x e →
      Stress.rate (columnAt p) u e.val.1 e.val.2 = 0) :
    ∃ M : Vec →ₗ[ℝ] Covector, ∀ i ∈ neighbors B x, M (columnAt p i) = u i := by
  have mem : pairing n (ordinary u) ∈ vel p (without B x) := by
    apply (mem_dualAnnihilator _).mpr
    have le : dist p (without B x) ≤ LinearMap.ker (pairing n (ordinary u)) := by
      apply span_le.mpr
      rintro _ ⟨e,h,rfl⟩
      have eq := evaluation p (ordinary u) e
      rw [unlift u hu,old _ h] at eq
      exact neg_eq_zero.mp eq.symm
    exact fun _ h => le h
  obtain ⟨M,e⟩ := interp _ mem
  have ew : (fun t => pairing n (ordinary u) (Pi.single t 1)) = ordinary u := by
    funext t
    change Pi.single t 1 ⬝ᵥ ordinary u = _
    simp
  rw [ew] at e
  exact ⟨M,fun i hi => (e i hi).trans (congrFun (unlift u hu) i)⟩

theorem dehom_cont (p : Slot n → ℝ) :
    Tendsto dehom (𝓝 (columnAt p)) (𝓝 p) := by
  have eq : dehom (columnAt p) = p := by
    funext j
    obtain ⟨i,k⟩ := j
    fin_cases k <;> rfl
  have cont : Continuous (dehom (n:=n)) := by unfold dehom; fun_prop
  simpa only [eq] using cont.tendsto (columnAt p)

end Graver.Deletion
