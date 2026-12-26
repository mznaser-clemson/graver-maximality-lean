import Graver.Frame.Generic
import Graver.Frame.Evaluations

/-! Specialization of the adjacent-low obstruction to the graph field.
The only motion inputs are rates on a basis of the doubly deleted
motion space and the two affine extensions. -/
noncomputable section
namespace Graver.Stack
open Generic Spatial Isolated
variable {n : ℕ}

abbrev Col (n : ℕ) := Rate (FieldAt n) (Generic.V n)

def tetra (n : ℕ) : J → Col n :=
  Fin.cons (axes n none) (fun i => axes n none + axes n (some i))

private theorem tetra_sum (z : J → FieldAt n) :
    (∑ j, z j • tetra n j) =
    (z 0 + ∑ i : Fin 3, z i.succ) • axes n none +
      ∑ i : Fin 3, z i.succ • axes n (some i) := by
  rw [Fin.sum_univ_succ]
  simp only [tetra,Fin.cons_zero,Fin.cons_succ,smul_add,Finset.sum_add_distrib,add_smul,
    Finset.sum_smul,add_assoc]

theorem tetra_basis (n : ℕ) :
    ∃ E : Basis J (FieldAt n) (Col n), ∀ a : Fin n, P a = lift E (bary (pos a)) := by
  have li : LinearIndependent (FieldAt n) (tetra n) := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    rw [tetra_sum] at hz
    have succ (j : Fin 3) : z j.succ = 0 := by
      have h := congrArg ((axes n).coord (some j)) hz
      simpa [Finsupp.single_apply] using h
    cases i using Fin.cases
    · have h := congrArg ((axes n).coord none) hz
      simpa [succ,Finsupp.single_apply] using h
    · exact succ _
  have dim : Fintype.card J = Module.finrank (FieldAt n) (Col n) := by
    rw [Module.finrank_eq_card_basis (axes n)]
    decide
  let E := Basis.mk li (li.span_eq_top_of_card_eq_finrank dim).ge
  refine ⟨E,fun a => ?_⟩
  simp only [E,lift,Basis.coe_mk,tetra_sum,bary,Fin.cons_zero,Fin.cons_succ,sub_add_cancel,
    one_smul,P,Frame.point]


/-- Reindex both four-sets so a common element is recorded with the same
index. No disjointness assumption on the neighborhoods is needed. -/
theorem align (s t : Finset (Fin n)) (hs : s.card = 4) (ht : t.card = 4) :
    ∃ a b : J → Fin n, Lists a b ∧ (∀ i, a i ∈ s) ∧ (∀ i, b i ∈ t) ∧
      (∀ x ∈ s, ∃ i, a i = x) ∧ (∀ x ∈ t, ∃ i, b i = x) := by
  classical
  let e : J ≃ ↥s := Fintype.equivOfCardEq (by simp [J,hs])
  have card : Fintype.card ↥(s \ t) = Fintype.card ↥(t \ s) := by
    have h := Finset.card_sdiff_add_card_inter s t
    have g := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at g
    simp only [Fintype.card_coe]
    omega
  let f := Fintype.equivOfCardEq card
  let u (i : J) := (e i).val
  let w (i : J) := if hi : u i ∈ t then u i else
    (f ⟨u i,Finset.mem_sdiff.mpr ⟨(e i).property,hi⟩⟩).val
  have inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have ws (i : J) (hi : u i ∉ t) : w i ∈ t \ s := by
    rw [show w i = (f ⟨u i,Finset.mem_sdiff.mpr ⟨(e i).property,hi⟩⟩).val by simp [w,hi]]
    exact Subtype.property _
  have overlap (i j : J) (eq : u i = w j) : i = j := by
    by_cases hj : u j ∈ t
    · exact inj (by simpa [w,hj] using eq)
    exact False.elim ((Finset.mem_sdiff.mp (ws j hj)).2 (eq ▸ (e i).property))
  have wmem (i : J) : w i ∈ t := by
    by_cases hi : u i ∈ t
    · simp [w,hi]
    exact (Finset.mem_sdiff.mp (ws i hi)).1
  have winj : Function.Injective w := by
    intro i j eq
    by_cases hi : u i ∈ t
    · exact overlap i j (by simpa [w,hi] using eq)
    by_cases hj : u j ∈ t
    · exact (overlap j i (by simpa [w,hj] using eq.symm)).symm
    simp only [w,dif_neg hi,dif_neg hj] at eq
    exact inj (congrArg (fun x : ↥(s \ t) => x.val) (f.injective (Subtype.ext eq)))
  refine ⟨u,w,⟨inj,winj,overlap⟩,fun i => (e i).property,wmem,?_,?_⟩
  · intro x hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  · let g : J → ↥t := fun i => ⟨w i,wmem i⟩
    have onto : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨fun _ _ h => winj (congrArg Subtype.val h),by simp [J,ht]⟩).2
    intro x hx
    obtain ⟨i,hi⟩ := onto ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem twoLows {G : Spokes.Family (Edge n)} (i v : Fin n)
    (hi : valence G i = 5) (hv : valence G v = 5)
    (adj : (graphOf G).Adj i v) :
    ∃ a b : J → Fin n, Lists a b ∧ (∀ j, a j ∈ (neighbors G i).erase v) ∧
      (∀ j, b j ∈ (neighbors G v).erase i) ∧
      (∀ x ∈ (neighbors G i).erase v, ∃ j, a j = x) ∧
      (∀ x ∈ (neighbors G v).erase i, ∃ j, b j = x) := by
  have vi : v ∈ neighbors G i := by simpa [neighbors] using adj
  have iv : i ∈ neighbors G v := by simpa [neighbors] using adj.symm
  apply align
  · rw [Finset.card_erase_of_mem vi,card_neighbors,hi]
  · rw [Finset.card_erase_of_mem iv,card_neighbors,hv]


/-- The four first-neighbor columns are an actual basis. -/
theorem anchorBasis {a b : J → Fin n} (h : Lists a b) :
    ∃ A : Basis J (FieldAt n) (Col n), ∀ i, A i = P (a i) :=
  Generic.fourBasis (by decide) a h.first

section Ext
variable {K Z M : Type} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup M] [Module K M]

/-- For a representative interpolating all first neighbors, the affine
map is equal to the map reconstructed from its four basis values. -/
theorem interpolate_ext (A : Basis J K Z) (W : J → Z →ₗ[K] Rate K M)
    (m : M) (L : Z →ₗ[K] Rate K Z)
    (agree : ∀ i y, W i y m = L (A i) y) (x y : Z) :
    interpolate A W y x m = L x y := by
  have eq : (interpolate A W y).flip m = L.flip y := by
    apply A.ext
    intro i
    change interpolate A W y (A i) m = L (A i) y
    rw [interpolate_apply,agree]
  exact DFunLike.congr_fun eq x

/-- Inputs obtained by restricting an affine deletion motion to the
two-deletion graph, with its values on the second four-set retained. -/
structure Extends (A : Basis J K Z) (C : J → Z)
    (W V : J → Z →ₗ[K] Rate K M) (z : Z) (m : M) (L : Z →ₗ[K] Rate K Z) : Prop where
  agree : ∀ i y, W i y m = L (A i) y
  self : L z z = 0
  bars : ∀ i, V i z m + L z (C i) = 0

def evalPair (L : Z →ₗ[K] Rate K Z) (x y : Z) := L y x + L x y

theorem extensionPair (A : Basis J K Z) (C : J → Z)
    (W V : J → Z →ₗ[K] Rate K M) (z : Z) (m t : M)
    (L H : Z →ₗ[K] Rate K Z) (em : Extends A C W V z m L)
    (et : Extends A C W V z t H)
    (rank : ∃ x y u w, evalPair L x y * evalPair H u w ≠ evalPair H x y * evalPair L u w) :
    Extensions A C W V z m t := by
  have lm := interpolate_ext A W m L em.agree
  have lt := interpolate_ext A W t H et.agree
  refine ⟨by rw [lm,em.self],by rw [lt,et.self],?_,?_,?_⟩
  · intro i; rw [lm,em.bars]
  · intro i; rw [lt,et.bars]
  · simpa only [polarApply,LinearMap.add_apply,lm,lt,evalPair] using rank

end Ext


variable {M O : Type} [AddCommGroup M]

set_option maxHeartbeats 1200000 in
/-- In the graph's rational function field, the displacement of the
second center is generic over the retained labels. The old-rate and
extension inputs now suffice for the contradiction. -/
theorem impossible [Module (FieldAt (n+1)) M] [FiniteDimensional (FieldAt (n+1)) M]
    (dim : Module.finrank (FieldAt (n+1)) M = 3)
    (a b : J → Fin (n+1)) (lists : Lists a b) (v : Fin (n+1))
    (off : ∀ i, a i ≠ v)
    (A : Basis J (FieldAt (n+1)) (Col (n+1))) (hA : ∀ i, A i = P (a i))
    (U : Basis O (FieldAt (n+1)) M)
    (W V : J → Col (n+1) →ₗ[FieldAt (n+1)] Rate (FieldAt (n+1)) M)
    (data : StackData (renameField v) A (fun i => P (b i)) U W V)
    (m t : M) (ext : Extensions A (fun i => P (b i)) W V (P v) m t) : False := by
  letI := (renameField v).toAlgebra
  obtain ⟨E,hE⟩ := tetra_basis (n+1)
  choose s hs using fun i => Fin.exists_succAbove_eq (off i)
  let r (i : J) := bary (pos (s i))
  have rep (i : J) : A i = lift E (renameField v ∘ r i) := by
    have eq : renameField v ∘ r i = bary (pos (a i)) := by
      funext j
      cases j using Fin.cases <;> simp [r,bary,rename_pos,hs]
    rw [eq,hA,hE]
  exact Graver.Stack.contradiction (F:=FieldAt n) dim a b lists E A (fun i => P (b i))
    U (fun i => (hA i).trans (hE _)) (fun _ => hE _) r rep W V data v
    (Generic.independent v) (P v) (hE v) m t ext





end Graver.Stack
