import Graver.Mover.Graph
import Mathlib.Algebra.DualNumber

/-! # Rational vector fields on the pinned equations

A velocity defines a derivation of the generic function field by
evaluation in dual numbers. The commutator of two such fields again
annihilates the pinned bars. -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial TrivSqZeroExt Spokes Bridge Isolated

variable {n : ℕ}

abbrev Jet (n : ℕ) := TrivSqZeroExt (FieldAt n) (FieldAt n)

def evaluateJet (w : Loads n) : Graver.Poly n →+* Jet n :=
  eval₂Hom ((inlHom _ _).comp (algebraMap ℚ (FieldAt n)))
    (fun i => inl (Zero.generic i) + inr (w i))

def fstMap (n : ℕ) : Jet n →+* FieldAt n where
  toFun := fst
  map_zero' := fst_zero
  map_one' := fst_one
  map_mul' := fst_mul
  map_add' := fst_add

theorem first_poly (w : Loads n) :
    (fstMap n).comp (evaluateJet w) = algebraMap (Graver.Poly n) (FieldAt n) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,evaluateJet,eval₂Hom_C,RingHom.comp_apply]
    exact IsScalarTower.algebraMap_apply ℚ (Graver.Poly n) (FieldAt n) r
  · intro j
    simp [evaluateJet,fstMap,Zero.generic,pos]

theorem jet_unit (w : Loads n) (y : nonZeroDivisors (Graver.Poly n)) :
    IsUnit (evaluateJet w y.val) := by
  apply isUnit_iff_isUnit_fst.mpr
  change IsUnit (((fstMap n).comp (evaluateJet w)) y.val)
  rw [first_poly,isUnit_iff_ne_zero,Ne,IsFractionRing.to_map_eq_zero_iff]
  exact mem_nonZeroDivisors_iff_ne_zero.mp y.property

def pushJet (w : Loads n) : FieldAt n →+* Jet n :=
  IsLocalization.lift (jet_unit w)

theorem push_poly (w : Loads n) (p : Graver.Poly n) :
    pushJet w (algebraMap (Graver.Poly n) (FieldAt n) p) = evaluateJet w p :=
  IsLocalization.lift_eq (jet_unit w) _

theorem first (w : Loads n) (a : FieldAt n) : (pushJet w a).fst = a := by
  have eq : (fstMap n).comp (pushJet w) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A:=Graver.Poly n)
    intro p
    rw [RingHom.comp_apply,push_poly]
    exact DFunLike.congr_fun (first_poly w) p
  exact DFunLike.congr_fun eq a

def D (w : Loads n) : FieldAt n →+ FieldAt n :=
  (sndHom (FieldAt n) (FieldAt n)).toAddMonoidHom.comp (pushJet w).toAddMonoidHom

theorem D_mul (w : Loads n) (a b : FieldAt n) :
    D w (a*b) = a * D w b + D w a * b := by
  change (pushJet w (a*b)).snd = _
  rw [map_mul,snd_mul,first,first]
  rfl

@[simp] theorem D_pos (w : Loads n) (i : Fin n) (j : Fin 3) : D w (pos i j) = w (i,j) := by
  change (pushJet w (pos i j)).snd = _
  simp [pos,push_poly,evaluateJet]

def bracket (u v : Loads n) : Loads n := fun i => D u (v i) - D v (u i)

theorem D_const (w : Loads n) (a : ℚ) :
    D w (algebraMap ℚ (FieldAt n) a) = 0 := by
  change (pushJet w _).snd = _
  rw [IsScalarTower.algebraMap_apply ℚ (Graver.Poly n) (FieldAt n),push_poly]
  change (evaluateJet w (C a)).snd = _
  simp [evaluateJet]

theorem D_old (k : Fin (n+1)) (w : Loads (n+1))
    (old : ∀ i, i ≠ k → ∀ j, ∃ b, renameField k b = w (i,j)) (a : FieldAt n) :
    ∃ b, renameField k b = D w (renameField k a) := by
  let g := algebraMap (Graver.Poly n) (FieldAt n)
  let f := renameField k
  have poly (p : Graver.Poly n) : ∃ b, f b = D w (f (g p)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq : f (g (C a)) = algebraMap ℚ (FieldAt (n+1)) a := by
        rw [show g (C a) = algebraMap ℚ (FieldAt n) a from
          (IsScalarTower.algebraMap_apply ℚ (Graver.Poly n) (FieldAt n) a).symm]
        simp
      exact ⟨0,by rw [eq,D_const,map_zero]⟩
    | add p q a b =>
      obtain ⟨x,hx⟩ := a
      obtain ⟨y,hy⟩ := b
      exact ⟨x+y,by rw [map_add,hx,hy,map_add,map_add,map_add]⟩
    | mul_X p i h =>
      obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy⟩ := old (k.succAbove i.1) (Fin.succAbove_ne _ _) i.2
      have eq : f (g (X i)) = pos (k.succAbove i.1) i.2 := rename_pos k i.1 i.2
      refine ⟨g p * y + x * g (X i),?_⟩
      rw [map_add,map_mul,map_mul,hx,map_mul,map_mul,D_mul,eq,D_pos,hy]
  obtain ⟨p,q,nq,rep⟩ := IsFractionRing.div_surjective (A:=Graver.Poly n) a
  have nz : f (g q) ≠ 0 := by
    apply map_ne_zero_of_mem_nonZeroDivisors f f.injective
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact mt IsFractionRing.to_map_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp nq)
  have eq : f (g p) = f a * f (g q) := by rw [← rep,map_div₀,div_mul_cancel₀ _ nz]
  obtain ⟨x,hx⟩ := poly p
  obtain ⟨y,hy⟩ := poly q
  refine ⟨(x - a*y) / g q,?_⟩
  change f _ = D w (f a)
  rw [map_div₀,map_sub,map_mul,hx,hy,eq,D_mul,div_eq_iff nz]
  ring

theorem bar_components (e : Edge n) (w : Loads n) :
    loadRow e ⬝ᵥ w = ∑ j, (pos e.val.1 j - pos e.val.2 j) *
      (w (e.val.1,j) - w (e.val.2,j)) := by
  change functional n w (loadRow e) = _
  rw [← pair_value]
  simp [pairRate,component,functional]

theorem bracket_mem {U T : Finset (Fin n)} {A : Family (Edge n)} {u v : Loads n}
    (hu : u ∈ pinsAt U T A) (hv : v ∈ pinsAt U T A) : bracket u v ∈ pinsAt U T A := by
  obtain ⟨pu,bu⟩ := pinned_iff.mp hu
  obtain ⟨pv,bv⟩ := pinned_iff.mp hv
  apply pinned_iff.mpr
  refine ⟨fun i hi j => by simp [bracket,pu i hi j,pv i hi j],fun e he => ?_⟩
  have h : D u (loadRow e ⬝ᵥ v) - D v (loadRow e ⬝ᵥ u) = 0 := by rw [bu e he,bv e he,map_zero,map_zero,sub_zero]
  rw [bar_components,bar_components,map_sum,map_sum,← Finset.sum_sub_distrib] at h
  rw [bar_components,← h]
  apply Finset.sum_congr rfl
  intro j _
  simp only [D_mul,map_sub,D_pos,bracket]
  ring

end Graver.Mover
