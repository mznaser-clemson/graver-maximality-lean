import Graver.Comparison.Crossing
import Graver.Comparison.Independent

/-! # X-replacement for the generic cofactor matrix -/
noncomputable section
namespace Graver.Comparison.Crossing
open Spokes Module Submodule Finset Midpoint One Zero
open scoped Classical
variable {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n}

def draw (v : Fin n) (q : V (FieldAt n)) (s : Slot n) :=
  if s.1 = v then q s.2 else pos s.1 s.2

def placed (G : Family (Graver.Edge n)) (v : Fin n) (q : V (FieldAt n)) :=
  rows (FieldAt n) (testRow true (draw v q)) G

theorem ray (q : V (FieldAt n)) (i : Fin n) (hi : adjacent touches G v i)
    {z : V (FieldAt n)} (hz : ∃ r : FieldAt n, z = r • square (q - pos i)) :
    direct v i z ∈ placed G v q := by
  have h := One.incident true (draw v q) hi
  have eq : spoke true (draw v q) v i = square (q - pos i) := by
    funext j
    simp [spoke,Zero.direction,draw,hi.1.symm,square]
  rw [eq] at h
  obtain ⟨r,rfl⟩ := hz
  convert (placed G v q).smul_mem r h using 1
  funext j
  simp only [direct,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem unscale {x y : V (FieldAt n)}
    (h : ∃ r : FieldAt n, r ≠ 0 ∧ x = r • y) :
    ∃ r : FieldAt n, y = r • x := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r⁻¹,(inv_smul_smul₀ hr _).symm⟩

theorem recover (q : V (FieldAt n)) (e : Graver.Edge n)
    (ha : adjacent touches G v e.val.1) (hb : adjacent touches G v e.val.2)
    (h : Parallel q (pos e.val.1) (pos e.val.2)) :
    row true e ∈ placed G v q := by
  have l := ray q _ ha (unscale h.1)
  have r := ray q _ hb (unscale h.2)
  have eq : row true e =
      direct v e.val.2 (square (pos e.val.1 - pos e.val.2)) -
      direct v e.val.1 (square (pos e.val.1 - pos e.val.2)) := by
    have va := ha.1
    have vb := hb.1
    have ab := e.property.ne
    funext j
    simp only [row,bar,direct,Pi.sub_apply]
    split_ifs <;> first | omega | simp [diff,Zero.direction,square]
  exact eq.symm ▸ (placed G v q).sub_mem r l

theorem preserve (q : V (FieldAt n)) {e : Graver.Edge n} (he : without G v e) :
    row true e ∈ placed G v q := by
  have left : e.val.1 ≠ v := fun h => he.2 (.inl h)
  have right : e.val.2 ≠ v := fun h => he.2 (.inr h)
  have eq : row true e = testRow true (draw v q) e := by
    change direct e.val.1 e.val.2 (Zero.direction true (diff e)) = _
    unfold testRow spoke
    simp [diff,draw,left,right]
    rfl
  rw [eq]
  exact subset_span ⟨e,he.1,rfl⟩

theorem axis (q : V (FieldAt n)) (i : Fin n) (hi : adjacent touches G v i)
    {z : V (FieldAt n)} (hz : ∃ r : FieldAt n, z = r • square (q - pos i)) :
    ∃ y ∈ placed G v q, project v y = z := by
  refine ⟨_,ray q _ hi hz,?_⟩
  funext k
  change direct v i z (v,k) = _
  simp [direct]

theorem fan_adj (D : Fan G v) (i : Vertex) : adjacent touches G v (D.atLabel i) :=
  (graph_adj _ _ _).mp (D.at_mem i)

theorem fan_off (D : Fan G v) (e : Spokes.Pair) : ¬ touches (D.pair e) v :=
  fun h => off_neighbors (Complete.inside (D.pair_on e) h)

theorem lower (D : Fan G v) (e f : Spokes.Pair) (dis : Spokes.Disjoint e f) :
    cofactor n (add (add (without G v) (D.pair e)) (D.pair f)) + 3 ≤ cofactor n G := by
  have ac : e.lo ≠ f.lo := fun h => dis ⟨f.lo,.inl h,.inl rfl⟩
  have ad : e.lo ≠ f.hi := fun h => dis ⟨f.hi,.inl h,.inr rfl⟩
  have bc : e.hi ≠ f.lo := fun h => dis ⟨f.lo,.inr h,.inl rfl⟩
  have bd : e.hi ≠ f.hi := fun h => dis ⟨f.hi,.inr h,.inr rfl⟩
  obtain ⟨j,miss⟩ : ∃ j : Vertex, j ∉ ({e.lo,e.hi,f.lo,f.hi} : Finset Vertex) := by
    by_contra! bad
    have h := (card_le_card (show univ ⊆ ({e.lo,e.hi,f.lo,f.hi} : Finset Vertex)
      from fun j _ => bad j)).trans card_le_four
    exact (by decide : ¬ ((univ : Finset Vertex).card ≤ 4)) h
  simp only [mem_insert,mem_singleton,not_or] at miss
  have h := regular (D.atLabel e.lo) (D.atLabel e.hi) (D.atLabel f.lo) (D.atLabel f.hi)
    (D.atLabel j) (D.injective.ne e.ordered.ne) (D.injective.ne ac) (D.injective.ne ad)
    (D.injective.ne (Ne.symm miss.1)) (D.injective.ne bc) (D.injective.ne bd)
    (D.injective.ne (Ne.symm miss.2.1)) (D.injective.ne f.ordered.ne)
    (D.injective.ne (Ne.symm miss.2.2.1)) (D.injective.ne (Ne.symm miss.2.2.2))
  obtain ⟨q,he,hf,ht,li⟩ := intersection h
  let U := rows (FieldAt n) (row true) (add (add (without G v) (D.pair e)) (D.pair f))
  have hu : U ≤ placed G v q := by
    apply span_le.mpr
    rintro _ ⟨z,((hz|rfl)|rfl),rfl⟩
    · exact preserve q hz
    · exact recover q _ (fan_adj D _) (fan_adj D _) he
    · exact recover q _ (fan_adj D _) (fan_adj D _) hf
  have hz : U ≤ LinearMap.ker (project v) := by
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact block_off true (hz.elim (fun h => h.elim And.right
      (fun e' => e'.symm ▸ fan_off D e)) (fun f' => f'.symm ▸ fan_off D f))
  apply (gain v _ _ hu hz _ li ?_).trans (specialize true (draw v q) G)
  intro i
  fin_cases i
  · exact axis q _ (fan_adj D e.lo) (unscale he.1)
  · exact axis q _ (fan_adj D f.lo) (unscale hf.1)
  · exact axis q _ (fan_adj D j) ht


theorem x_extension (D : Fan G v) (e f : Spokes.Pair)
    (h : twoMore D e f) (dis : Spokes.Disjoint e f) :
    cofactor n G = cofactor n (without G v) + 5 := by
  have lo := lower D e f dis
  rw [h] at lo
  have hi := (star_bound (D.basic (cofactor_rules n))).2
  rw [D.rel_star] at hi
  omega

end Graver.Comparison.Crossing

namespace Graver.Comparison
open Spokes

/-- Only the double-V cofactor extension remains. The old deletion
is assumed independent. The two augmented choices are separate. -/
def DoubleV : Prop :=
  ∀ {n : ℕ} {G : Family (Graver.Edge n)} {v : Fin n} (D : Fan G v)
    (e f e' f' : Spokes.Pair) (a b : Vertex), cofactor n (without G v) = size (without G v) →
    twoMore D e f → twoMore D e' f' → Vee e f a → Vee e' f' b → a ≠ b →
    cofactor n G = size G

theorem DoubleV.extensions (dv : DoubleV) : XandV := by
  apply IndependentExtensions.toRank
  refine ⟨?_,dv⟩
  intro n G v D e f old h dis
  have count : valence G v = 5 := by
    rw [← card_neighbors,← Fintype.card_coe,← Fintype.card_congr D.label.toEquiv]
    rfl
  rw [Crossing.x_extension D e f h dis,old,add_comm,← count]
  exact Graver.partition G v

theorem DoubleV.weak (dv : DoubleV) : WeakOrder := weak_order dv.extensions

end Graver.Comparison
