import Graver.Spokes.Isolated
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Zero-extension for both generic row matrices. To separate a fresh
spoke from at most two others, test its block at the fresh label against
the determinant completed by the competing blocks. A specialization to
small rational coordinates proves that determinant is nonzero over the
generic field. No distinctness of the specialized points outside the
star is needed. -/

noncomputable section
namespace Graver.Zero
open Spokes Submodule

variable {n : ℕ}

/-- The true value selects cofactor directions. -/
def direction {R : Type} [CommRing R] (co : Bool) (x : Fin 3 → R) (i : Fin 3) : R :=
  if co then (if i = 0 then x 0 ^ 2 else if i = 1 then x 0 * x 1 else x 1 ^ 2)
  else x i

def row (co : Bool) (e : Graver.Edge n) := bar e (direction co (diff e))

def other (v : Fin n) (e : Graver.Edge n) :=
  if e.val.1 = v then e.val.2 else e.val.1

theorem other_ne {v : Fin n} {e : Graver.Edge n} (_h : touches e v) : other v e ≠ v := by
  have ne := ne_of_lt e.property
  unfold other
  split_ifs with h'
  · exact fun h'' => ne (h'.trans h''.symm)
  · exact h'

theorem other_inj {v : Fin n} {e f : Graver.Edge n} (he : touches e v) (hf : touches f v)
    (h : other v e = other v f) : e = f := by
  have lt := e.property
  have lt' := f.property
  apply Subtype.ext
  apply Prod.ext <;> unfold other at h <;> unfold touches at he hf <;>
    split_ifs at h <;> omega

def block {R : Type} (v : Fin n) (f : Slot n → R) : Fin 3 → R :=
  fun i => f (v,i)

def spoke {R : Type} [CommRing R] (co : Bool) (p : Slot n → R)
    (v a : Fin n) : Fin 3 → R := direction co fun i => p (v,i) - p (a,i)

def generic (s : Slot n) := pos s.1 s.2

theorem block_incident (co : Bool) {v : Fin n} {e : Graver.Edge n} (ht : touches e v) :
    block v (row co e) = spoke co generic v (other v e) ∨
    block v (row co e) = -spoke co generic v (other v e) := by
  by_cases h : e.val.1 = v
  · left
    funext i
    simp [block,row,bar,diff,spoke,other,h,generic,direction]
  · have h' := Or.resolve_left ht h
    cases co
    · left
      funext i
      simp [block,row,bar,diff,spoke,other,h,h',generic,direction,Ne.symm h]
    · right
      funext i
      simp [block,row,bar,diff,spoke,other,h,h',generic,direction,Ne.symm h]
      split_ifs <;> ring

theorem block_off (co : Bool) {v : Fin n} {e : Graver.Edge n} (ht : ¬ touches e v) :
    block v (row co e) = 0 := by
  have h : v ≠ e.val.1 := fun he => ht (Or.inl he.symm)
  have h' : v ≠ e.val.2 := fun he => ht (Or.inr he.symm)
  funext i
  simp [block,row,bar,h,h']

section Determinant
variable {R S : Type} [CommRing R] [CommRing S]

def det (x y z : Fin 3 → R) : R :=
  x 0 * (y 1*z 2-y 2*z 1) - x 1 * (y 0*z 2-y 2*z 0) + x 2 * (y 0*z 1-y 1*z 0)

theorem map_det (f : R →+* S) (x y z : Fin 3 → R) :
    f (det x y z) = det (f ∘ x) (f ∘ y) (f ∘ z) := by simp [det]

theorem map_spoke (co : Bool) (f : R →+* S) (p : Slot n → R) (v a : Fin n) :
    f ∘ spoke co p v a = spoke co (f ∘ p) v a := by
  funext i
  simp only [Function.comp_apply,spoke,direction]
  split_ifs <;> simp

def e₁ (R : Type) [CommRing R] (i : Fin 3) : R := if i = 1 then 1 else 0
def e₂ (R : Type) [CommRing R] (i : Fin 3) : R := if i = 2 then 1 else 0

theorem map_e₁ (f : R →+* S) : f ∘ e₁ R = e₁ S := by
  funext i
  simp only [Function.comp_apply,e₁]
  split_ifs <;> simp

theorem map_e₂ (f : R →+* S) : f ∘ e₂ R = e₂ S := by
  funext i
  simp only [Function.comp_apply,e₂]
  split_ifs <;> simp

end Determinant


def test {R : Type} [CommRing R] (co : Bool) (p : Slot n → R) (v a b c : Fin n) :=
  det (spoke co p v a)
    (if b = v then e₁ R else spoke co p v b)
    (if c = v then e₂ R else spoke co p v c)

theorem map_test {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (co : Bool) (p : Slot n → R) (v a b c : Fin n) :
    f (test co p v a b c) = test co (f ∘ p) v a b c := by
  unfold test
  split_ifs <;> rw [map_det] <;> simp only [map_spoke,map_e₁,map_e₂]

/-- The three possible noncentral positions are (1,0,0), (1,1,0)
and (0,1,1). A missing competitor is encoded by the central label. -/
def sample (v a b : Fin n) (s : Slot n) : ℚ :=
  if s.1 = v then 0 else if s.1 = a then (if s.2 = 0 then 1 else 0)
  else if s.1 = b then (if s.2 = 2 then 0 else 1)
  else if s.2 = 0 then 0 else 1

theorem sample_test (co : Bool) (v a b c : Fin n) (av : a ≠ v)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ v → c ≠ b) :
    test co (sample v a b) v a b c ≠ 0 := by
  have n₀ : (0 : Fin 3) ≠ 2 := by decide
  have n₁ : (1 : Fin 3) ≠ 2 := by decide
  have n₂ : (2 : Fin 3) ≠ 0 := by decide
  have n₃ : (2 : Fin 3) ≠ 1 := by decide
  by_cases cv : c = v
  · subst c
    by_cases bv : b = v <;> cases co <;>
      norm_num [test,det,spoke,direction,sample,av,ba,bv,e₁,e₂,n₀,n₁,n₂,n₃]
  · specialize cb cv
    by_cases bv : b = v <;> cases co <;>
      norm_num [test,det,spoke,direction,sample,av,ba,bv,ca,cb,cv,e₁,e₂,n₀,n₁,n₂,n₃]

theorem generic_test (co : Bool) (v a b c : Fin n) (av : a ≠ v)
    (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ v → c ≠ b) :
    test co generic v a b c ≠ 0 := by
  let X : Slot n → Poly n := MvPolynomial.X
  let f := algebraMap (Poly n) (FieldAt n)
  let g := MvPolynomial.eval (sample v a b)
  have fe : f ∘ X = generic := rfl
  have ge : g ∘ X = sample v a b := funext fun i => MvPolynomial.eval_X i
  intro hn
  have hp : test co X v a b c = 0 := by
    apply IsFractionRing.injective (Poly n) (FieldAt n)
    change f _ = f _
    rw [map_test,fe,hn,map_zero]
  apply sample_test co v a b c av ba ca cb
  rw [← ge,← map_test,hp,map_zero]

def tester (v : Fin n) (y z : Fin 3 → FieldAt n) :
    (Slot n → FieldAt n) →ₗ[FieldAt n] FieldAt n where
  toFun f := det (block v f) y z
  map_add' := by intro f g; simp [block,det]; ring
  map_smul' := by intro a f; simp [block,det]; ring

theorem det_zero {R : Type} [CommRing R] (x y z : Fin 3 → R)
    (h : x = y ∨ x = -y ∨ x = z ∨ x = -z ∨ x = 0) : det x y z = 0 := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [det] <;> ring

theorem separate (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n)
    (e : Graver.Edge n) (he : touches e v) (b c : Fin n)
    (ba : b ≠ other v e) (ca : c ≠ other v e) (cb : c ≠ v → c ≠ b)
    (cover : ∀ f, A f → touches f v → other v f = b ∨ other v f = c) :
    ¬ (rowRank (FieldAt n) (row co)).spans A e := by
  let y := if b = v then e₁ (FieldAt n) else spoke co generic v b
  let z := if c = v then e₂ (FieldAt n) else spoke co generic v c
  have sub : rows (FieldAt n) (row co) A ≤ LinearMap.ker (tester v y z) := by
    apply span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change det (block v (row co f)) y z = 0
    apply det_zero
    by_cases h : touches f v
    · have ne := other_ne h
      have eq := block_incident co h
      rcases cover f hf h with rfl|rfl
      · simp only [y,if_neg ne]
        exact eq.imp_right Or.inl
      · simp only [z,if_neg ne]
        exact Or.inr (Or.inr (eq.imp_right Or.inl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (block_off co h))))
  intro h
  have hz := sub ((Isolated.spans_iff _ _ _).mp h)
  change det (block v (row co e)) y z = 0 at hz
  apply generic_test co v (other v e) b c (other_ne he) ba ca cb
  change det (spoke co generic v (other v e)) y z = 0
  rcases block_incident co he with eq|eq
  · rwa [eq] at hz
  · rw [eq] at hz
    have neg : ∀ u : Fin 3 → FieldAt n, det (-u) y z = -det u y z := by
      intro u; simp [det]; ring
    rwa [neg,neg_eq_zero] at hz

/-- If the other incident edges are a list of at most two, use their
endpoints as the second and third columns of the separating determinant. -/
theorem new_spoke (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n)
    (e : Graver.Edge n) (he : touches e v) (fresh : ¬ A e)
    (xs : List (Graver.Edge n)) (short : xs.length ≤ 2) (simple : xs.Nodup)
    (hits : ∀ f, f ∈ xs ↔ A f ∧ touches f v) :
    ¬ (rowRank (FieldAt n) (row co)).spans A e := by
  have av := (other_ne he).symm
  have away (f : Graver.Edge n) (h : f ∈ xs) : other v f ≠ other v e := by
    obtain ⟨hf,hv⟩ := (hits f).mp h
    exact fun p => fresh (other_inj hv he p ▸ hf)
  match xs with
  | [] =>
    apply separate co A v e he v v av av (fun h => h)
    intro f hf hv
    exact False.elim (List.not_mem_nil ((hits f).mpr ⟨hf,hv⟩))
  | [f] =>
    apply separate co A v e he (other v f) v (away f (by simp)) av (by simp)
    intro g hg hv
    exact Or.inl (congrArg (other v) (List.mem_singleton.mp ((hits g).mpr ⟨hg,hv⟩)))
  | [f,g] =>
    have hf := ((hits f).mp (by simp)).2
    have hg := ((hits g).mp (by simp)).2
    have ne : other v g ≠ other v f := by
      intro eq
      have id := other_inj hg hf eq
      simp [id] at simple
    apply separate co A v e he (other v f) (other v g)
      (away f (by simp)) (away g (by simp)) (fun _ => ne)
    intro z hz hv
    have mem := (hits z).mpr ⟨hz,hv⟩
    simp at mem
    exact mem.imp (congrArg (other v)) (congrArg (other v))
  | _::_::_::_ => simp at short

theorem rank_by_list (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n)
    (xs : List (Graver.Edge n)) (short : xs.length ≤ 3) (simple : xs.Nodup)
    (hits : ∀ f, f ∈ xs ↔ A f ∧ touches f v) :
    rowRank (FieldAt n) (row co) A =
      rowRank (FieldAt n) (row co) (removeVertex touches A v) + xs.length := by
  induction xs generalizing A with
  | nil =>
    have eq : removeVertex touches A v = A := by
      funext e
      exact propext ⟨And.left,fun h => ⟨h,fun hv =>
        List.not_mem_nil ((hits e).mpr ⟨h,hv⟩)⟩⟩
    rw [eq,List.length_nil,Nat.add_zero]
  | cons e xs ih =>
    obtain ⟨he,hv⟩ := (hits e).mp (by simp)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp simple
    rw [List.length_cons] at short ⊢
    have hs (f : Graver.Edge n) : f ∈ xs ↔ erase A e f ∧ touches f v := by
      constructor
      · intro hf
        obtain ⟨ha,ht⟩ := (hits f).mp (List.mem_cons_of_mem _ hf)
        exact ⟨⟨ha,fun h => fresh (h ▸ hf)⟩,ht⟩
      · rintro ⟨⟨ha,ne⟩,ht⟩
        exact (List.mem_cons.mp ((hits f).mpr ⟨ha,ht⟩)).resolve_left ne
    have r := ih (erase A e) (by omega) nd hs
    have old : removeVertex touches (erase A e) v = removeVertex touches A v := by
      funext f
      exact propext ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,fun t => h.2 (t.symm ▸ hv)⟩,h.2⟩⟩
    rw [old] at r
    have back : Spokes.add (erase A e) e = A := by
      funext f
      exact propext ⟨fun h => h.elim And.left (fun h => h.symm ▸ he),
        incl_erase_add A e f⟩
    let m := rowRank (FieldAt n) (row (n := n) co)
    have h := new_spoke co (erase A e) v e hv (fun p => p.2 rfl) xs (by omega) nd hs
    have lo := m.self_le (erase A e) e
    have hi := m.unit (erase A e) e
    unfold Spokes.Rank.spans at h
    rw [back] at h lo hi
    unfold m at lo hi
    omega

/-- Zero-extension for the two exact generic fields and row definitions. -/
theorem zeroExtension (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n)
    (small : valence A v ≤ 3) :
    rowRank (FieldAt n) (row co) A =
      rowRank (FieldAt n) (row co) (removeVertex touches A v) + valence A v := by
  classical
  let xs := (listing n).filter fun e => decide (A e ∧ touches e v)
  have nd : (listing n).Nodup := Finset.nodup_toList _
  have len : valence A v = xs.length := by
    unfold valence degree count xs
    apply congrArg List.length
    apply List.filter_congr
    intro e _
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [len] at small ⊢
  apply rank_by_list co A v xs small (nd.filter _)
  intro f
  simp [xs,listing]

theorem spatial_zero (A : Family (Graver.Edge n)) (v : Fin n)
    (small : valence A v ≤ 3) :
    spatial n A = spatial n (removeVertex touches A v) + valence A v :=
  zeroExtension false A v small

theorem cofactor_zero (A : Family (Graver.Edge n)) (v : Fin n)
    (small : valence A v ≤ 3) :
    cofactor n A = cofactor n (removeVertex touches A v) + valence A v :=
  zeroExtension true A v small

end Graver.Zero

namespace Graver
open Spokes
variable {n : ℕ}

/-- Degree at most three now uses no extension hypotheses. -/
theorem FirstFailure.lowThree (h : FirstFailure n) (A : Family (Edge n)) (v : Fin n)
    (small : valence A v ≤ 3) : spatial n A = cofactor n A := by
  rw [Zero.spatial_zero A v small,Zero.cofactor_zero A v small,
    h.isolated (removeVertex touches A v) v (fun _ g => g.2)]

/-- The remaining degree-four inputs, separated from zero-extension. -/
structure FourRules (r : Spokes.Rank (Edge n)) : Prop where
  oneExtension : ∀ S v, valence S v = 4 →
    ∀ e, neighborsClique touches S v e → ¬ r.spans (removeVertex touches S v) e →
    r S = r (removeVertex touches S v) + 4
  circuit : ∀ S v, valence S v = 4 →
    ∀ z, S z → touches z v → r.spans (join (erase S z) (neighborsClique touches S v)) z

theorem FourRules.spatialLow (sr : FourRules (spatial n)) :
    LowRules (spatial n) touches (listing n) :=
  ⟨Zero.spatial_zero,sr.oneExtension,sr.circuit⟩

theorem FourRules.cofactorLow (cr : FourRules (cofactor n)) :
    LowRules (cofactor n) touches (listing n) :=
  ⟨Zero.cofactor_zero,cr.oneExtension,cr.circuit⟩

theorem FirstFailure.witnessOfFour (h : FirstFailure n)
    (weak : ∀ E, spatial n E ≤ cofactor n E)
    (sr : FourRules (spatial n)) (cr : FourRules (cofactor n)) :
    ∃ B : Family (Edge n), Witness B :=
  h.obtainWitness weak sr.spatialLow cr.cofactorLow

end Graver

