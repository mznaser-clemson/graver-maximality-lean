import Graver.Specialization
import Graver.Spatial.Midpoint
import Graver.Spokes.Zero

open scoped Classical
noncomputable section
namespace Graver.One
open Spokes Zero Submodule Module Finset
variable {n : ℕ}

def direct {R : Type} [CommRing R] (v w : Fin n) (x : Fin 3 → R) (j : Slot n) :=
  if j.1 = v then x j.2 else if j.1 = w then -x j.2 else 0

def testRow {R : Type} [CommRing R] (co : Bool) (p : Slot n → R) (e : Graver.Edge n) :=
  direct e.val.1 e.val.2 (spoke co p e.val.1 e.val.2)

theorem eval_row {R L : Type} [CommRing R] [CommRing L] (f : R →+* L) (co : Bool)
    (p : Slot n → R) (e : Graver.Edge n) (j : Slot n) :
    f (testRow co p e j) = testRow co (f ∘ p) e j := by
  simp only [testRow,direct]
  split_ifs <;> simp [spoke,Zero.direction] <;> split_ifs <;> simp

theorem specialize (co : Bool) (p : Slot n → FieldAt n) (A : Family (Graver.Edge n)) :
    rowRank (FieldAt n) (testRow co p) A ≤ rowRank (FieldAt n) (row co) A := by
  let ψ := algebraMap (Poly n) (FieldAt n)
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) p
  let x : Slot n → Poly n := MvPolynomial.X
  have h := generic_bound (testRow co x) φ ψ (IsFractionRing.injective _ _) A
  have idp : φ ∘ x = p := funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
  simp only [eval_row,idp] at h
  exact h

theorem incident {v a : Fin n} {A : Family (Graver.Edge n)}
    (co : Bool) (p : Slot n → FieldAt n) (adj : adjacent touches A v a) :
    direct v a (spoke co p v a) ∈ rows (FieldAt n) (testRow co p) A := by
  obtain ⟨ne,e,he,hv,ha⟩ := adj
  have h : testRow co p e ∈ rows (FieldAt n) (testRow co p) A :=
    subset_span ⟨e,he,rfl⟩
  rcases hv with hv|hv <;> rcases ha with ha|ha
  · exact (ne (hv.symm.trans ha)).elim
  · unfold testRow at h
    rw [hv,ha] at h
    exact h
  · unfold testRow at h
    rw [hv,ha] at h
    cases co
    · convert h using 1
      funext j
      simp only [direct,spoke,direction]
      split_ifs <;> first | contradiction | omega | ring
    · convert (neg_mem h) using 1
      funext j
      simp only [direct,spoke,direction,Pi.neg_apply]
      split_ifs <;> first | contradiction | omega | ring
  · exact (ne (hv.symm.trans ha)).elim

def project (v : Fin n) : (Slot n → FieldAt n) →ₗ[FieldAt n] (Fin 3 → FieldAt n) where
  toFun x i := x (v,i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem gain (v : Fin n) (P U : Submodule (FieldAt n) (Slot n → FieldAt n))
    (hu : U ≤ P) (hz : U ≤ LinearMap.ker (project v))
    (f : Fin 3 → Fin 3 → FieldAt n) (li : LinearIndependent (FieldAt n) f)
    (hit : ∀ i, ∃ y ∈ P, project v y = f i) :
    finrank (FieldAt n) U + 3 ≤ finrank (FieldAt n) P := by
  let g := (project v).domRestrict P
  have hr : span (FieldAt n) (Set.range f) ≤ LinearMap.range g := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy,eq⟩ := hit i
    exact ⟨⟨y,hy⟩,eq⟩
  have b := Submodule.finrank_mono hr
  rw [finrank_span_eq_card li,Fintype.card_fin] at b
  have k : U ≤ (LinearMap.ker g).map P.subtype := by
    unfold g
    rw [LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype]
    exact le_inf hu hz
  have c := (Submodule.finrank_mono k).trans (Submodule.finrank_map_le _ _)
  have := g.finrank_range_add_finrank_ker
  omega

theorem graph_adj (A : Family (Graver.Edge n)) (v a : Fin n) :
    a ∈ (graphOf A).neighborFinset v ↔ adjacent touches A v a := by
  rw [SimpleGraph.mem_neighborFinset,graphOf,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, eq⟩, ne⟩
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ⟨ne,e,he,.inl h.1,.inr h.2⟩
    · exact ⟨ne,e,he,.inr h.2,.inl h.1⟩
  · rintro ⟨ne,e,he,hv,ha⟩
    refine ⟨⟨e,he,Sym2.eq_iff.mpr ?_⟩,ne⟩
    unfold touches at *
    omega

theorem other_two {A : Family (Graver.Edge n)} {v a b : Fin n}
    (h : valence A v = 4) (ab : a ≠ b)
    (ha : adjacent touches A v a) (hb : adjacent touches A v b) :
    ∃ c d, adjacent touches A v c ∧ adjacent touches A v d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  let S := (graphOf A).neighborFinset v
  have ca : S.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree,degreeOf,h]
  have ma : a ∈ S := (graph_adj _ _ _).mpr ha
  have mb : b ∈ S.erase a := mem_erase.mpr ⟨ab.symm,(graph_adj _ _ _).mpr hb⟩
  have rem : ((S.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem mb,card_erase_of_mem ma,ca]
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp rem
  have cm : c ∈ (S.erase a).erase b := by simp [eq]
  have dm : d ∈ (S.erase a).erase b := by simp [eq]
  simp only [mem_erase] at cm dm
  exact ⟨c,d,(graph_adj _ _ _).mp cm.2.2,(graph_adj _ _ _).mp dm.2.2,
    cm.2.1.symm,dm.2.1.symm,cm.1.symm,dm.1.symm,cd⟩

theorem upper (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n) {a : Fin n}
    (ha : adjacent touches A v a) (h : valence A v = 4) :
    rowRank (FieldAt n) (row co) A ≤
      rowRank (FieldAt n) (row co) (removeVertex touches A v) + 4 := by
  obtain ⟨_,e,he,ht,_⟩ := ha
  let B := Spokes.erase A e
  have sm : valence B v < valence A v :=
    count_lt (fun _ h => ⟨h.1.1,h.2⟩) _ (f := e) (by simp [listing])
      ⟨he,ht⟩ (fun h => h.1.2 rfl)
  let r := rowRank (FieldAt n) (row (n:=n) co)
  have old := r.mono (show incl (removeVertex touches B v) (removeVertex touches A v)
    from fun _ h => ⟨h.1.1,h.2⟩)
  have hi := (r.mono (incl_erase_add A e)).trans (r.unit B e)
  have eq : r B = r (removeVertex touches B v) + valence B v :=
    zeroExtension co B v (by omega)
  change r A ≤ r (removeVertex touches A v) + 4
  omega

def position (v a b : Fin n) (s : Slot n) : FieldAt n :=
  if s.1 = v then Midpoint.center a b s.2 else pos s.1 s.2

theorem change_spoke (co : Bool) {v a b w : Fin n} (h : v ≠ w) :
    spoke co (position v a b) v w = Zero.direction co (Midpoint.direction a b w) := by
  unfold spoke
  funext i
  simp [position,h.symm,Midpoint.direction]
  rfl

theorem paired (co : Bool) {v : Fin n} {e : Graver.Edge n}
    {A : Family (Graver.Edge n)} (ha : adjacent touches A v e.val.1)
    (hb : adjacent touches A v e.val.2) :
    row co e ∈ rows (FieldAt n) (testRow co (position v e.val.1 e.val.2)) A := by
  let a := e.val.1
  let b := e.val.2
  let p := position v a b
  let P := rows (FieldAt n) (testRow co p) A
  let x := Zero.direction co (Midpoint.direction a b a)
  have l := incident co p ha
  have r := incident co p hb
  unfold p at l r
  rw [change_spoke co ha.1] at l
  rw [change_spoke co hb.1] at r
  have h : direct v b x ∈ P := by
    cases co
    · rw [Midpoint.spatial_opposite] at r
      apply neg_mem_iff.mp
      convert r using 1
      funext j
      simp [direct,x,Zero.direction,b]
      split_ifs <;> simp
    · change direct v b (Midpoint.square (Midpoint.direction a b b)) ∈ P at r
      rw [Midpoint.cofactor_opposite] at r
      exact r
  have ab : a ≠ b := e.property.ne
  have va : v ≠ a := ha.1
  have vb : v ≠ b := hb.1
  have rep : direct a b x = direct v b x - direct v a x := by
    funext j
    simp only [direct,Pi.sub_apply]
    split_ifs <;> first | omega | ring
  have both : direct a b x ∈ P := rep.symm ▸ P.sub_mem h l
  have factor : ∃ t : FieldAt n, Zero.direction co (diff e) = t • x := by
    cases co
    · exact ⟨-2,Midpoint.spatial_pair a b⟩
    · exact ⟨4,Midpoint.cofactor_pair a b⟩
  obtain ⟨t,ht⟩ := factor
  change direct a b (Zero.direction co (diff e)) ∈ P
  rw [ht]
  convert P.smul_mem t both using 1
  funext j
  simp only [direct,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem oneExtension (co : Bool) (A : Family (Graver.Edge n)) (v : Fin n)
    (four : valence A v = 4) (e : Graver.Edge n) (he : neighborsClique touches A v e)
    (fresh : ¬ (rowRank (FieldAt n) (row co)).spans (removeVertex touches A v) e) :
    rowRank (FieldAt n) (row co) A =
      rowRank (FieldAt n) (row co) (removeVertex touches A v) + 4 := by
  let a := e.val.1
  let b := e.val.2
  let p := position v a b
  let B := removeVertex touches A v
  let U := rows (FieldAt n) (row co) (Spokes.add B e)
  let P := rows (FieldAt n) (testRow co p) A
  let r := rowRank (FieldAt n) (row (n:=n) co)
  have ha : adjacent touches A v a := he.2 _ (.inl rfl)
  have hb : adjacent touches A v b := he.2 _ (.inr rfl)
  have ab : a ≠ b := e.property.ne
  apply Nat.le_antisymm (upper co A v ha four)
  have hu : U ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz|rfl
    · have left : z.val.1 ≠ v := fun h => hz.2 (.inl h)
      have right : z.val.2 ≠ v := fun h => hz.2 (.inr h)
      have eq : row co z = testRow co p z := by
        change direct z.val.1 z.val.2 (Zero.direction co (diff z)) = _
        unfold testRow spoke
        simp [diff,p,position,left,right]
        rfl
      rw [eq]
      exact subset_span ⟨z,hz.1,rfl⟩
    · exact paired co ha hb
  have hz : U ≤ LinearMap.ker (project v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    have free : ¬ touches z v := hz.elim And.right (fun h => h.symm ▸ he.1)
    exact block_off co free
  obtain ⟨c,d,hc,hd,ac,ad,bc,bd,cd⟩ := other_two four ab ha hb
  let u := fun t => Zero.direction co (Midpoint.direction a b t)
  have li : LinearIndependent (FieldAt n) ![u a,u c,u d] := by
    cases co
    · exact Midpoint.spatial_independent a b c d ab ac ad bc bd cd
    · exact Midpoint.cofactor_independent a b c d ab ac ad bc bd cd
  have lift (t) (ht : adjacent touches A v t) : ∃ y ∈ P, project v y = u t := by
    have h := incident co p ht
    unfold p at h
    rw [change_spoke co ht.1] at h
    refine ⟨direct v t (u t),h,?_⟩
    funext i
    change direct v t (u t) (v,i) = _
    simp [direct]
  have lower : r (Spokes.add B e) + 3 ≤ r A := by
    apply (gain v P U hu hz _ li ?_).trans (specialize co p A)
    intro i
    fin_cases i
    · exact lift a ha
    · exact lift c hc
    · exact lift d hd
  change ¬ r (Spokes.add B e) = r B at fresh
  have := r.self_le B e
  change r B + 4 ≤ r A
  omega
end Graver.One

