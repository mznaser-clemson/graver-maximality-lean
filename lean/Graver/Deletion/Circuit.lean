import Graver.Complete
import Graver.Spokes.Zero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # The K₅ circuit rule for the two generic matrices

Six explicit equilibrium conditions give the upper rank bound. The
zero-extension rule then forces tightness on K₅ with one edge removed.
The last step transports this to the degree-four incident-edge rule.
-/

noncomputable section
namespace Graver.Deletion.Circuit
open Graver Spokes Complete Finset
open scoped Classical
variable {n : ℕ} {r : Spokes.Rank (Graver.Edge n)}

def ZeroRule (r : Spokes.Rank (Graver.Edge n)) : Prop :=
  ∀ S v, valence S v ≤ 3 → r S = r (removeVertex touches S v) + valence S v

def CircuitRule (r : Spokes.Rank (Graver.Edge n)) : Prop :=
  ∀ S v, valence S v = 4 → ∀ z, S z → touches z v →
    r.spans (join (erase S z) (neighborsClique touches S v)) z

private theorem attach_three (h : ZeroRule r) {v : Fin n} {S T : Finset (Fin n)}
    (hv : v ∉ S) (ht : T ⊆ S) (hc : T.card ≤ 3) :
    r (attach S v T) = r (onSet S) + T.card := by
  have e := degree_attach hv ht
  rw [h _ v (e.trans_le hc), old hv ht,e]

private theorem small (h : ZeroRule r) (S : Finset (Fin n)) (hs : S.card ≤ 4) :
    2 * r (onSet S) = S.card * (S.card - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show onSet (∅ : Finset (Fin n)) = nullSet by funext e; simp [onSet,nullSet], r.zero]
    simp
  | @insert v S hv ih =>
    rw [card_insert_of_not_mem hv] at hs ⊢
    have eq : onSet (insert v S) = attach S v S := by
      funext e
      simp only [Complete.attach,join,onSet,mem_insert]
      apply propext
      tauto
    rw [eq,attach_three h hv (Subset.refl _) (by omega)]
    have hh := ih (by omega)
    have h3 : S.card ≤ 3 := by omega
    interval_cases S.card <;> simp_all
    omega

/-- Growth by at least three per new vertex transports a full-set upper
bound to every five-set without assuming any circuit in advance. -/
private theorem five (h : ZeroRule r)
    (full : 5 ≤ n → r (allEdges (Graver.Edge n)) + 6 ≤ 3*n)
    (S : Finset (Fin n)) (hs : S.card = 5) : r (onSet S) ≤ 9 := by
  have step : ∀ T : Finset (Fin n),
      r (onSet S) + 3 * (S ∪ T).card ≤ r (onSet (S ∪ T)) + 3 * S.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [union_insert]
      by_cases hmem : v ∈ S ∪ T
      · rw [insert_eq_of_mem hmem]
        exact ih
      obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (s:=S) (n:=3) (by omega)
      have hh : U ⊆ S ∪ T := hu.trans (subset_union_left)
      have ha := attach_three h hmem hh (by omega)
      have le : incl (attach (S ∪ T) v U) (onSet (insert v (S ∪ T))) := by
        rintro e (he|he)
        · exact ⟨mem_insert_of_mem he.1,mem_insert_of_mem he.2⟩
        · exact ⟨insert_subset_insert v hh he.1,insert_subset_insert v hh he.2⟩
      have := r.mono le
      rw [card_insert_of_not_mem hmem]
      omega
  have h₁ := step univ
  have h₂ := card_le_univ S
  rw [Fintype.card_fin] at h₂
  have h₃ := full (by omega)
  rw [show S ∪ univ = univ by ext; simp,card_univ,Fintype.card_fin,
    show onSet (univ : Finset (Fin n)) = allEdges (Graver.Edge n) by
      funext e; simp [onSet,allEdges]] at h₁
  omega

private theorem neighbors {S : Family (Graver.Edge n)} {v w : Fin n} :
    w ∈ (graphOf S).neighborFinset v ↔ adjacent touches S v w := by
  rw [SimpleGraph.mem_neighborFinset,graphOf,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,h,eq⟩,hne⟩
    refine ⟨hne,e,h,?_⟩
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ⟨.inl h.1,.inr h.2⟩
    · exact ⟨.inr h.2,.inl h.1⟩
  · rintro ⟨hne,e,hs,hv,hw⟩
    refine ⟨⟨e,hs,Sym2.eq_iff.mpr ?_⟩,hne⟩
    rcases hv with hv|hv <;> rcases hw with hw|hw
    · exact (hne (hv.symm.trans hw)).elim
    · exact .inl ⟨hv,hw⟩
    · exact .inr ⟨hw,hv⟩
    · exact (hne (hv.symm.trans hw)).elim

theorem from_upper (h : ZeroRule r)
    (full : 5 ≤ n → r (allEdges (Graver.Edge n)) + 6 ≤ 3*n) : CircuitRule r := by
  intro S v hv z hz htv
  let N := (graphOf S).neighborFinset v
  have hN : N.card = 4 := by
    rw [← degreeOf,← SimpleGraph.card_neighborFinset_eq_degree] at hv
    exact hv
  have hnot : v ∉ N := fun hv => (neighbors.mp hv).1 rfl
  obtain ⟨w,hw,he⟩ : ∃ w, w ∈ N ∧ pairOf z = s(v,w) := by
    rcases htv with hv|hv
    · exact ⟨z.val.2,neighbors.mpr ⟨hv ▸ z.property.ne,z,hz,.inl hv,.inr rfl⟩,
        Sym2.eq_iff.mpr (.inl ⟨hv,rfl⟩)⟩
    · exact ⟨z.val.1,neighbors.mpr ⟨hv ▸ z.property.ne.symm,z,hz,.inr hv,.inl rfl⟩,
        Sym2.eq_iff.mpr (.inr ⟨rfl,hv⟩)⟩
  let T := N.erase w
  have hc : T.card = 3 := by simp [T,card_erase_of_mem hw,hN]
  have ht : T ⊆ N := erase_subset _ _
  have upper := five h full (insert v N) (by rw [card_insert_of_not_mem hnot,hN])
  have lower := attach_three h hnot ht (by omega)
  have oldRank := small h N (by omega)
  rw [hN] at oldRank
  have sub : incl (add (attach N v T) z) (onSet (insert v N)) := by
    rintro e ((h1|h1)|rfl)
    · exact ⟨mem_insert_of_mem h1.1,mem_insert_of_mem h1.2⟩
    · exact ⟨insert_subset_insert v ht h1.1,insert_subset_insert v ht h1.2⟩
    · rcases Sym2.eq_iff.mp he with h1|h1 <;> simp [onSet,h1.1,h1.2,hw]
  have sp : r.spans (attach N v T) z := by
    have := r.mono sub
    unfold Spokes.Rank.spans
    have ge := r.self_le (attach N v T) z
    omega
  apply r.spans_mono _ sp
  intro e hmem
  by_cases hv' : touches e v
  · have hs : onSet (insert v T) e :=
      hmem.resolve_left fun a => hnot (inside a hv')
    have hz' : e ≠ z := by
      rintro rfl
      have hm : touches e w := by
        rcases Sym2.eq_iff.mp he with hh|hh
        · exact .inr hh.2
        · exact .inl hh.1
      have hn := mem_insert.mp (inside hs hm)
      exact not_mem_erase w N (hn.resolve_left (fun hh => hnot (hh ▸ hw)))
    have aux (u) (hu : u ∈ T) (he : pairOf e = s(v,u)) : S e := by
      have adj := neighbors.mp (ht hu)
      have hp : u ∈ (graphOf S).neighborFinset v := neighbors.mpr adj
      rw [SimpleGraph.mem_neighborFinset,graphOf,SimpleGraph.fromEdgeSet_adj] at hp
      obtain ⟨⟨f,hf,ef⟩,_⟩ := hp
      exact injPair (ef.trans he.symm) ▸ hf
    refine .inl ⟨?_,hz'⟩
    rcases hv' with h1|h1
    · exact aux _ ((mem_insert.mp hs.2).resolve_left
        (fun h2 => e.property.ne (h1.trans h2.symm))) (Sym2.eq_iff.mpr (.inl ⟨h1,rfl⟩))
    · exact aux _ ((mem_insert.mp hs.1).resolve_left
        (fun h2 => e.property.ne (h2.trans h1.symm))) (Sym2.eq_iff.mpr (.inr ⟨rfl,h1⟩))
  · refine .inr ⟨hv',?_⟩
    intro u hu
    apply neighbors.mp
    rcases hmem with h1|h1
    · exact inside h1 hu
    · exact ht ((mem_insert.mp (inside h1 hu)).resolve_left (fun e => hv' (e ▸ hu)))

open Matrix
abbrev Vec (R : Type) := Fin 3 → R
abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R

/-- The three moment constraints in each representation. -/
def moment {R : Type} [CommRing R] (co : Bool) (p : Vec R) : Mat R :=
  if co then !![p 1, -p 0, 0; 0,p 1,-p 0; p 1 ^ 2,-2 * p 0 * p 1,p 0 ^ 2]
  else !![0,p 2,-p 1; -p 2,0,p 0; p 1,-p 0,0]

def balance (H : Fin n → Mat (FieldAt n)) :
    (Slot n → FieldAt n) →ₗ[FieldAt n] Vec (FieldAt n) × Vec (FieldAt n) where
  toFun f := ∑ v, ((fun i => f (v,i)), H v *ᵥ (fun i => f (v,i)))
  map_add' f g := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    exact Prod.ext rfl (mulVec_add (H v) (fun i => f (v,i)) (fun i => g (v,i)))
  map_smul' a f := by
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro v _
    exact Prod.ext rfl (mulVec_smul (H v) a (fun i => f (v,i)))

def load (v : Fin n) (u : Vec (FieldAt n)) (j : Slot n) : FieldAt n :=
  if j.1 = v then u j.2 else 0

theorem balance_load (H : Fin n → Mat (FieldAt n)) (v : Fin n) (u : Vec (FieldAt n)) :
    balance H (load v u) = (u,H v *ᵥ u) := by
  change (∑ w, ((fun i => load v u (w,i)), H w *ᵥ (fun i => load v u (w,i)))) = _
  rw [sum_eq_single v]
  · simp [load]
  · intro w _ h
    have eq : (fun i => load v u (w,i)) = 0 := by funext i; simp [load,h]
    rw [eq,mulVec_zero]
    rfl
  · simp

theorem balance_bar (H : Fin n → Mat (FieldAt n)) (e : Graver.Edge n)
    (u : Vec (FieldAt n)) :
    balance H (bar e u) = (0,H e.val.1 *ᵥ u - H e.val.2 *ᵥ u) := by
  have he : bar e u = load e.val.1 u - load e.val.2 u := by
    funext j
    by_cases h : j.1 = e.val.1
    · simp [bar,load,h,e.property.ne]
    · simp [bar,load,h]; split <;> simp
  rw [he,map_sub,balance_load,balance_load,Prod.mk_sub_mk,sub_self]

def test {R : Type} [CommRing R] (H : Fin n → Mat R)
    (a b c : Fin n) (k : Fin 3) : Mat R :=
  Matrix.of ![(H b).col 1 - (H a).col 1, (H b).col 2 - (H a).col 2,
    (H c).col k - (H a).col k]

theorem onto_balance (H : Fin n → Mat (FieldAt n)) (a b c : Fin n) (k : Fin 3)
    (hd : (test H a b c k).det ≠ 0) : Function.Surjective (balance H) := by
  let P := LinearMap.range (balance H)
  have hp (v : Fin n) (j : Fin 3) : (0,(H v).col j - (H a).col j) ∈ P := by
    let u : Vec (FieldAt n) := Pi.single j 1
    refine ⟨load v u - load a u,?_⟩
    rw [map_sub,balance_load,balance_load,Prod.mk_sub_mk,sub_self]
    simp [u,mulVec_single_one]; rfl
  have hl := linearIndependent_rows_of_det_ne_zero hd
  have ht := hl.span_eq_top_of_card_eq_finrank (by simp)
  have aux : ∀ y ∈ Submodule.span (FieldAt n) (Set.range (test H a b c k).row),
      ((0 : Vec (FieldAt n)),y) ∈ P := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      fin_cases i
      · exact hp b 1
      · exact hp b 2
      · exact hp c k
    | zero => exact P.zero_mem
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul d x _ hx => simpa using P.smul_mem d hx
  rintro ⟨x,y⟩
  have hm : (x,H a *ᵥ x) ∈ P := ⟨load a x,balance_load H a x⟩
  have hz := aux (y - H a *ᵥ x) (by rw [ht]; trivial)
  change (x,y) ∈ P
  simpa using P.add_mem hz hm

def arm {R : Type} [CommRing R] (co : Bool) (p : Fin n → Vec R) :=
  fun v => moment co (p v)

def probe {R : Type} [CommRing R] (co : Bool) (p : Fin n → Vec R)
    (a b c : Fin n) := test (arm co p) a b c (if co then 1 else 2)

theorem map_probe {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (co : Bool) (p : Fin n → Vec R) (a b c : Fin n) :
    f (probe co p a b c).det = (probe co (fun v i => f (p v i)) a b c).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  cases co <;> fin_cases i <;> fin_cases j <;>
    simp [probe,test,arm,moment,Matrix.col,map_ofNat]

/-- A single rational placement witnesses independence of six equilibrium
conditions for each matrix. The specialization is made before passing to
the fraction field. -/
theorem probe_ne (co : Bool) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (probe co (@pos n) a b c).det ≠ 0 := by
  let X : Fin n → Vec (Poly n) := fun v i => MvPolynomial.X (v,i)
  let p : Fin n → Vec ℚ := fun v =>
    if v = b then ![1,0,0] else if v = c then ![0,1,0] else ![0,0,0]
  have hw : (probe co p a b c).det ≠ 0 := by
    have h₀ : p a = ![0,0,0] := by simp [p,hab,hac]
    have h₁ : p b = ![1,0,0] := by simp [p]
    have h₂ : p c = ![0,1,0] := by simp [p,hbc.symm]
    unfold probe test arm
    rw [h₀,h₁,h₂]
    cases co <;> simp [det_fin_three,Matrix.cons_val,Matrix.col,moment]
  have hn : (probe co X a b c).det ≠ 0 := by
    intro h
    let f := MvPolynomial.eval (fun j : Slot n => p j.1 j.2)
    have he := map_probe f co X a b c
    rw [h,map_zero] at he
    exact hw (by simpa [f,X] using he.symm)
  let i := algebraMap (Poly n) (FieldAt n)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  change (probe co (fun v j => i (X v j)) a b c).det ≠ 0
  rw [← map_probe]
  exact fun h => hn (hi (h.trans (map_zero i).symm))

def direction (co : Bool) (e : Graver.Edge n) (k : Fin 3) : FieldAt n :=
  if co then
    if k = 0 then diff e 0 ^ 2 else if k = 1 then diff e 0 * diff e 1 else diff e 1 ^ 2
  else diff e k

theorem vanishes (co : Bool) (e : Graver.Edge n) :
    balance (arm co pos) (bar e (direction co e)) = 0 := by
  rw [balance_bar]
  apply Prod.ext
  · rfl
  change moment co (pos e.val.1) *ᵥ direction co e -
    moment co (pos e.val.2) *ᵥ direction co e = 0
  funext i
  cases co <;> fin_cases i <;>
    simp [moment, Matrix.mulVec,vec3_dotProduct,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,direction,diff] <;> ring

/-- The Maxwell upper bound from six independent conditions on row loads. -/
theorem upper (co : Bool) (hn : 3 ≤ n) :
    rowRank (FieldAt n) (fun e : Graver.Edge n => bar e (direction co e))
      (allEdges (Graver.Edge n)) + 6 ≤ 3*n := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let H := arm co (@pos n)
  have hd := probe_ne co a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
  have ho := onto_balance H a b c (if co then 1 else 2) hd
  have hr := (balance H).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ho,finrank_top,Module.finrank_prod] at hr
  simp [Slot,Vec] at hr
  have inc : rows (FieldAt n) (fun e => bar e (direction co e))
      (allEdges (Graver.Edge n)) ≤ LinearMap.ker (balance H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,_,rfl⟩
    exact vanishes co e
  have le := Submodule.finrank_mono inc
  change Module.finrank (FieldAt n) (rows (FieldAt n)
    (fun e => bar e (direction co e)) (allEdges (Graver.Edge n))) + 6 ≤ 3*n
  apply le_trans (Nat.add_le_add_right le 6)
  rw [add_comm]
  simpa [Nat.mul_comm] using hr.le

theorem spatial_circuit : CircuitRule (spatial n) :=
  from_upper Graver.Zero.spatial_zero (fun h => upper false (by omega))

theorem cofactor_circuit : CircuitRule (cofactor n) :=
  from_upper Graver.Zero.cofactor_zero (fun h => upper true (by omega))

end Graver.Deletion.Circuit
