import Graver.Frame.Adjacent
import Graver.Frame.Loss

/-! In the generic graph, a degree-five vertex of affine type has no
neighbor of degree five. -/
noncomputable section
namespace Graver.Stack
open Bridge Generic Spatial Spokes Complete Finset
open scoped Classical

variable {n : ℕ} {G : Family (Edge n)} {i v : Fin n}

abbrev Coordinates (G : Family (Edge n)) (i v : Fin n) :=
  BasisThree (doubleDelete G i v) (completeRest i v)

def field (q : Coordinates G i v) (a : Fin n) :
    Col n →ₗ[FieldAt n] Rate (FieldAt n) (Triple n) :=
  ((Module.Dual.eval (FieldAt n) (Aug n)).comp ((augment a).comp q.move)).flip

theorem fieldValue (q : Coordinates G i v) (a : Fin n) (z : Col n) (m : Triple n) :
    field q a z m = z (augment a (q.move m)) := rfl

theorem fieldSelf (q : Coordinates G i v) (a : Fin n) : field q a (P a) = 0 := by
  apply LinearMap.ext
  intro m
  rw [fieldValue,P_apply]
  exact Bridge.diagonal a _

theorem fieldRate (q : Coordinates G i v) (a b : Fin n) (m : Triple n) :
    (field q b (P a) + field q a (P b)) m = -pairRate a b (q.move m) := by
  rw [LinearMap.add_apply,fieldValue,fieldValue,P_apply,P_apply]
  exact mixed a b _

theorem pairRestrict (q : Coordinates G i v) (u : Velocity n) (h : u ∈ velocities (without G i)) :
    ∃ m, ∀ a ∈ remain i v, ∀ b ∈ remain i v, pairRate a b (q.move m) = pairRate a b u := by
  have h' : u ∈ velocities (doubleDelete G i v) :=
    Submodule.dualAnnihilator_anti (rows_mono _ (show incl (doubleDelete G i v) (without G i)
      from fun _ e => e.1)) h
  obtain ⟨m,hm⟩ := q.represent u h'
  have aux (a b : Fin n) (ha : a ∈ remain i v) (hb : b ∈ remain i v) (ab : a < b) :
      pairRate a b (q.move m) = pairRate a b u := by
    let e : Edge n := ⟨(a,b),ab⟩
    exact (pair_value e _).trans ((hm e ⟨ha,hb⟩).trans (pair_value e _).symm)
  refine ⟨m,fun a ha b hb => ?_⟩
  rcases lt_trichotomy a b with ab|ab|ab
  · exact aux a b ha hb ab
  · simp [ab,pairRate]
  · rw [exchange,exchange a b]
    exact aux b a hb ha ab

theorem pairOld {G : Family (Edge (n+1))} {i v : Fin (n+1)} (q : Coordinates G i v)
    (o : Fin 3) (a b : Fin (n+1)) (ha : a ∈ remain i v) (hb : b ∈ remain i v) :
    (field q b (P a) + field q a (P b)) (Pi.basisFun (FieldAt (n+1)) (Fin 3) o) ∈
      Set.range (Isolated.renameField v) := by
  rw [fieldRate,q.move_basis]
  have aux (x y : Fin (n+1)) (hx : x ∈ remain i v) (hy : y ∈ remain i v) (xy : x < y) :
      -pairRate x y (q.X o) ∈ Set.range (Isolated.renameField v) := by
    let e : Edge (n+1) := ⟨(x,y),xy⟩
    obtain ⟨r,hr⟩ := q.old v restOld o e ⟨hx,hy⟩
    exact ⟨-r,by rw [map_neg,hr,← pair_value]⟩
  rcases lt_trichotomy a b with ab|ab|ab
  · exact aux a b ha hb ab
  · exact ⟨0,by simp [pairRate,ab]⟩
  rw [exchange]
  exact aux b a hb ha ab

theorem pointInj {a b : Fin n}
    (eq : P a = P b) : a = b := by
  by_contra h
  have e := congrArg ((axes n).coord (some 0)) eq
  rw [coord_P,coord_P] at e
  change pos a 0 = pos b 0 at e
  have he := IsFractionRing.injective (Poly n) (FieldAt n) e
  exact h (congrArg Prod.fst (MvPolynomial.X_injective he))


theorem chartOld (c : Chart G i) (m : Plane n) :
    c.motion m ∈ velocities (without G i) := by
  exact add_mem ((velocities _).smul_mem m.1 c.hx) ((velocities _).smul_mem m.2 c.hy)

theorem firstOff {a : J → Fin n} (ha : ∀ j, a j ∈ (neighbors G i).erase v)
    (j : J) : a j ∈ remain i v := by
  obtain ⟨nv,mem⟩ := mem_erase.mp (ha j)
  exact (rest_iff _).mpr ⟨fun e => off_neighbors (e ▸ mem),nv⟩

theorem secondOff {b : J → Fin n} (hb : ∀ j, b j ∈ (neighbors G v).erase i)
    (j : J) : b j ∈ remain i v := by
  obtain ⟨ni,mem⟩ := mem_erase.mp (hb j)
  exact (rest_iff _).mpr ⟨ni,fun e => off_neighbors (e ▸ mem)⟩

theorem noAnchorTriangle (w : Witness G) (li : valence G i = 5)
    (aType : ¬ HasPivot G i) (adj : (graphOf G).Adj i v)
    (a : J → Fin n) (ha : ∀ j, a j ∈ (neighbors G i).erase v)
    (cover : ∀ x ∈ (neighbors G i).erase v, ∃ j, a j = x)
    (q : Coordinates G i v) (c : Chart G i) (k : J) :
    ∃ r s, r ≠ k ∧ s ≠ k ∧ field q (a s) (P (a r)) + field q (a r) (P (a s)) ≠ 0 := by
  by_contra! bad
  let u : Label G i := ⟨v,by simpa [neighbors] using adj⟩
  let t : Label G i := ⟨a k,(mem_erase.mp (ha k)).2⟩
  have get (x : Label G i) (xu : x ≠ u) (xt : x ≠ t) :
      ∃ r, r ≠ k ∧ a r = x.val := by
    obtain ⟨r,hr⟩ := cover x.val (mem_erase.mpr ⟨fun e => xu (Subtype.ext e),x.property⟩)
    exact ⟨r,fun e => xt (Subtype.ext (by rw [← hr,e])),hr⟩
  apply aType
  apply (c.pivot_iff w li).mpr
  refine ⟨u,t,fun e => (mem_erase.mp (ha k)).1 (congrArg Subtype.val e.symm),?_⟩
  intro x y xu xt yu yt
  obtain ⟨r,rk,hr⟩ := get x xu xt
  obtain ⟨s,sk,hs⟩ := get y yu yt
  apply LinearMap.ext
  intro m
  obtain ⟨z,hz⟩ := pairRestrict q (c.motion m) (chartOld c m)
  rw [c.eval,← hr,← hs,← hz (a r) (firstOff ha r) (a s) (firstOff ha s),
    ← fieldRate,bad r s rk sk,LinearMap.zero_apply,LinearMap.zero_apply]

theorem dataAt {G : Family (Edge (n+1))} {i v : Fin (n+1)}
    (w : Witness G) (li : valence G i = 5)
    (aType : ¬ HasPivot G i) (adj : (graphOf G).Adj i v)
    (a b : J → Fin (n+1)) (ha : ∀ j, a j ∈ (neighbors G i).erase v)
    (hb : ∀ j, b j ∈ (neighbors G v).erase i)
    (cover : ∀ x ∈ (neighbors G i).erase v, ∃ j, a j = x)
    (q : Coordinates G i v) (c : Chart G i)
    (A : Basis J (FieldAt (n+1)) (Col (n+1))) (hA : ∀ j, A j = P (a j)) :
    StackData (Isolated.renameField v) A (fun j => P (b j)) (Pi.basisFun _ (Fin 3))
      (fun j => field q (a j)) (fun j => field q (b j)) := by
  constructor
  · intro j; rw [hA,fieldSelf]
  · intro j; exact fieldSelf q _
  · intro j e
    rw [hA] at e
    exact congrArg (field q) (pointInj e)
  · intro o j k; rw [hA,hA]; exact pairOld q o _ _ (firstOff ha j) (firstOff ha k)
  · intro o j k; rw [hA]; exact pairOld q o _ _ (firstOff ha j) (secondOff hb k)
  · intro k
    simp only [hA]
    exact noAnchorTriangle w li aType adj a ha cover q c k


section Compare
variable {K M Z : Type} [Field K] [AddCommGroup M] [AddCommGroup Z]
    [Module K M] [Module K Z]

/-- Pair rates on the four basis points determine the entire polarized
quadratic, independently of the choice of velocity representative. -/
theorem compareQ (A : Basis J K Z) (W : J → Z →ₗ[K] Rate K M)
    (m : M) (L : Z →ₗ[K] Rate K Z)
    (agree : ∀ i j, (W j (A i) + W i (A j)) m = evalPair L (A i) (A j)) :
    ∀ s t, polar (interpolate A W) s t m = evalPair L s t := by
  let B := polar (interpolate A W)
  have left (i : J) : (B (A i)).flip m = L.flip (A i) + L (A i) := by
    apply A.ext
    intro j
    change B (A i) (A j) m = _
    rw [show B = polar (interpolate A W) from rfl,polarApply,interpolate_apply,interpolate_apply]
    exact agree i j
  have right (t : Z) : (B.flip t).flip m = L t + L.flip t := by
    apply A.ext
    intro i
    exact DFunLike.congr_fun (left i) t
  exact fun s t => DFunLike.congr_fun (right t) s

theorem compareD (A : Basis J K Z) (W : J → Z →ₗ[K] Rate K M)
    (m : M) (L : Z →ₗ[K] Rate K Z) (C : Z)
    (V : Z →ₗ[K] Rate K M) (f : Rate K Z)
    (agree : ∀ i, (V (A i) + W i C) m = f (A i) + L (A i) C) (z : Z) :
    V z m + interpolate A W C z m = f z + L z C := by
  have eq : V.flip m + (interpolate A W C).flip m = f + L.flip C := by
    apply A.ext
    intro i
    change V (A i) m + interpolate A W C (A i) m = _
    rw [interpolate_apply]
    exact agree i
  exact DFunLike.congr_fun eq z

end Compare

attribute [local instance] Midpoint.charZero

def dualize (L : Col n →ₗ[FieldAt n] Generic.V n) :
    Col n →ₗ[FieldAt n] Rate (FieldAt n) (Col n) :=
  (Module.Dual.eval (FieldAt n) (Generic.V n)).comp L

set_option maxHeartbeats 650000 in
theorem chartPair (c : Chart G i) (p : Plane n)
    (L : Col n →ₗ[FieldAt n] Generic.V n)
    (rep : ∀ x : Label G i, L (P x.val) = c.rep x p) (x y : Label G i) :
    evalPair (dualize L) (P x.val) (P y.val) = c.R x y p := by
  change P x.val (L (P y.val)) + P y.val (L (P x.val)) = _
  rw [rep,rep,P_apply,P_apply,c.eval]
  exact mixed x.val y.val (c.motion p)

theorem secondBar (u : Velocity n) (hu : u ∈ velocities (without G i))
    (a : Fin n) (ha : a ∈ (neighbors G v).erase i) (iv : i ≠ v) :
    P v (augment a u) + P a (augment v u) = 0 := by
  rw [P_apply,P_apply]
  have h : pairRate v a u = 0 := by
    obtain ⟨ai,mem⟩ := mem_erase.mp ha
    obtain ⟨va,e,hg,ev,ea⟩ := (One.graph_adj G v a).mp mem
    have old : without G i e := by
      refine ⟨hg,?_⟩
      unfold touches at *
      omega
    have eq := (pair_value e u).trans (killEdge hu old)
    rcases ev with hx|hx <;> rcases ea with hy|hy
    · exact False.elim (va (hx.symm.trans hy))
    · rwa [hx,hy] at eq
    · rw [exchange]; rwa [hx,hy] at eq
    · exact False.elim (va (hx.symm.trans hy))
  exact (mixed _ _ _).trans (by rw [h,neg_zero])


set_option maxHeartbeats 1000000 in
theorem transferOne (q : Coordinates G i v) (c : Chart G i) (aff : Affine c)
    (adj : (graphOf G).Adj i v)
    (a b : J → Fin n) (ha : ∀ j, a j ∈ (neighbors G i).erase v)
    (hb : ∀ j, b j ∈ (neighbors G v).erase i)
    (A : Basis J (FieldAt n) (Col n)) (hA : ∀ j, A j = P (a j))
    (p : Plane n) :
    ∃ m : Triple n,
      interpolate A (fun j => field q (a j)) (P v) (P v) m = 0 ∧
      (∀ j, field q (b j) (P v) m +
        interpolate A (fun k => field q (a k)) (P (b j)) (P v) m = 0) ∧
      (∀ x y : Label G i, polar (interpolate A (fun j => field q (a j))) (P x.val) (P y.val) m =
        c.R x y p) := by
  obtain ⟨m,matchRates⟩ := pairRestrict q (c.motion p) (chartOld c p)
  obtain ⟨L,rep⟩ := aff p
  let W := fun j => field q (a j)
  let lab (j : J) : Label G i := ⟨a j,(mem_erase.mp (ha j)).2⟩
  let x : Label G i := ⟨v,by simpa [neighbors] using adj⟩
  have here : L (P v) = augment v (c.motion p) := rep x
  have old (j : J) : L (P (a j)) = augment (a j) (c.motion p) := rep (lab j)
  have agree (j k : J) : (W k (A j) + W j (A k)) m = evalPair (dualize L) (A j) (A k) := by
    rw [hA,hA,fieldRate,matchRates _ (firstOff ha j) _ (firstOff ha k)]
    exact ((chartPair c p L rep (lab j) (lab k)).trans (c.eval (lab j) (lab k) p)).symm
  have qeq := compareQ A W m (dualize L) agree
  refine ⟨m,?_,?_,?_⟩
  · have h := qeq (P v) (P v)
    rw [polarApply,LinearMap.add_apply] at h
    have zero : evalPair (dualize L) (P v) (P v) = 0 :=
      (chartPair c p L rep x x).trans (by rw [c.Rdiag,LinearMap.zero_apply])
    rw [zero] at h
    exact (add_self_eq_zero.mp h)
  · intro j
    let f := Module.Dual.eval (FieldAt n) (Aug n) (augment (b j) (c.motion p))
    have h (k : J) : (field q (b j) (A k) + W k (P (b j))) m =
        f (A k) + dualize L (A k) (P (b j)) := by
      rw [hA]
      change (field q (b j) (P (a k)) + field q (a k) (P (b j))) m =
        P (a k) (augment (b j) (c.motion p)) + P (b j) (L (P (a k)))
      rw [fieldRate,matchRates _ (firstOff ha k) _ (secondOff hb j),old,P_apply,P_apply]
      exact (mixed _ _ _).symm
    have h' := compareD A W m (dualize L) (P (b j)) (field q (b j)) f h (P v)
    apply h'.trans
    change P v (augment (b j) (c.motion p)) + P (b j) (L (P v)) = 0
    rw [here]
    exact secondBar _ (chartOld c p) (b j) (hb j) adj.ne
  · intro y z
    exact (qeq _ _).trans (chartPair c p L rep y z)


set_option maxHeartbeats 650000 in
theorem extensionData (q : Coordinates G i v) (c : Chart G i) (aff : Affine c)
    (adj : (graphOf G).Adj i v)
    (a b : J → Fin n) (ha : ∀ j, a j ∈ (neighbors G i).erase v)
    (hb : ∀ j, b j ∈ (neighbors G v).erase i)
    (A : Basis J (FieldAt n) (Col n)) (hA : ∀ j, A j = P (a j)) :
    ∃ m t : Triple n, Extensions A (fun j => P (b j))
      (fun j => field q (a j)) (fun j => field q (b j)) (P v) m t := by
  obtain ⟨m,qm,bm,hm⟩ := transferOne q c aff adj a b ha hb A hA (left n)
  obtain ⟨t,qt,bt,ht⟩ := transferOne q c aff adj a b ha hb A hA (right n)
  obtain ⟨x,y,u,w,ne⟩ := c.rank
  refine ⟨m,t,qm,qt,bm,bt,P x.val,P y.val,P u.val,P w.val,?_⟩
  rwa [hm,ht,ht,hm]

set_option maxHeartbeats 1200000 in
theorem noAdjacent {G : Family (Edge (n+1))} {i v : Fin (n+1)}
    (h : FirstFailure (n+1)) (w : Witness G)
    (li : valence G i = 5) (lv : valence G v = 5)
    (aType : ¬ HasPivot G i) (adj : (graphOf G).Adj i v) : False := by
  obtain ⟨a,b,lists,ha,hb,cover,_⟩ := twoLows i v li lv adj
  obtain ⟨A,hA⟩ := anchorBasis lists
  obtain ⟨q⟩ := makeThree subRest (threeGain h w li lv adj)
  obtain ⟨c,⟨_,aff⟩|⟨piv,_⟩⟩ := five_neighbor_classification h w li
  · have data := dataAt w li aType adj a b ha hb cover q c A hA
    obtain ⟨m,t,ext⟩ := extensionData q c aff adj a b ha hb A hA
    have dim : Module.finrank (FieldAt (n+1)) (Triple (n+1)) = 3 := by
      unfold Triple
      rw [Module.finrank_pi,Fintype.card_fin]
    exact impossible dim a b lists v (fun j => (mem_erase.mp (ha j)).1) A hA
      (Pi.basisFun (FieldAt (n+1)) (Fin 3)) _ _ data m t ext
  · exact aType piv

/-- All neighbors of a type A low have degree at least six. -/
theorem isolated (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (aType : ¬ HasPivot G i)
    (adj : (graphOf G).Adj i v) : 6 ≤ valence G v := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have min := w.minDegree v
    by_contra! lt
    exact noAdjacent h w li (by omega : valence G v = 5) aType adj








end Graver.Stack
