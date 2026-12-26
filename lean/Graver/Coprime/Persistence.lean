import Graver.Coprime.Projective
import Graver.Divisor.Generic

/-! # Persistence in the coprime branch

At the base configuration the four anchor velocities are rank-one
and lie in a common plane. These facts and the cross-ratio identity
can be continued by rational identities. No openness theorem for
coprimality of seven or more polynomials is needed. -/

noncomputable section
namespace Graver.Deletion.Coprime
open Cross Common Submodule Filter Graver.Divisor
open scoped Topology

namespace Persistence

variable {σ : Type*} {F : Motion → σ → ℝ} {x : Motion}

structure Generic (F : Motion → σ → ℝ) (x : Motion) : Prop where
  gen : AlgebraicIndependent ℚ (F x)
  smooth : ∀ i, DifferentiableAt ℝ (fun y => F y i) x

variable {a b p q v w : Motion → Vec}

theorem nz_near (H : Generic F x) {f : Motion → ℝ}
    (reg : Regular F x f) (ne : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
  (reg.differentiable H.smooth).continuousAt.eventually_ne ne

theorem regular_bracket (hp : RegularVec F x p) (hb : RegularVec F x b)
    (i j : Fin 4) : Regular F x (fun y => Cross.bracket i j (b y) (p y)) :=
  ((hp i).mul (hb j)).sub ((hp j).mul (hb i))

theorem line (H : Generic F x) (hw : RegularVec F x w) (hv : RegularVec F x v)
    (wn : w x ≠ 0) (h : v x ∈ span ℝ {w x}) :
    ∀ᶠ y in 𝓝 x, v y ∈ span ℝ {w y} := by
  obtain ⟨i,hi⟩ : ∃ i, w x i ≠ 0 := by
    by_contra! hz
    exact wn (funext hz)
  obtain ⟨t,ht⟩ := mem_span_singleton.mp h
  have eq : w x i • v x = v x i • w x := by
    rw [← ht,Pi.smul_apply,smul_eq_mul,smul_smul,mul_comm]
  have near := (RegularVec.smul (hw i) hv).propagate
    (RegularVec.smul (hv i) hw) H.gen eq
  filter_upwards [near,nz_near H (hw i) hi] with y hy ny
  apply ((span ℝ {w y}).smul_mem_iff ny).mp
  rw [show w y i • v y = v y i • w y from hy]
  exact smul_mem _ _ (subset_span (Set.mem_singleton _))

/-- Recover a pair of coordinates witnessing two independent vectors. -/
theorem minor_exists {u z : Vec} (ind : LinearIndependent ℝ ![u,z]) :
    ∃ i j, Cross.bracket i j z u ≠ 0 := by
  have ne : z ≠ 0 := (linearIndependent_fin2.mp ind).1
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  by_contra! h
  apply (linearIndependent_fin2.mp ind).2 (u i/z i)
  change (u i/z i) • z = u
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
  exact sub_eq_zero.mp (h i j)

theorem two_plane (H : Generic F x) (hp : RegularVec F x p) (hb : RegularVec F x b)
    (hv : RegularVec F x v) (ind : LinearIndependent ℝ ![p x,b x])
    (h : v x ∈ span ℝ {p x,b x}) :
    ∀ᶠ y in 𝓝 x, v y ∈ span ℝ {p y,b y} := by
  obtain ⟨i,j,hi⟩ := minor_exists ind
  let k := fun y => Cross.bracket i j (b y) (p y)
  let l := fun y => Cross.bracket i j (b y) (v y)
  let r := fun y => Cross.bracket i j (v y) (p y)
  have e : k x • v x = l x • p x + r x • b x := by
    obtain ⟨u,z,hz⟩ := mem_span_pair.mp h
    funext a
    simp only [k,l,r,bracket_apply,← hz,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have kr : Regular F x k := regular_bracket hp hb i j
  have lr : Regular F x l := regular_bracket hv hb i j
  have rr : Regular F x r := regular_bracket hp hv i j
  have near := (RegularVec.smul kr hv).propagate
    ((RegularVec.smul lr hp).add (RegularVec.smul rr hb)) H.gen e
  filter_upwards [near,nz_near H kr hi] with y hy ny
  apply ((span ℝ {p y,b y}).smul_mem_iff ny).mp
  exact mem_span_pair.mpr ⟨l y,r y,hy.symm⟩

theorem separated (H : Generic F x) (hp : RegularVec F x p)
    (hb : RegularVec F x b) (sep : Separated (p x) (b x)) :
    ∀ᶠ y in 𝓝 x, Separated (p y) (b y) := by
  unfold Separated
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => False.elim (h he)
  · exact (nz_near H (regular_bracket hp hb i j) (sep i j he)).mono
      (fun _ h _ => h)

/-- Cross-multiply before propagating. This needs rational coordinates
of the two columns and projected dual frame only. -/
theorem ratio_near (H : Generic F x)
    (ha : RegularVec F x a) (hb : RegularVec F x b)
    (hp : RegularVec F x p) (hq : RegularVec F x q)
    (ab : Separated (a x) (b x)) (pq : Separated (p x) (q x))
    (base : ratio (a x) (b x) = ratio (p x) (q x)) :
    ∀ᶠ y in 𝓝 x, ratio (a y) (b y) = ratio (p y) (q y) := by
  have den {u z : Vec} (s : Separated u z) :
      Cross.bracket 0 3 z u * Cross.bracket 1 2 z u ≠ 0 :=
    mul_ne_zero (s 0 3 (by decide)) (s 1 2 (by decide))
  have A := regular_bracket ha hb
  have B := regular_bracket hp hq
  have left := ((A 0 2).mul (A 1 3)).mul ((B 0 3).mul (B 1 2))
  have right := ((B 0 2).mul (B 1 3)).mul ((A 0 3).mul (A 1 2))
  have near := left.propagate right H.gen ((div_eq_div_iff (den ab) (den pq)).mp base)
  filter_upwards [near,separated H ha hb ab,separated H hp hq pq] with y he s t
  exact (div_eq_div_iff (den s) (den t)).mpr he

abbrev Field := Motion → Motion →ₗ[ℝ] Vec

theorem basis_to_all {R : Motion →ₗ[ℝ] Vec} {W : Submodule ℝ Vec}
    (h : ∀ j : Fin 3, R (Pi.single j 1) ∈ W) (s : Motion) : R s ∈ W := by
  have eq : ∑ j, s j • (Pi.single j (1 : ℝ) : Motion) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact W.smul_mem _ (h j)

theorem persist_rank_one (H : Generic F x) {U : Field} (reg : RegularMap F x U)
    (nonzero : ∃ s, U x s ≠ 0)
    (base : ∃ l : Vec, ∀ s, U x s ∈ span ℝ {l}) :
    ∃ j : Fin 3, ∀ᶠ y in 𝓝 x, U y (Pi.single j 1) ≠ 0 ∧
      ∀ s, U y s ∈ span ℝ {U y (Pi.single j 1)} := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, U x (Pi.single j 1) ≠ 0 := by
    by_contra! h
    obtain ⟨s,hs⟩ := nonzero
    exact hs (basis_to_all (R := U x) (W := ⊥) h s)
  let w := fun y => U y (Pi.single j 1)
  have same : ∀ s, U x s ∈ span ℝ {w x} := by
    obtain ⟨l,hl⟩ := base
    obtain ⟨t,ht⟩ := mem_span_singleton.mp (hl (Pi.single j 1))
    have ne : t ≠ 0 := by intro he; exact hj (by rw [← ht,he,zero_smul])
    have sub : span ℝ {l} ≤ span ℝ {w x} := by
      apply span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply ((span ℝ {w x}).smul_mem_iff ne).mp
      rw [ht]
      exact subset_span (Set.mem_singleton _)
    exact fun s => sub (hl s)
  have all : ∀ᶠ y in 𝓝 x, ∀ i : Fin 3,
      U y (Pi.single i 1) ∈ span ℝ {w y} :=
    eventually_all.mpr fun i => line H (reg j) (reg i) hj (same _)
  obtain ⟨i,hi⟩ : ∃ i, w x i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  refine ⟨j,?_⟩
  filter_upwards [all,nz_near H (reg j i) hi] with y hy ne
  exact ⟨fun h => ne (congrFun h i),basis_to_all hy⟩

theorem persist_plane (H : Generic F x) {U : Field} (reg : RegularMap F x U)
    (hp : RegularVec F x p) (hb : RegularVec F x b)
    (ind : LinearIndependent ℝ ![p x,b x]) (base : ∀ s, U x s ∈ span ℝ {p x,b x}) :
    ∀ᶠ y in 𝓝 x, ∀ s, U y s ∈ span ℝ {p y,b y} := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i : Fin 3, U y (Pi.single i 1) ∈ span ℝ {p y,b y} :=
    eventually_all.mpr fun i => two_plane H hp hb (reg i) ind (base _)
  exact all.mono fun _ h => basis_to_all h

/-- A pulled-back velocity chart may use an unrelated moving tangent
basis. Only equality of the image at the base point and image inclusion
nearby are needed. The coordinate transformation E carries regular
raw velocities into the lifted coordinates of the chosen anchor basis. -/
structure Chart {M : FieldMap} {A B : Coprime.Test} {c d : Vec} {P Q : Covector}
    (D : Coefficients M A B c d P Q) (σ : Type*) where
  F : Motion → σ → ℝ
  x : Motion
  generic : Generic F x
  U : Fin 4 → Field
  reg : ∀ i, RegularMap F x (U i)
  w : Motion → Vec
  b : Motion → Vec
  rw : RegularVec F x w
  rb : RegularVec F x b
  E : Motion → Vec ≃ₗ[ℝ] Vec
  dw : DifferentiableAt ℝ (fun y => E y (w y)) x
  db : DifferentiableAt ℝ (fun y => E y (b y)) x
  wp : E x (w x) = coordinates P
  bq : E x (b x) = coordinates Q
  curve : Fin 4 → Motion → Vec
  smooth : ∀ i, ContDiffAt ℝ 2 (curve i) x
  atPoint : ∀ i u, columnAt (curve i) u x =
    D.t i u • (D.h i • coordinates P + D.k i • coordinates Q)
  complete : ∀ i s, ∃ u, E x (U i x s) = columnAt (curve i) u x
  covers : ∀ i, ∀ᶠ y in 𝓝 x, ∀ u, ∃ s, E y (U i y s) = columnAt (curve i) u y

namespace Chart
variable {M : FieldMap} {A B : Coprime.Test} {c d : Vec} {P Q : Covector}
  {D : Coefficients M A B c d P Q} (C : Chart D σ)
include C

theorem independent : LinearIndependent ℝ ![C.w C.x,C.b C.x] := by
  have nz := (projection_consequences D.geo.sep D.projection).1 0 1 (by decide)
  rw [bracket_apply,← C.wp,← C.bq] at nz
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    change C.b C.x = 0 at h
    simp [h] at nz
  · intro a h
    change a • C.b C.x = C.w C.x at h
    apply nz
    rw [← h,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem anchor_ne (i : Fin 4) : ∃ u, C.U i C.x u ≠ 0 := by
  obtain ⟨t,ht⟩ : ∃ t, D.t i t ≠ 0 := by
    by_contra! h
    exact D.tn i (LinearMap.ext h)
  obtain ⟨u,hu⟩ := (C.covers i).self_of_nhds t
  refine ⟨u,fun hz => ?_⟩
  rw [hz,map_zero,C.atPoint] at hu
  have hh := (smul_eq_zero.mp hu.symm).resolve_left ht
  have eq : D.h i • C.w C.x + D.k i • C.b C.x = 0 := by
    apply (C.E C.x).injective
    rw [map_add,map_smul,map_smul,C.wp,C.bq,hh,map_zero]
  exact D.hn i ((Fintype.linearIndependent_iff.mp C.independent
    ![D.h i,D.k i] (by simpa [Fin.sum_univ_two] using eq)) 0)

theorem anchor_base (i : Fin 4) (s : Motion) : ∃ u : ℝ, C.U i C.x s =
    u • (D.h i • C.w C.x + D.k i • C.b C.x) := by
  obtain ⟨t,ht⟩ := C.complete i s
  refine ⟨D.t i t,?_⟩
  apply (C.E C.x).injective
  rw [ht,C.atPoint,map_smul,map_add,map_smul,map_smul,
    C.wp,C.bq]

theorem nearby (i : Fin 4) : ∀ᶠ y in 𝓝 C.x,
    ∃ l ∈ span ℝ {C.E y (C.w y),C.E y (C.b y)},
      ∀ t, ∃ a : ℝ, columnAt (C.curve i) t y = a • l := by
  have base (s : Motion) := C.anchor_base i s
  obtain ⟨j,one⟩ := persist_rank_one C.generic (C.reg i) (C.anchor_ne i)
    ⟨D.h i • C.w C.x + D.k i • C.b C.x,fun s => by obtain ⟨u,h⟩ := base s; exact mem_span_singleton.mpr ⟨u,h.symm⟩⟩
  have plane := persist_plane C.generic (C.reg i) C.rw C.rb C.independent (fun s => by
    obtain ⟨r,hr⟩ := base s
    rw [hr]
    exact smul_mem _ _ (mem_span_pair.mpr ⟨_,_,rfl⟩))
  filter_upwards [one,plane,C.covers i] with y pair mem cover
  let u : Motion := Pi.single j (1 : ℝ)
  refine ⟨C.E y (C.U i y u),?_,?_⟩
  · obtain ⟨a,d,e⟩ := mem_span_pair.mp (mem u)
    exact mem_span_pair.mpr ⟨a,d,by rw [← e,map_add,map_smul,map_smul]⟩
  · intro t
    obtain ⟨s,hs⟩ := cover t
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (pair.2 s)
    exact ⟨a,by rw [← hs,← ha,map_smul]⟩

def lifted : LiftedChart D where
  origin := C.x
  curve := C.curve
  smooth := C.smooth
  w := fun y => C.E y (C.w y)
  r := fun y => C.E y (C.b y)
  dw := C.dw
  dr := C.db
  wp := C.wp
  rb := C.bq
  atPoint := by simp only [C.wp,C.bq]; exact C.atPoint
  nearby := C.nearby

end Chart

/-- Rescaling by a common factor in each coordinate and an additional
nonzero factor in one vector preserves separation in both directions. -/
theorem projection_reverse {a b c d : Vec} (scale : Projection a b c d)
    (sep : Separated c d) : Separated a b := by
  obtain ⟨r,w,_,_,ec,ed⟩ := scale
  intro i j ij
  intro h
  apply sep i j ij
  rw [bracket_apply,ec,ec,ed,ed]
  rw [bracket_apply] at h
  linear_combination (r*w i*w j) * h

/-- A path may be given up to separate homogeneous rescalings of
its columns. A single chart captures both pairs of rational lists. -/
structure Along {σ : Type*} (F : Motion → σ → ℝ) (x : Motion)
    (X Y P Q : ℝ → Vec) where
  path : ℝ → Motion
  continuous : Tendsto path (𝓝 0) (𝓝 x)
  start : path 0 = x
  a : Motion → Vec
  b : Motion → Vec
  p : Motion → Vec
  q : Motion → Vec
  ha : RegularVec F x a
  hb : RegularVec F x b
  hp : RegularVec F x p
  hq : RegularVec F x q
  xy : ∀ᶠ t in 𝓝 0, Projection (a (path t)) (b (path t)) (X t) (Y t)
  pq : ∀ᶠ t in 𝓝 0, Projection (p (path t)) (q (path t)) (P t) (Q t)

theorem Along.ratio_near {X Y P Q : ℝ → Vec} (H : Generic F x)
    (C : Along F x X Y P Q)
    (xy : Separated (X 0) (Y 0)) (pq : Separated (P 0) (Q 0))
    (base : ratio (X 0) (Y 0) = ratio (P 0) (Q 0)) :
    ∀ᶠ t in 𝓝 0, ratio (X t) (Y t) = ratio (P t) (Q t) := by
  have e₁ := C.xy.self_of_nhds
  have e₂ := C.pq.self_of_nhds
  rw [C.start] at e₁ e₂
  have s₁ := projection_reverse e₁ xy
  have s₂ := projection_reverse e₂ pq
  have eq := (projection_consequences s₁ e₁).2.trans
    (base.trans (projection_consequences s₂ e₂).2.symm)
  have near := Persistence.ratio_near H C.ha C.hb C.hp C.hq s₁ s₂ eq
  filter_upwards [C.xy,C.pq,C.continuous.eventually near,
      C.continuous.eventually (separated H C.ha C.hb s₁),
      C.continuous.eventually (separated H C.hp C.hq s₂)] with t a b e sa sb
  exact (projection_consequences sa a).2.symm.trans
    (e.trans (projection_consequences sb b).2)

open Projective

variable {M : FieldMap} {A B : Coprime.Test} {c d : Vec} {P Q : Covector}
    {D : Coefficients M A B c d P Q}

/-- A path on the transformed fiber. Only first-order position data,
moving-frame derivatives and rational representatives of the lists are
required. No nearby algebraic classification is assumed. -/
def RationalPath (L : Change) (C : Chart D σ) (s : Motion) :=
  ∃ (X Y : ℝ → Vec) (Z : Fin 4 → ℝ → Vec)
      (x y w r : ℝ → Vec) (u v : Vec),
    let J := fun t i => pulled L (basisFrame i) (Z i) t
    Jet X (point L c) (spatialPart (velocity L c (A.flip s))) ∧
    Jet Y (point L d) (spatialPart (velocity L d (B.flip s))) ∧
    (∀ i, Jet (Z i) (point L (basisFrame i))
      (spatialPart (velocity L (basisFrame i) (M s (basisFrame i))))) ∧
    Jet x c u ∧ Jet y d v ∧ Jet w (coordinates P) (C.lifted.L s) ∧
    Jet r (coordinates Q) (C.lifted.N s) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), Cross.position (J t) (x t) = pulled L c X t) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), Cross.position (J t) (y t) = pulled L d Y t) ∧
    Nonempty (Along C.F C.x x y
      (fun t => project (J t) (w t)) (fun t => project (J t) (r t)))

theorem Chart.stationary (C : Chart D σ) (s : Motion) :
    C.lifted.L s ∈ span ℝ {coordinates P,coordinates Q} ∧
    C.lifted.N s ∈ span ℝ {coordinates P,coordinates Q} := by
  let W := span ℝ {coordinates P,coordinates Q}
  have zero (u : Vec) : W.mkQ u = 0 ↔ u ∈ W := Submodule.Quotient.mk_eq_zero W
  have diff := D.stationary_plane (W.mkQ.comp C.lifted.L) (W.mkQ.comp C.lifted.N) (by
    intro i u hu
    simpa only [LinearMap.comp_apply,map_add,map_smul] using
      (zero _).mpr (C.lifted.stationary_lines i u hu))
  exact ⟨(zero _).mp (LinearMap.congr_fun diff.1 s),
    (zero _).mp (LinearMap.congr_fun diff.2 s)⟩

theorem RationalPath.realized {L : Change} {C : Chart D σ} {s : Motion}
    (h : RationalPath L C s)
    (hc : scale L c ≠ 0) (hd : scale L d ≠ 0) (ha : ∀ i, scale L (basisFrame i) ≠ 0) :
    Realized c d (coordinates P) (coordinates Q)
      (metric (A.flip s) (B.flip s) (fun i => M s (basisFrame i))
        (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2))) := by
  obtain ⟨X,Y,Z,x,y,w,r,u,v,jX,jY,jZ,jx,jy,jw,jr,px,py,⟨lists⟩⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := pull_data L c d (A.flip s) (B.flip s)
    (fun i => M s (basisFrame i)) hc hd ha X Y Z jX jY jZ
  let J := fun t i => pulled L (basisFrame i) (Z i) t
  have hj : J 0 = basisFrame := funext fun i => (h₃ i).1
  have fixed (q : Vec) : project (J 0) q = q := by
    rw [hj]
    funext i
    simp [project,basisFrame]
  have p := projection_consequences D.geo.sep D.projection
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ratio (x t) (y t) =
      ratio (project (J t) (w t)) (project (J t) (r t)) := by
    apply Along.ratio_near C.generic lists
    · rw [jx.1,jy.1]; exact D.geo.sep
    · change Separated (project (J 0) (w 0)) (project (J 0) (r 0))
      rw [fixed,fixed,jw.1,jr.1]
      exact p.1
    · change ratio (x 0) (y 0) = ratio (project (J 0) (w 0)) (project (J 0) (r 0))
      rw [fixed,fixed,jx.1,jy.1,jw.1,jr.1]
      exact p.2
  obtain ⟨a,b,e₁⟩ := mem_span_pair.mp (C.stationary s).1
  obtain ⟨k,l,e₂⟩ := mem_span_pair.mp (C.stationary s).2
  refine ⟨J,x,y,corrected w r a b,corrected r w l k,u,v,
    h₃,jx,jy,corrected_jet jw jr a b e₁,
    corrected_jet jr jw l k ((add_comm _ _).trans e₂),
    jet_local h₁ px,jet_local h₂ py,?_⟩
  have cont : ContinuousAt
      (fun t : ℝ => (1-t*a)*(1-t*l) - (-(t*b))*(-(t*k))) 0 := by fun_prop
  filter_upwards [near,cont.eventually_ne (y := 0) (by simp)] with t ht determinant
  unfold corrected
  rw [add_comm ((1-t*l) • r t),ratio_change _ _ _ _ _ _ _ determinant]
  exact ht

/-- The charts may be drawn in any fixed inverse projective frame and
sufficiently small perturbations of its first column. -/
def Transport (σ : Type*) (D : Coefficients M A B c d P Q) :=
  ∃ L : Change, scale L c ≠ 0 ∧ scale L d ≠ 0 ∧ (∀ i, scale L (basisFrame i) ≠ 0) ∧
    ∀ q ∈ plane P Q, ∀ᶠ t : ℝ in 𝓝 0, ∀ ht,
      ∃ C : Chart D σ, ∀ s, RationalPath (shifted L q t ht) C s

theorem Transport.impossible (h : Transport σ D) : False := by
  obtain ⟨L,hc,hd,ha,near⟩ := h
  have sep := (projection_consequences D.geo.sep D.projection).1
  apply Cross.impossible_transport D.geo.sep sep (plane P Q) (plane_codim P Q)
    (mt (plane_membership P Q c).mp D.position)
    A B (fun i s => M s (basisFrame i)) _ D.pencil _
      (L (basisFrame 0)) (L (basisFrame 1)) (L (basisFrame 2))
  · intro q hq s
    have cont : ContinuousAt (fun t : ℝ => 1+t*(L.symm q) 0) 0 := by fun_prop
    have open₀ := cont.eventually_ne (y := 0) (by simp)
    have slot (p : Vec) (h : scale L p ≠ 0) :
        ∀ᶠ t : ℝ in 𝓝 0, ∀ ht, scale (shifted L q t ht) p ≠ 0 := by
      have ce : ContinuousAt (fun t : ℝ => scale L p -
          ((L.symm p) 0 / (1+t*(L.symm q) 0)) * (t * (L.symm q) 3)) 0 := by
        fun_prop (disch := simp)
      filter_upwards [ce.eventually_ne (y := 0) (by simpa using h)] with t hne
      exact fun _ => hne
    have good := Filter.eventually_all.mpr fun i => slot (basisFrame i) (ha i)
    filter_upwards [open₀,slot c hc,slot d hd,good,near q hq] with t ht pc pd pa ch
    obtain ⟨C,paths⟩ := ch ht
    have ready := (paths s).realized (pc ht) (pd ht) (fun i => pa i ht)
    simpa [shifted_apply,basisFrame] using ready
  · intro u hu he
    obtain ⟨up,uq⟩ := (plane_membership P Q u).mp hu
    exact D.injective u up uq he
  · intro q hq s i
    obtain ⟨hp,hb⟩ := (plane_membership P Q q).mp hq
    simp [D.fac s,hp,hb]

theorem common_divisor {G : Vec → Prop} {g : Vec → Motion}
    (R : Restored M A B G g) (H : FrameData M A B c d)
    (transport : ∀ P Q (D : Coefficients M A B c d P Q), Transport σ D) :
    ∃ p, ¬ IsUnit p ∧ ∀ i j, p ∣ Minors.minor (polynomials A) (polynomials B) i j := by
  apply Classical.byContradiction
  intro no
  have prim : Primitive A B := by
    intro p hp
    exact Classical.byContradiction fun hn => no ⟨p,hn,hp⟩
  obtain ⟨P,Q,f,ind,detect⟩ := R.factor prim
  obtain ⟨z,hz⟩ := R.ne
  have a : A ≠ 0 := fun eq => (R.nonzero z hz).1 (by rw [eq]; rfl)
  have b : B ≠ 0 := fun eq => (R.nonzero z hz).2 (by rw [eq]; rfl)
  obtain ⟨D⟩ := coefficients (H.geometry R f ind detect) f ind detect a b
  exact (transport P Q D).impossible

section Rates

variable {p₀ p₁ : Motion → Three} {U : Motion → Motion →ₗ[ℝ] Three}

/-- Continue zero of a one-sided velocity evaluation in a rational
motion frame. Only finitely many coefficient identities are propagated. -/
theorem evaluation_zero (H : Generic F x) (reg : RegularMap F x U)
    (hp : RegularVec F x p₀) (hq : RegularVec F x p₁)
    (base : ∀ s, (p₁ x - p₀ x) ⬝ᵥ U x s = 0) :
    ∀ᶠ y in 𝓝 x, ∀ s, (p₁ y - p₀ y) ⬝ᵥ U y s = 0 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j : Fin 3, (p₁ y - p₀ y) ⬝ᵥ U y (Pi.single j 1) = 0 :=
    eventually_all.mpr fun j => ((hq.sub hp).dot (reg j)).propagate
      Regular.zero H.gen (base _)
  filter_upwards [h] with y hy
  intro s
  have eq : ∑ j, s j • (Pi.single j (1 : ℝ) : Motion) = s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq,map_sum,Fin.sum_univ_three]
  simp [dotProduct_add,dotProduct_smul,hy]

/-- Charts for the nearby affine changes of metric. Tangent directions
are compared by a moving frame E which is only required to be onto
at the base point. The equality in rates compares physical coordinates
with the rational pullback. -/
structure RateChart (σ : Type*) (u v : Motion → Three) (d : Three) where
  F : Motion → σ → ℝ
  x : Motion
  generic : Generic F x
  p₀ : Motion → Three
  p₁ : Motion → Three
  U : Motion → Motion →ₗ[ℝ] Three
  hp₀ : RegularVec F x p₀
  hp₁ : RegularVec F x p₁
  reg : RegularMap F x U
  f : Motion → Three
  g : Motion → Three
  hf : ContDiffAt ℝ 2 f x
  hg : DifferentiableAt ℝ g x
  E : Motion → Motion → Motion
  onto : Function.Surjective (E x)
  rate : ∀ᶠ y in 𝓝 x, ∀ t, (g y - f y) ⬝ᵥ fderiv ℝ f y t =
    (p₁ y - p₀ y) ⬝ᵥ U y (E y t)
  base : ∀ t, (g x - f x) ⬝ᵥ fderiv ℝ f x t = 0
  df : ∀ t, fderiv ℝ f x t = moved d (u t)
  dg : ∀ t, fderiv ℝ g x t = moved d (v t)

theorem RateChart.equation {u v : Motion → Three} {d : Three}
    (C : RateChart σ u v d) :
    ∀ᶠ y in 𝓝 C.x, ∀ t, (C.g y - C.f y) ⬝ᵥ fderiv ℝ C.f y t = 0 := by
  have base (s : Motion) : (C.p₁ C.x - C.p₀ C.x) ⬝ᵥ C.U C.x s = 0 := by
    obtain ⟨t,rfl⟩ := C.onto s
    exact (C.rate.self_of_nhds t).symm.trans (C.base t)
  have near := evaluation_zero C.generic C.reg C.hp₀ C.hp₁ base
  filter_upwards [near,C.rate] with y hy rate
  exact fun t => (rate t).trans (hy (C.E y t))

def RationalVariation (σ : Type*) (a b : Motion → Covector) (p : Vec) :=
  (∀ s, a s p = 0) → ∃ u v : Motion → Three,
    (∀ s, u s = 0 ↔ a s = 0) ∧ (∀ s, v s = 0 ↔ b s = 0) ∧
    ∀ q : Three, ∀ᶠ r : ℝ in 𝓝 0, Nonempty (RateChart σ u v (![1,0,0]+r • q))

theorem RationalVariation.physical {a b : Motion → Covector} {p : Vec}
    (h : RationalVariation σ a b p) : PhysicalVariation a b p := by
  intro hz
  obtain ⟨u,v,hu,hv,hchart⟩ := h hz
  refine ⟨u,v,hu,hv,fun q => ?_⟩
  filter_upwards [hchart q] with r hr
  obtain ⟨C⟩ := hr
  exact ⟨C.f,C.g,C.x,C.hf,C.hg,C.equation,C.df,C.dg⟩

end Rates

end Persistence
end Graver.Deletion.Coprime

