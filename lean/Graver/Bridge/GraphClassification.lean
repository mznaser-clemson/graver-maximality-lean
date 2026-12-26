import Graver.Bridge.Pinned

noncomputable section
namespace Graver.Bridge
open Spokes Spatial Spatial.Frame Generic
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}

def liftAt (a : Fin n) (x : Fin 3 → FieldAt n) : Aug n
  | none => -∑ j, pos a j * x j
  | some j => x j

theorem liftAt_eval (a b : Fin n) (x : Fin 3 → FieldAt n) :
    P a (liftAt b x) = ∑ i, (pos a i - pos b i) * x i := by
  rw [P_apply]
  simp only [evaluate,liftAt,sub_mul,Finset.sum_sub_distrib]
  abel

theorem pivot_components {q : Chart B v} {k l : Label B v} (h : PivotData q k l) :
    ∃ σ : FieldAt n, σ ≠ 0 ∧ ∀ x y : Fin 3 → FieldAt n,
      (∃ u ∈ velocities (without B v), pinnedAt u k l ∧
        component u k.val = x ∧ component u l.val = y) ↔
      x = σ • y ∧ ∑ i, (pos k.val i - pos l.val i) * y i = 0 := by
  obtain ⟨σ,nz,eq⟩ := pivot_plane h
  refine ⟨σ,nz,fun x y => ?_⟩
  constructor
  · rintro ⟨u,hu,ph,rfl,rfl⟩
    obtain ⟨e,hk,_⟩ := (eq _ _).mp ⟨u,hu,ph,rfl,rfl⟩
    exact ⟨funext fun i => congrFun e (some i),by rw [← liftAt_eval]; exact hk⟩
  · rintro ⟨rfl,perp⟩
    obtain ⟨u,hu,ph,hk,hl⟩ := (eq (σ • liftAt l.val y) (liftAt l.val y)).mpr
      ⟨rfl,by rw [liftAt_eval,perp],by simp [liftAt_eval]⟩
    exact ⟨u,hu,ph,funext fun i => congrFun hk (some i),funext fun i => congrFun hl (some i)⟩

theorem Chart.cross_rate (q : Chart B v) (h : FirstFailure n) (w : Witness B)
    (low : valence B v = 5) (u : Velocity n) (hu : u ∈ velocities B)
    (nu : u ∉ velocities (allEdges (Edge n))) (i j : Label B v)
    (nz : q.R i j (1,q.t) ≠ 0) : pairRate i.val j.val u ≠ 0 := by
  have aux (a b : Label B v) (lt : a.val < b.val)
      (ne : q.R a b (1,q.t) ≠ 0) : pairRate a.val b.val u ≠ 0 := by
    let e : Edge n := ⟨(a.val,b.val),lt⟩
    change pairRate e.val.1 e.val.2 u ≠ 0
    rw [pair_value]
    apply detects_flex h w low u hu nu
    intro eq
    have z : q.R a b = 0 := (q.closed w low (e:=e) ⟨a.property,b.property⟩).mp eq
    exact ne (by rw [z,LinearMap.zero_apply])
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact aux i j lt nz
  · have ij := Subtype.ext eq
    subst j
    simp [q.Rdiag] at nz
  · rw [exchange]
    apply aux j i gt
    rwa [q.eval,exchange,← q.eval]

theorem pivot_full (h : FirstFailure n) (w : Witness B) (low : valence B v = 5)
    (pv : HasPivot B v) :
    ∃ (q : Chart B v) (k l : Label B v), PivotData q k l ∧ q.R k l = 0 ∧
      (∀ u ∈ velocities B, u ∉ velocities (allEdges (Edge n)) →
        ∀ i : Label B v, i ≠ k → i ≠ l →
          pairRate k.val i.val u ≠ 0 ∧ pairRate l.val i.val u ≠ 0) ∧
      ∃ σ : FieldAt n, σ ≠ 0 ∧ ∀ x y : Fin 3 → FieldAt n,
      (∃ u ∈ velocities (without B v), pinnedAt u k l ∧
        component u k.val = x ∧ component u l.val = y) ↔
      x = σ • y ∧ ∑ i, (pos k.val i - pos l.val i) * y i = 0 := by
  obtain ⟨q,s⟩ := five_neighbor_classification h w low
  obtain ⟨k,l,d⟩ := (s.resolve_left (fun e => e.1 pv)).2
  refine ⟨q,k,l,d,?_,?_,pivot_components d⟩
  · obtain ⟨p,_,⟨_,σ,_,scope⟩,⟨r,rep,pin⟩,_⟩ := d
    apply LinearMap.ext
    intro m
    obtain ⟨eq,hk,hl⟩ := ((scope r rep pin).1 _ _).mp ⟨m,rfl,rfl⟩
    rw [rep k l m,eq,hk,map_smul,hl,smul_zero,zero_add,LinearMap.zero_apply]
  · obtain ⟨_,_,_,_,_,cross⟩ := d
    intro u hu nu i ik il
    exact ⟨q.cross_rate h w low u hu nu k i (cross i ik il).1,
      q.cross_rate h w low u hu nu l i (cross i ik il).2⟩
end Graver.Bridge
