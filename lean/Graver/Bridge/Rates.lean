import Graver.Bridge.Augment

/-! The chart gives a two-dimensional family of motions with the
required rate matrix and a nonzero extending parameter. -/
noncomputable section
namespace Graver.Bridge
open Spokes Complete Spatial
variable {n : ℕ} {B : Family (Edge n)} {v : Fin n}
abbrev Label (B : Family (Edge n)) (v : Fin n) := ↥(neighbors B v)

def left (n : ℕ) : Plane n := (1,0)
def right (n : ℕ) : Plane n := (0,1)
def Chart.motion (q : Chart B v) : Plane n →ₗ[FieldAt n] Velocity n where
  toFun m := m.1 • q.X + m.2 • q.Y
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' := by
    intro a x
    simp [smul_add,smul_smul]

def Chart.rep (q : Chart B v) (i : Label B v) : Plane n →ₗ[FieldAt n] Aug n :=
  (augment i.val).comp q.motion

def Chart.R (q : Chart B v) (i j : Label B v) : Rate (FieldAt n) (Plane n) :=
  (-pairRate i.val j.val q.X) • LinearMap.fst _ _ _ +
  (-pairRate i.val j.val q.Y) • LinearMap.snd _ _ _

theorem Chart.eval (q : Chart B v) (i j : Label B v) (m : Plane n) :
    q.R i j m = -pairRate i.val j.val (q.motion m) := by
  simp only [R,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.fst_apply,
    LinearMap.snd_apply,pairRate,component,motion,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,neg_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Chart.Rdiag (q : Chart B v) (i : Label B v) : q.R i i = 0 := by
  apply LinearMap.ext
  intro m
  rw [q.eval]
  simp [pairRate]

theorem Chart.edge_values (q : Chart B v) {e : Edge n} (h : onSet (neighbors B v) e) :
    let i : Label B v := ⟨e.val.1,h.1⟩
    let j : Label B v := ⟨e.val.2,h.2⟩
    q.R i j (left n) = -q.X (loadRow e) ∧ q.R i j (right n) = -q.Y (loadRow e) := by
  dsimp only
  simp [R,left,right,pair_value]

theorem Chart.rank (q : Chart B v) :
    ∃ i j k l, q.R i j (left n) * q.R k l (right n) ≠
      q.R i j (right n) * q.R k l (left n) := by
  refine ⟨⟨_,q.he.1⟩,⟨_,q.he.2⟩,⟨_,q.hf.1⟩,⟨_,q.hf.2⟩,?_⟩
  rw [(q.edge_values q.he).1,(q.edge_values q.he).2,
    (q.edge_values q.hf).1,(q.edge_values q.hf).2,q.xe,q.xf,q.ye,q.yf]
  simp

theorem Chart.noFour (q : Chart B v) (h : FirstFailure n) (w : Witness B)
    (low : valence B v = 5) : NoFour q.R := by
  intro k
  let T := (neighbors B v).erase k.val
  have card : T.card = 4 := by
    rw [Finset.card_erase_of_mem k.property,card_neighbors,low]
  have sub : T ⊆ neighbors B v := Finset.erase_subset _ _
  obtain ⟨e,he,miss⟩ := no_four h w sub card
  have hp : onSet (neighbors B v) e := ⟨sub he.1,sub he.2⟩
  refine ⟨⟨_,hp.1⟩,⟨_,hp.2⟩,fun eq => (Finset.mem_erase.mp he.1).1
    (congrArg Subtype.val eq),fun eq => (Finset.mem_erase.mp he.2).1
    (congrArg Subtype.val eq),?_⟩
  intro zero
  apply miss
  rw [q.spanned e (pair_old hp)]
  obtain ⟨a,b⟩ := q.edge_values hp
  rw [zero,LinearMap.zero_apply] at a b
  exact ⟨neg_eq_zero.mp a.symm,neg_eq_zero.mp b.symm⟩

theorem Chart.extension (q : Chart B v) (i : Label B v) :
    pairRate v i.val (q.motion (1,q.t)) = 0 := by
  obtain ⟨ne,e,he,hv,hi⟩ := (One.graph_adj _ _ _).mp i.property
  have val : q.motion (1,q.t) = q.X + q.t • q.Y := by simp [motion]
  have kill : (q.X + q.t • q.Y) (loadRow e) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp q.extendsBars _ (Submodule.subset_span ⟨e,he,rfl⟩)
  rw [val]
  rw [← pair_value] at kill
  rcases hv with a|a <;> rcases hi with b|b
  · exact (ne (a.symm.trans b)).elim
  · rwa [a,b] at kill
  · rw [exchange]; rwa [a,b] at kill
  · exact (ne (a.symm.trans b)).elim

end Graver.Bridge

