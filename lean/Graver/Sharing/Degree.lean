import Graver.Sharing.Flat
import Graver.Frame.Isolated

noncomputable section
namespace Graver.Sharing
open Spokes Complete Finset Module Stack Deletion
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {x c v : Fin n}

theorem independent (h : FirstFailure n) (w : Witness B) (vx : v ∈ neighbors B x) :
    spatial n (without B x) + 1 = spatial n (doubleDelete B x v) + valence B v := by
  have ne := ((One.graph_adj B x v).mp vx).1
  have xv : x ∈ neighbors B v := by
    simpa [neighbors] using ((SimpleGraph.mem_neighborFinset _ _ _).mp vx).symm
  have a : spatial n (without B x) = size (without B x) := by
    rw [h.isolated _ x (fun _ he => he.2),w.hereditary (fun _ he => he.1)]
  have b : spatial n (doubleDelete B x v) = size (doubleDelete B x v) := by
    rw [h.isolated _ v (fun _ he => he.2),w.hereditary (fun _ he => he.1.1)]
  have dec := partition (without B x) v
  have d : valence (without B x) v + 1 = valence B v := by
    rw [← card_neighbors,deleted_neighbors ne,card_erase_add_one xv,card_neighbors]
  rw [a,b,doubleDelete]
  omega

theorem outside (h : FirstFailure n) (w : Witness B) (low : valence B x = 5)
    (a : ¬ HasPivot B x) (other : valence B c = 5) : x ∉ neighbors B c := by
  intro mem
  have adj : (graphOf B).Adj x c := by
    have e : (graphOf B).Adj c x := by simpa [neighbors] using mem
    exact e.symm
  have := Stack.isolated h w low a adj
  omega

def loss (B : Family (Edge n)) (x c v : Fin n) :=
  spatial n (Hplus B x c v) - spatial n (doubleDelete B x v)

theorem gain_four (h : FirstFailure n) (w : Witness B)
    (other : valence B c = 5) (vc : v ∈ neighbors B c)
    (gain : spatial n (plus B x c) = spatial n (without B x) + 1) :
    spatial n (L B x c v) = spatial n (without B x) + 1 ∧ 1 ≤ loss B x c v := by
  have sub := erase_subset v (neighbors B c)
  obtain ⟨e,he,miss⟩ := no_four h w sub (by rw [card_erase_of_mem vc,card_neighbors,other])
  have no : ¬ (spatial n).spans B e :=
    fun ok => miss ((Bridge.retained_one w other (Bridge.pair_old
      ⟨sub he.1,sub he.2⟩)).mp ok)
  have miss' : ¬ (spatial n).spans (without B x) e :=
    fun hz => no ((spatial n).spans_mono (fun _ a => a.1) hz)
  have miss'' : ¬ (spatial n).spans (doubleDelete B x v) e :=
    fun hz => miss' ((spatial n).spans_mono (fun _ a => a.1) hz)
  have le := (spatial n).mono (show incl (add (without B x) e) (L B x c v)
    from by rintro f (hf|rfl); exact .inl hf; exact .inr he)
  have le' := (spatial n).mono (show incl (add (doubleDelete B x v) e) (Hplus B x c v)
    from by rintro f (hf|rfl); exact .inl hf; exact .inr he)
  have hi := (spatial n).mono (smaller (B:=B) (x:=x) (c:=c) (v:=v))
  have u := (spatial n).self_le (without B x) e
  have t := (spatial n).self_le (doubleDelete B x v) e
  unfold Spokes.Rank.spans at miss' miss''
  unfold loss
  omega

theorem loss_inequality (law : Cone.CofactorFlatLaw n)
    (h : FirstFailure n) (w : Witness B)
    (low : valence B x = 5) (a : ¬ HasPivot B x) (other : valence B c = 5)
    (vx : v ∈ neighbors B x) (vc : v ∈ neighbors B c)
    (gain : spatial n (plus B x c) = spatial n (without B x) + 1)
    (gain' : spatial n (L B x c v) = spatial n (without B x) + 1) :
    6 + loss B x c v ≤ valence B v ∧
    (2 ≤ loss B x c v → 8 ≤ valence B v ∧ (valence B v = 8 →
      loss B x c v = 2 ∧
      spatial n (without (close x (L B x c v)) v) = spatial n (Hplus B x c v) ∧
      spatial n (L B x c v) = spatial n (Hplus B x c v) + 6)) := by
  have out := outside h w low a other
  have sub : incl (L B x c v) (oldPairs x) := fun f hf => old out f (smaller _ hf)
  have high := deletion_on_flat law h w low a vx (loss_flat h w low other vc out gain gain')
  have dec : incl (Hplus B x c v) (without (close x (L B x c v)) v) := by
    rw [← delL]
    exact fun f g => ⟨sub_close sub f g.1,g.2⟩
  have plus : spatial n (doubleDelete B x v) ≤ spatial n (Hplus B x c v) :=
    (spatial n).mono (fun _ h => .inl h)
  let m : Shared.Mixed (valence B v) :=
    ⟨spatial n (doubleDelete B x v),spatial n (without B x),spatial n (L B x c v),
      spatial n (close x (L B x c v)),spatial n (Hplus B x c v),
      spatial n (without (close x (L B x c v)) v),loss B x c v,
      independent h w vx,gain',same sub,(spatial n).mono dec,(Nat.add_sub_of_le plus).symm,high⟩
  refine ⟨?_,Shared.mixed_degree m⟩
  change 6 + m.h ≤ _
  obtain ⟨s,t,u⟩ := Shared.mixed_loss m
  omega

end Graver.Sharing
