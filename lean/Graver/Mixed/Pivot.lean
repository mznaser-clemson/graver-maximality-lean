import Graver.Sharing.Two
import Graver.Distribution.Move

/-! # The two old rates at a mover in a pivot -/
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ}

theorem old_zero (v : Fin (n+1)) (S : Finset (Fin (n+1))) (card : S.card = 4)
    (off : v ∉ S) (y : Aug (n+1)) (kernel : P v y = 0)
    (old : ∀ i ∈ S, P i y ∈ Set.range (Isolated.renameField v)) :
    ∀ x : Col (n+1), x y = 0 := by
  obtain ⟨b,d,lists,hb,_⟩ := align S S card card
  obtain ⟨A,hA⟩ := anchorBasis lists
  let T := ((Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1))) y).smulRight y
  have val (x z : Col (n+1)) : evalPair (dualize T) x z = z y * x y + x y * z y := by
    change x (z y • y) + z (x y • y) = _
    simp
  have prev (i j : J) : evalPair (dualize T) (P (b i)) (P (b j)) ∈
      Set.range (Isolated.renameField v) := by
    obtain ⟨a,ha⟩ := old _ (hb i)
    obtain ⟨c,hc⟩ := old _ (hb j)
    exact ⟨c*a + a*c,by rw [map_add,map_mul,map_mul,ha,hc,val]⟩
  have zero : evalPair (dualize T) (P v) (P v) = 0 := by simp [val,kernel]
  intro x
  have h := quadratic v b (fun i e => off (e ▸ hb i)) A hA T prev zero x x
  rw [val,← two_mul,mul_eq_zero] at h
  exact (mul_self_eq_zero.mp (h.resolve_left two_ne_zero))

variable {B : Family (Graver.Edge n)} {c v x : Fin n}

theorem chart_value (q : Chart B c) (u : Velocity n) (hu : u ∈ velocities B)
    (i j : Label B c) :
    q.R i j (u (loadRow q.e),u (loadRow q.f)) = -pairRate i.val j.val u := by
  have rest : u ∈ velocities (without B c) :=
    Submodule.dualAnnihilator_anti (rows_mono _ (show incl (without B c) B from fun _ g => g.1)) hu
  have hz := zero_pairs _ (q.residual u rest) i j
  rw [q.eval]
  apply congrArg Neg.neg
  symm
  apply sub_eq_zero.mp
  rw [pairRate,pairRate,← Finset.sum_sub_distrib]
  unfold pairRate at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro a _
  simp only [component,LinearMap.sub_apply]
  ring



theorem span_four {K : Type} [AddCommGroup K] [Module (FieldAt n) K]
    (S : Finset (Fin n)) (card : S.card = 4)
    (f g : Col n →ₗ[FieldAt n] K)
    (h : ∀ i ∈ S, f (P i) = g (P i)) : f = g := by
  obtain ⟨A,ha⟩ := Generic.fourBasis (J:=↥S) (by simpa using card)
    (fun i => i.val) Subtype.val_injective
  exact A.ext fun i => by rw [ha]; exact h _ i.property

theorem center_zero {q : Chart B c} {k l : Label B c}
    (p : Frame (Label B c) (FieldAt n) (Aug n))
    (hp : ∀ i, p.P i = P i.val) (ne : k ≠ l)
    (r : Label B c → Plane n →ₗ[FieldAt n] Aug n)
    (rep : p.Represents q.R r) (pin : Spatial.Frame.Pinned r k l)
    (u : Velocity n) (hu : u ∈ velocities B) (a : Label B c) :
    P c (r a (u (loadRow q.e),u (loadRow q.f))) = 0 := by
  let m := (u (loadRow q.e),u (loadRow q.f))
  let d (i : Label B c) := r i m - augment i.val u
  have skew (i j) : p.P i (d j) = -p.P j (d i) := by
    have h := rep i j m
    rw [hp,hp,P_apply,P_apply,chart_value q u hu] at h
    simp only [d,map_sub,hp,P_apply]
    have t := mixed i.val j.val u
    unfold evaluate at t
    linear_combination -t - h
  obtain ⟨z,hz,eq⟩ := global_shift p hp d skew
  have keep : z + u ∈ velocities B := Submodule.add_mem _ (Submodule.dualAnnihilator_anti
    (rows_mono _ (show incl B (allEdges (Edge n)) from fun _ _ => trivial)) hz) hu
  have bars (i : Label B c) :
      P c (r i m) + P i.val (augment c (z + u)) = 0 := by
    obtain ⟨dif,e,he,hc,hi⟩ := (One.graph_adj _ _ _).mp i.property
    have kill : (z + u) (loadRow e) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp keep _ (Submodule.subset_span ⟨e,he,rfl⟩)
    rw [← pair_value] at kill
    have aug : augment i.val (z+u) = r i m := by rw [map_add,eq]; exact sub_add_cancel _ _
    rw [← aug,P_apply,P_apply]
    refine (mixed _ _ _).trans (neg_eq_zero.mpr ?_)
    rcases hc with b|b <;> rcases hi with t|t
    · exact (dif (b.symm.trans t)).elim
    · rwa [b,t] at kill
    · rw [exchange]; rwa [b,t] at kill
    · exact (dif (b.symm.trans t)).elim
  let S := insert c (((neighbors B c).erase k.val).erase l.val)
  have card : S.card = 4 := by
    have sz : (neighbors B c).card = 5 := by simpa [Label] using p.size
    have off : c ∉ ((neighbors B c).erase k.val).erase l.val :=
      fun h => off_neighbors (mem_erase.mp (mem_erase.mp h).2).2
    unfold S
    rw [card_insert_of_not_mem off,
      card_erase_of_mem (mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),l.property⟩),
      card_erase_of_mem k.property,sz]
  let f := Module.Dual.eval (FieldAt n) (Generic.V n) (augment c (z+u))
  have zero : f = 0 := by
    apply span_four S card
    intro i hi
    change P i (augment c (z+u)) = 0
    rcases mem_insert.mp hi with rfl|e
    · rw [P_apply]; exact diagonal _ _
    obtain ⟨il,ik,h⟩ := (show i ≠ l.val ∧ i ≠ k.val ∧ i ∈ neighbors B c from
      ⟨(mem_erase.mp e).1,mem_erase.mp (mem_erase.mp e).2⟩)
    let b : Label B c := ⟨i,h⟩
    have t := bars b
    rw [pin b (fun eq => ik (congrArg Subtype.val eq)) (fun eq => il (congrArg Subtype.val eq)),
      map_zero,zero_add] at t
    exact t
  have za : P a.val (augment c (z+u)) = 0 := LinearMap.congr_fun zero (P a.val)
  simpa only [za,add_zero] using bars a

/-- On the four labels left after deleting a mover, all the rates
are evaluations of the other mover's augmented velocity against
the stationary anchors. The covector also kills the deleted label. -/
theorem pivot_rates {q : Chart B c} {k l : Label B c} (d : PivotData q k l)
    (mv : v = k.val ∨ v = l.val) (u : Velocity n) (hu : u ∈ velocities B) :
    ∃ (w : Fin n) (y : Aug n), w ∈ (neighbors B c).erase v ∧
      P v y = 0 ∧ P w y = 0 ∧ P c y = 0 ∧
      (∀ i ∈ (neighbors B c).erase v, P i y = -pairRate i w u) ∧
      (∀ i ∈ (neighbors B c).erase v, ∀ j ∈ (neighbors B c).erase v,
        (∀ z : Col n, z y = 0) → pairRate i j u = 0) := by
  obtain ⟨p,hp,⟨⟨ne,_⟩,σ,_,scope⟩,⟨r,rep,pin⟩,_⟩ := d
  let m := (u (loadRow q.e),u (loadRow q.f))
  obtain ⟨eq,hk,hl⟩ := ((scope r rep pin).1 _ _).mp ⟨m,rfl,rfl⟩
  rw [hp] at hk hl
  have val (i j : Label B c) :
      -pairRate i.val j.val u = P i.val (r j m) + P j.val (r i m) := by
    rw [← chart_value q u hu,rep i j m,hp,hp]
  have nkl : k.val ≠ l.val := fun h => ne (Subtype.ext h)
  obtain ⟨a,ha,ann,sc⟩ : ∃ a : Label B c, a.val ≠ v ∧
      (P v (r a m) = 0 ∧ P a.val (r a m) = 0) ∧
      ∀ i : Label B c, i.val ≠ v → i ≠ a → r i m = 0 := by
    rcases mv with rfl|rfl
    · exact ⟨l,nkl.symm,⟨hk,hl⟩,fun i hi il => pin i (fun h => hi (congrArg Subtype.val h)) il m⟩
    · refine ⟨k,nkl,?_,fun i hi ik => pin i ik (fun h => hi (congrArg Subtype.val h)) m⟩
      simp [eq,hk,hl]
  refine ⟨a.val,r a m,mem_erase.mpr ⟨ha,a.property⟩,ann.1,ann.2,center_zero (q:=q) p hp ne r rep pin u hu a,?_,?_⟩
  · intro i hi
    obtain ⟨io,im⟩ := mem_erase.mp hi
    let j : Label B c := ⟨i,im⟩
    change P j.val _ = -pairRate j.val a.val u
    rw [val]
    by_cases e : j = a
    · rw [e,ann.2,add_zero]
    rw [sc j io e,map_zero,add_zero]
  · intro i hi j hj zero
    have eval (s : Label B c) (hs : s.val ≠ v) (t : Fin n) : P t (r s m) = 0 := by
      by_cases e : s = a
      · rw [e]; exact zero _
      rw [sc s hs e,map_zero]
    obtain ⟨io,im⟩ := mem_erase.mp hi
    obtain ⟨jo,jm⟩ := mem_erase.mp hj
    have h := val ⟨i,im⟩ ⟨j,jm⟩
    rw [eval _ jo,eval _ io,zero_add] at h
    exact neg_eq_zero.mp h

theorem pivot_loss {R : Finset (Fin n)} (h : FirstFailure n) (w : Witness B)
    (selected : Selected B c R) (mv : v ∈ R) : 2 ≤ loss B x c v := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    by_contra! small
    have pivot := pivot_at selected mv
    have vc := (pair_info w selected pivot).2.1 mv
    rw [Selected,if_pos pivot] at selected
    obtain ⟨q,k,l,d,_,rfl⟩ := selected
    obtain ⟨u,hu,⟨e,he,one⟩,old⟩ := old_rates pivot.1 vc h w (show loss B x c v ≤ 1 by omega)
    obtain ⟨t,y,ht,hv,_,_,hy,van⟩ := pivot_rates d (v:=v) (by simpa using mv) u hu
    have card : ((neighbors B c).erase v).card = 4 := by
      rw [card_erase_of_mem vc,card_neighbors,pivot.1]
    have zero := old_zero v _ card (by simp) y hv
      (fun i hi => by rw [hy i hi];exact old i hi t ht)
    have bad := van _ he.1 _ he.2 zero
    rw [pair_value,one] at bad
    exact one_ne_zero bad

theorem lower {R : Finset (Fin n)} (law : Deletion.Cone.CofactorFlatLaw n)
    (h : FirstFailure n) (w : Witness B) (selected : Selected B c R) (mv : v ∈ R)
    (low : valence B x = 5) (a : ¬ HasPivot B x) (vx : v ∈ neighbors B x)
    (gain : spatial n (plus B x c) = spatial n (without B x) + 1) :
    8 ≤ valence B v ∧ (valence B v = 8 →
      loss B x c v = 2 ∧
      spatial n (without (Sharing.close x (L B x c v)) v) = spatial n (Hplus B x c v) ∧
      spatial n (L B x c v) = spatial n (Hplus B x c v) + 6) := by
  have pivot := pivot_at selected mv
  have vc := (pair_info w selected pivot).2.1 mv
  exact (loss_inequality law h w low a pivot.1 vx vc gain
    (gain_four h w pivot.1 vc gain).1).2 (pivot_loss h w selected mv)

end Graver.Mixed
