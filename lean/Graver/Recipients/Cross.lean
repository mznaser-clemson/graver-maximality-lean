import Graver.Recipients.Loss
import Graver.Recipients.Activity
import Graver.Twin.Gain

/-! Closures obtained by restoring the cross edges between the two
neighbor lists. For the upper bounds one active label suffices. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {G F H : Family (Edge n)} {i a b v : Fin n} {A B : Finset (Fin n)}

def crosses (A B : Finset (Fin n)) (e : Edge n) :=
  ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ touches e a ∧ touches e b

theorem between (ne : a ≠ b) : ∃ e : Edge n, touches e a ∧ touches e b := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(a,b),h⟩,.inl rfl,.inr rfl⟩
  exact ⟨⟨(b,a),h⟩,.inr rfl,.inl rfl⟩

theorem off_cross (fa : i ∉ A) (fb : i ∉ B) {e : Edge n} (he : crosses A B e) :
    ¬ touches e i := by
  obtain ⟨a,ha,b,hb,ne,ta,tb⟩ := he
  have na : a ≠ i := fun eq => fa (eq ▸ ha)
  have nb : b ≠ i := fun eq => fb (eq ▸ hb)
  unfold touches at *
  omega

theorem cross_subset (sub : incl (crosses A B) H) (dis : Disjoint A B)
    (ha : a ∈ A) : B ⊆ neighbors H a := by
  intro b hb
  have ne : a ≠ b := fun eq => Finset.disjoint_left.mp dis (eq ▸ ha) hb
  obtain ⟨e,s,t⟩ := between ne
  exact (One.graph_adj _ _ _).mpr ⟨ne,e,sub e ⟨a,ha,b,hb,ne,s,t⟩,s,t⟩

theorem reverse_subset (sub : incl (crosses A B) H) (dis : Disjoint A B)
    (hb : b ∈ B) : A ⊆ neighbors H b := by
  refine cross_subset ?_ dis.symm hb
  rintro e ⟨y,hy,x,hx,ne,s,t⟩
  exact sub e ⟨x,hx,y,hy,ne.symm,t,s⟩

theorem compare_edge (h : FirstFailure n) (off : incl F (oldPairs i))
    {e : Edge n} (he : oldPairs i e) :
    (cofactor n).spans F e ↔ ∀ u ∈ velocities F, u (loadRow e) = 0 := by
  have iso (a) (m : F a) := away.mp (off a m)
  have add : ∀ a, Spokes.add F e a → ¬ touches a i := by
    rintro a (m|rfl)
    · exact iso a m
    exact away.mp he
  unfold Spokes.Rank.spans
  rw [← h.isolated _ i add,← h.isolated _ i iso]
  change (spatial n).spans F e ↔ _
  constructor
  · intro s u hu
    exact (mem_dualAnnihilator _).mp hu _ ((Isolated.spans_iff _ _ _).mp s)
  intro s
  by_contra bad
  obtain ⟨u,m,one⟩ := separate bad
  exact one_ne_zero (one.symm.trans (s u m))

/-- Rate information used below. The map Q consists of the symmetric
polarizations. On the kernel of all cross rates the two lists have
opposite polarizations. -/
structure CrossModel (F : Family (Edge n)) (A B : Finset (Fin n))
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    (Q : W →ₗ[FieldAt n] Form n) (c : B → FieldAt n)
    (d : W →ₗ[FieldAt n] DualCol n) : Prop where
  covers : ∀ u ∈ velocities F, ∃ w : W,
    ∀ a ∈ A, ∀ b : B, -pairRate a b.val u = c b * d w (P a)
  realizes : ∀ w : W, ∃ u ∈ velocities F,
    (∀ a ∈ A, ∀ b : B, -pairRate a b.val u = c b * d w (P a)) ∧
    (∀ a ∈ A, ∀ a' ∈ A, -pairRate a a' u = Q w (P a) (P a')) ∧
    (d w = 0 → ∀ b ∈ B, ∀ b' ∈ B, pairRate b b' u = Q w (P b) (P b'))

variable {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    {Q : W →ₗ[FieldAt n] Form n} {c : B → FieldAt n}
    {d : W →ₗ[FieldAt n] DualCol n}

/-- The active evaluation at an anchor is nonzero for some motion. -/
def Live (d : W →ₗ[FieldAt n] DualCol n) (a : Fin n) := ∃ w, d w (P a) ≠ 0
def expansion (F : Family (Edge n)) (A B : Finset (Fin n)) := cl (join F (crosses A B))

theorem enlarged (F : Family (Edge n)) (A B : Finset (Fin n)) :
    incl F (expansion F A B) := fun _ he => incl_cl _ _ (.inl he)

theorem added (F : Family (Edge n)) (A B : Finset (Fin n)) :
    incl (crosses A B) (expansion F A B) := fun _ he => incl_cl _ _ (.inr he)

def generator (F : Family (Edge n)) (A : Finset (Fin n))
    (d : W →ₗ[FieldAt n] DualCol n) (b : Fin n) :=
  join F (crosses (A.filter (Live d)) {b})

theorem generator_sub (hb : b ∈ B) :
    incl (generator F A d b) (expansion F A B) := by
  rintro e (m|⟨v,hv,t,ht,ne,s,u⟩)
  · exact enlarged _ _ _ _ m
  exact added _ _ _ _ ⟨v,(mem_filter.mp hv).1,t,mem_singleton.mp ht ▸ hb,ne,s,u⟩

theorem generator_off (off : incl F (oldPairs i)) (ia : i ∉ A) (ib : i ∉ B) (hb : b ∈ B) :
    incl (generator F A d b) (oldPairs i) := by
  rintro e (m|m)
  · exact off _ m
  apply away.mpr
  exact off_cross (fun h => ia (mem_filter.mp h).1)
    (fun h => ib ((mem_singleton.mp h).symm ▸ hb)) m

theorem generator_neighbors (ne : v ≠ b) :
    neighbors (generator F A d b) v ⊆ insert b (neighbors F v) := by
  intro u hu
  obtain ⟨vu,e,h,tv,tu⟩ := (One.graph_adj _ _ _).mp hu
  rcases h with m|⟨a,_,r,hr,ar,ta,tr⟩
  · exact mem_insert_of_mem ((One.graph_adj _ _ _).mpr ⟨vu,e,m,tv,tu⟩)
  rw [mem_singleton] at hr
  exact mem_insert.mpr (.inl (by unfold touches at *; omega))

theorem generator_unchanged (ne : v ≠ b) (out : v ∉ A ∨ ¬ Live d v) :
    neighbors (generator F A d b) v ⊆ neighbors F v := by
  intro u hu
  obtain ⟨vu,e,h,tv,tu⟩ := (One.graph_adj _ _ _).mp hu
  rcases h with m|⟨a,ha,r,hr,ar,ta,tr⟩
  · exact (One.graph_adj _ _ _).mpr ⟨vu,e,m,tv,tu⟩
  rw [mem_singleton] at hr
  have eq : a = v := by unfold touches at *; omega
  subst a
  exact (out.elim (fun h => h (mem_filter.mp ha).1) (fun h => h (mem_filter.mp ha).2)).elim

theorem generator_rank (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (dis : Disjoint A B)
    (model : CrossModel F A B Q c d) (hb : b ∈ active c) :
    cofactor n (expansion F A B) = cofactor n (generator F A d b) := by
  let D := generator F A d b
  let b' : B := ⟨b,active_sub c hb⟩
  have nz := (active_iff c b').mp hb
  have sub : incl D (expansion F A B) := generator_sub b'.property
  apply le_antisymm _ ((cofactor n).mono sub)
  rw [expansion,cl_eq]
  have inc : incl F D := fun _ m => .inl m
  have span : ∀ e, crosses A B e → (cofactor n).spans D e := by
    intro e he
    rw [compare_edge h (generator_off off ia ib b'.property) (away.mpr (off_cross ia ib he))]
    obtain ⟨a,ha,y,hy,ay,ta,ty⟩ := he
    intro u hu
    obtain ⟨w,hw⟩ := model.covers u (vel_anti inc hu)
    have zero : d w (P a) = 0 := by
      by_contra bad
      have ab : a ≠ b := fun eq => Finset.disjoint_left.mp dis (eq ▸ ha) (active_sub c hb)
      obtain ⟨z,s,t⟩ := between ab
      have zd : D z := .inr ⟨a,mem_filter.mpr ⟨ha,w,bad⟩,b,mem_singleton_self _,ab,s,t⟩
      have test := hw a ha b'
      change -pairRate a b u = c b' * d w (P a) at test
      rw [edge_rate ab s t,killEdge hu zd,neg_zero] at test
      exact mul_ne_zero nz bad test.symm
    have test : -pairRate a y u = _ := hw a ha ⟨y,hy⟩
    rw [edge_rate ay ta ty,zero,mul_zero] at test
    exact neg_eq_zero.mp test
  have eq := (cofactor n).join_spanned (A:=D) (B:=crosses A B)
    (listing n) (by simp [listing]) span
  exact ((cofactor n).mono (show incl (join F (crosses A B)) (join D (crosses A B))
    from fun _ m => m.imp (inc _) id)).trans eq.le

theorem other_active (two : 2 ≤ (active c).card) (b : Fin n) :
    ∃ y ∈ active c, b ≠ y := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  by_cases e : b = x
  · exact ⟨y,hy,e.symm ▸ ne⟩
  exact ⟨x,hx,e⟩

theorem on_body (law : FlatFormula n) (h : FirstFailure n) (off : incl F (oldPairs i))
    (ia : i ∉ A) (ib : i ∉ B) (dis : Disjoint A B)
    (model : CrossModel F A B Q c d) (two : 2 ≤ (active c).card)
    (ha : a ∈ A) (live : Live d a) (hb : b ∈ active c) :
    b ∈ shell (expansion F A B) a ∧ a ∈ shell (expansion F A B) b := by
  obtain ⟨y,hy,by'⟩ := other_active two b
  let H := expansion F A B
  let D := generator F A d y
  have sub : incl D H := generator_sub (active_sub c hy)
  have eq : cofactor n H = cofactor n D := generator_rank h off ia ib dis model hy
  have ab : a ≠ b := fun eq => Finset.disjoint_left.mp dis (eq ▸ ha) (active_sub c hb)
  have ay : a ≠ y := fun eq => Finset.disjoint_left.mp dis (eq ▸ ha) (active_sub c hy)
  obtain ⟨e,s,t⟩ := between ab
  have mem : H e := added _ _ _ _ ⟨a,ha,b,active_sub c hb,ab,s,t⟩
  have span : (cofactor n).spans D e := by
    apply le_antisymm _ ((cofactor n).self_le _ _)
    rw [← eq]
    apply (cofactor n).mono
    rintro _ (m|rfl)
    · exact sub _ m
    · exact mem
  have miss : ¬ D e := by
    rintro (m|⟨_,_,z,hz,_,_,tz⟩)
    · obtain ⟨w,nw⟩ := live
      obtain ⟨u,hu,q,_⟩ := model.realizes w
      let b' : B := ⟨b,active_sub c hb⟩
      have hh : -pairRate a b u = c b' * d w (P a) := q a ha b'
      rw [edge_rate ab s t,killEdge hu m,neg_zero] at hh
      exact mul_ne_zero ((active_iff c b').mp hb) nw hh.symm
    rw [mem_singleton] at hz
    unfold touches at *
    omega
  obtain ⟨U,hU,m⟩ := covered_of_spanned law (cl_closed _) sub span miss
  have au := inside m s
  have bu := inside m t
  exact ⟨Deletion.Cone.covered_iff.mpr ⟨U,mem_filter.mpr ⟨hU,au⟩,bu⟩,
    Deletion.Cone.covered_iff.mpr ⟨U,mem_filter.mpr ⟨hU,bu⟩,au⟩⟩

end Graver.Recipients
