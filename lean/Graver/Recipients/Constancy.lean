import Graver.Recipients.Selection

/-! A rational function field argument for constancy of the projective
multiplier list. A moving ratio gives six independent bars over F-a.
Restoring any three bars at a leaves no room for a fourth rank step. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {F G H : Family (Edge n)} {a i v : Fin n} {A B : Finset (Fin n)}

theorem restore_three (deg : 3 ≤ valence H a) :
    spatial n (without H a) + 3 ≤ spatial n H := by
  rw [← card_neighbors] at deg
  obtain ⟨T,sub,cnt⟩ := exists_subset_card_eq deg
  let D : Family (Edge n) := fun e => H e ∧ (touches e a → ∃ y ∈ T, touches e y)
  have inc : incl D H := fun _ h => h.1
  have near : neighbors D a = T := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ne,e,h,ta,ty⟩ := (One.graph_adj _ _ _).mp hy
      obtain ⟨z,hz,tz⟩ := h.2 ta
      have az := ((One.graph_adj _ _ _).mp (sub hz)).1
      rwa [show y = z by unfold touches at *; omega]
    intro y hy
    obtain ⟨ne,e,h,ta,ty⟩ := (One.graph_adj _ _ _).mp (sub hy)
    exact (One.graph_adj _ _ _).mpr ⟨ne,e,⟨h,fun _ => ⟨y,hy,ty⟩⟩,ta,ty⟩
  have eq : without D a = without H a := by
    funext e
    apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun t => (h.2 t).elim⟩,h.2⟩⟩
  have low : valence D a = 3 := by rw [← card_neighbors,near,cnt]
  have rule : spatial n D = spatial n (without D a) + valence D a :=
    (spatial_rules n).zeroExtension D a low.le
  rw [eq,low] at rule
  exact rule.symm.le.trans ((spatial n).mono inc)

theorem independent_cost {I : Type} [Fintype I] (r : Spokes.Rank (Edge n))
    (f : I → Edge n) (sub : incl F H) (inside : ∀ i, H (f i))
    (each : ∀ i, ¬ r.spans (liftEdges F f (fun j => j ≠ i)) (f i)) :
    r F + Fintype.card I ≤ r H := by
  let U (s : Finset I) := liftEdges F f (fun j => j ∈ s)
  suffices step : ∀ s : Finset I, r F + s.card ≤ r (U s) by
    apply (step univ).trans
    apply r.mono
    rintro _ (h|⟨i,_,rfl⟩)
    · exact sub _ h
    exact inside i
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.add_zero]
    exact r.mono (fun _ h => .inl h)
  | @insert i s hi ih =>
    have fail : ¬ r.spans (U s) (f i) := by
      intro hs
      refine each i (r.spans_mono ?_ hs)
      rintro _ (h|⟨j,hj,rfl⟩)
      · exact .inl h
      exact .inr ⟨j,fun eq => hi (eq ▸ hj),rfl⟩
    have inc : incl (add (U s) (f i)) (U (insert i s)) := by
      rintro _ ((h|⟨j,hj,rfl⟩)|rfl)
      · exact .inl h
      · exact .inr ⟨j,mem_insert_of_mem hj,rfl⟩
      exact .inr ⟨i,mem_insert_self _ _,rfl⟩
    rw [card_insert_of_not_mem hi]
    have := r.self_le (U s) (f i)
    have := r.mono inc
    unfold Spokes.Rank.spans at fail
    omega

theorem double_rank (h : FirstFailure n) (w : Witness G)
    (low : valence G i = 5) (six : valence G v = 6) (vi : v ∈ neighbors G i) :
    spatial n (completeRest i v) = spatial n (doubleDelete G i v) + 4 ∧
    ∀ a, spatial n (doubleDelete G i v) =
        spatial n (without (doubleDelete G i v) a) + valence (doubleDelete G i v) a := by
  have iv := ((One.graph_adj _ _ _).mp vi).1
  have deg : valence (without G i) v = 5 := by
    rw [← card_neighbors,deleted_neighbors iv,card_erase_of_mem (reverse_neighbor vi),
      card_neighbors,six]
  have old (D : Family (Edge n)) (sub : incl D (doubleDelete G i v)) : spatial n D = size D := by
    rw [h.isolated _ v (fun e he => (sub e he).2),w.hereditary (fun e he => (sub e he).1.1)]
  constructor
  · have size1 := partition G i
    have size2 := partition (without G i) v
    have total := cofactor_full (n:=n) (by have := first_large h; omega)
    have eq := w.full
    have free := w.free
    have big := first_large h
    have card : (remain i v).card = n - 2 := by
      rw [remain,card_erase_of_mem (by simp [Ne.symm iv] : v ∈ univ.erase i),
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    rw [completeRest,Complete.formula (spatial_rules n),card,if_neg (by omega),
      old _ (fun _ m => m),doubleDelete]
    omega
  intro a
  rw [old _ (fun _ m => m),old _ (fun _ m => m.1)]
  have := partition (doubleDelete G i v) a
  omega

theorem cross_on {U : Finset (Fin n)} (s : A ⊆ U) (t : B ⊆ U) :
    incl (crosses A B) (onSet U) := by
  rintro e ⟨a,ha,b,hb,ne,ta,tb⟩
  have pick (x) (h : touches e x) : x ∈ U := by
    rcases (show x = a ∨ x = b by unfold touches at *; omega) with rfl|rfl
    · exact s ha
    exact t hb
  exact ⟨pick _ (.inl rfl),pick _ (.inr rfl)⟩

theorem first_sub (G : Family (Edge n)) (i v : Fin n) :
    first G i v ⊆ remain i v := by
  intro t ht
  obtain ⟨ne,m⟩ := mem_erase.mp ht
  exact (rest_iff _).mpr ⟨((One.graph_adj _ _ _).mp m).1.symm,ne⟩

theorem second_sub (G : Family (Edge n)) (i v : Fin n) :
    second G i v ⊆ remain i v := by
  intro t ht
  obtain ⟨ne,m⟩ := mem_erase.mp ht
  exact (rest_iff _).mpr ⟨ne,((One.graph_adj _ _ _).mp m).1.symm⟩

variable {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    {Q : W →ₗ[FieldAt n] Form n} {c : B → FieldAt n} {d : W →ₗ[FieldAt n] DualCol n}

theorem prescribe (four : A.card = 4)
    (model : CrossModel F A B Q c d) (onto : Function.Surjective d)
    (r : Fin n) (b : B) :
    ∃ u ∈ velocities F, ∀ y ∈ A, ∀ z : B, pairRate y z.val u =
      if y = r then c z / c b else 0 := by
  obtain ⟨D,hD⟩ := four_eval four A four.le (fun y => if y.val = r then -(c b)⁻¹ else 0)
  obtain ⟨w,rfl⟩ := onto D
  obtain ⟨u,m,rate,_⟩ := model.realizes w
  refine ⟨u,m,fun y hy z => ?_⟩
  have eq : d w (P y) = _ := hD ⟨y,hy⟩
  have test := rate y hy z
  rw [eq] at test
  dsimp only at test
  apply neg_injective
  rw [test]
  split <;> simp [div_eq_mul_inv]

section Varying

variable {a : Fin (n+1)} {A B : Finset (Fin (n+1))} {F : Family (Edge (n+1))}
    {W : Type} [AddCommGroup W] [Module (FieldAt (n+1)) W]
    {Q : W →ₗ[FieldAt (n+1)] Form (n+1)} {c : B → FieldAt (n+1)}
    {d : W →ₗ[FieldAt (n+1)] DualCol (n+1)}

/-- A two-column nonconstant ratio would give two independent columns on
each of the other three anchor rows after deleting the moving anchor. -/
theorem six_independent (four : A.card = 4) (ha : a ∈ A) (dis : Disjoint A B)
    (model : CrossModel F A B Q c d) (onto : Function.Surjective d)
    (b j : B) (live : c b ≠ 0)
    (moves : c j / c b ∉ Set.range (Isolated.renameField a)) :
    spatial (n+1) (without F a) + 6 ≤
      spatial (n+1) (without (join F (crosses (A.erase a) B)) a) := by
  let φ := Isolated.renameField a
  have lj : c j ≠ 0 := fun h => moves ⟨0,by rw [h,zero_div,map_zero]⟩
  have bj : b ≠ j := fun eq => moves ⟨1,by rw [← eq,div_self live,map_one]⟩
  let C : Finset B := {b,j}
  let I := ↥(A.erase a) × ↥C
  have card : Fintype.card I = 6 := by
    rw [show Fintype.card I = _ from Fintype.card_prod ↥(A.erase a) ↥C, Fintype.card_coe,Fintype.card_coe,
      card_erase_of_mem ha,four,card_pair bj]
  have ax : a ∉ B := Finset.disjoint_left.mp dis ha
  have ne (k : I) : k.1.val ≠ k.2.val.val := fun eq =>
    Finset.disjoint_left.mp dis (eq ▸ (mem_erase.mp k.1.property).2) k.2.val.property
  choose e he te using fun k : I => between (ne k)
  have cross (k : I) : crosses (A.erase a) B (e k) :=
    ⟨_,k.1.property,_,k.2.val.property,ne k,he k,te k⟩
  have off (k : I) := off_cross (show a ∉ A.erase a by simp) ax (cross k)
  rw [← card]
  refine independent_cost _ e (fun _ h => ⟨.inl h.1,h.2⟩)
    (fun k => ⟨.inr (cross k),off k⟩) ?_
  intro k span
  obtain ⟨l,lc,hl,hlive,moves'⟩ : ∃ l : B, l ∈ C ∧ l ≠ k.2.val ∧ c l ≠ 0 ∧
      c k.2.val / c l ∉ Set.range φ := by
    rcases mem_insert.mp k.2.property with h|h
    · rw [h]
      refine ⟨j,by simp [C],bj.symm,lj,?_⟩
      rintro ⟨x,hx⟩
      exact moves ⟨x⁻¹, by rw [map_inv₀,show Isolated.renameField a x = _ from hx,inv_div]⟩
    · rw [mem_singleton.mp h]
      exact ⟨b,by simp [C],bj,live,moves⟩
  obtain ⟨u,m,rate⟩ := prescribe four model onto k.1.val l
  let D := liftEdges (without F a) e (fun t => t ≠ k)
  have old : incl D (oldPairs a) := by
    rintro _ (h|⟨t,_,rfl⟩)
    · exact away.mpr h.2
    exact away.mpr (off t)
  apply moves'
  have test := rate _ (mem_erase.mp k.1.property).2 k.2.val
  rw [if_pos rfl,edge_rate (ne k) (he k) (te k)] at test
  rw [← test]
  refine old_eval a D old u ?_ _ (away.mpr (off k)) ((Isolated.spans_iff _ _ _).mp span)
  rintro _ (h|⟨t,nt,rfl⟩)
  · exact ⟨0,(map_zero _).trans (killEdge m h.1).symm⟩
  rw [← edge_rate (ne t) (he t) (te t),rate _ (mem_erase.mp t.1.property).2]
  split
  · rename_i eq
    have neq : t.2.val ≠ k.2.val := fun h => nt (Prod.ext (Subtype.ext eq) (Subtype.ext h))
    have eq' : t.2.val = l := by
      have x : t.2.val = b ∨ t.2.val = j := by simpa only [C,mem_insert,mem_singleton] using t.2.property
      have y : k.2.val = b ∨ k.2.val = j := by simpa only [C,mem_insert,mem_singleton] using k.2.property
      have z : l = b ∨ l = j := by simpa only [C,mem_insert,mem_singleton] using lc
      rcases y with y|y
      · exact (x.resolve_left (fun h => neq (h.trans y.symm))).trans
          (z.resolve_left (fun h => hl (h.trans y.symm))).symm
      exact (x.resolve_right (fun h => neq (h.trans y.symm))).trans
        (z.resolve_right (fun h => hl (h.trans y.symm))).symm
    exact ⟨1,by rw [eq',div_self hlive,map_one]⟩
  exact ⟨0,map_zero _⟩

theorem constant_ratios (four : A.card = 4) (ha : a ∈ A) (dis : Disjoint A B)
    (model : CrossModel F A B Q c d) (onto : Function.Surjective d)
    {U : Finset (Fin (n+1))} (s : A ⊆ U) (t : B ⊆ U) (sub : incl F (onSet U))
    (cap : spatial (n+1) (onSet U) = spatial (n+1) F + 4)
    (cost : spatial (n+1) F = spatial (n+1) (without F a) + 5) (deg : valence F a = 5)
    (b : B) (live : c b ≠ 0) (j : B) :
    c j / c b ∈ Set.range (Isolated.renameField a) := by
  by_contra bad
  have six := six_independent four ha dis model onto b j live bad
  let H := join F (crosses (A.erase a) B)
  have inc : incl F H := fun _ h => .inl h
  have hsub : incl H (onSet U) := fun e m =>
    m.elim (sub e) (cross_on ((erase_subset a A).trans s) t e)
  have deg' := card_le_card (neighbor_mono inc a)
  rw [card_neighbors,card_neighbors,deg] at deg'
  have three := restore_three (show 3 ≤ valence H a by omega)
  have ne : a ≠ b.val := fun eq => Finset.disjoint_left.mp dis (eq ▸ ha) b.property
  obtain ⟨e,ta,tb⟩ := between ne
  have inside : onSet U e := cross_on s t e ⟨_,ha,_,b.property,ne,ta,tb⟩
  have upper := (spatial (n+1)).mono (show incl (add H e) (onSet U) by
    rintro _ (h|rfl)
    · exact hsub _ h
    exact inside)
  change _ ≤ spatial (n+1) (without H a) at six
  have span : (spatial (n+1)).spans H e := by
    unfold Spokes.Rank.spans
    have := (spatial (n+1)).self_le H e
    omega
  obtain ⟨u,m,rate⟩ := prescribe four model onto a b
  have mh : u ∈ velocities H := by
    apply (mem_dualAnnihilator _).mpr
    suffices sub' : bars H ≤ LinearMap.ker u from fun _ hy => sub' hy
    apply span_le.mpr
    rintro _ ⟨g,(hg|⟨y,hy,z,hz,yz,ty,tz⟩),rfl⟩
    · exact killEdge m hg
    change u (loadRow g) = 0
    have test := rate y (mem_erase.mp hy).2 ⟨z,hz⟩
    rw [if_neg (mem_erase.mp hy).1,edge_rate yz ty tz] at test
    exact test
  have z := (mem_dualAnnihilator _).mp mh _ ((Isolated.spans_iff _ _ _).mp span)
  have test := rate _ ha b
  rw [edge_rate ne ta tb,z,if_pos rfl,div_self live] at test
  exact zero_ne_one test

end Varying

end Graver.Recipients
