import Graver.Mover.Good

/-! # Adding bars to the retained graph and testing closure with pins -/
noncomputable section
namespace Graver.Mover
open Matrix Spokes Isolated Bridge Finset Module Complete
open scoped Classical

variable {n : ℕ} {A : Family (Edge n)} {T S : Finset (Fin n)}
    {i k l v b : Fin n} {s : FieldAt n} {w : Loads n} {e : Edge n}

def test (w : Loads n) (a b : Fin n) := rel a b ⬝ᵥ (vel w a - vel w b)

theorem test_sym (w : Loads n) (a b : Fin n) : test w a b = test w b a := by
  unfold test rel
  rw [← neg_sub (pos b),← neg_sub (vel w b),neg_dotProduct,dotProduct_neg,neg_neg]

theorem test_eval (w : Loads n) (ne : v ≠ b) (hv : touches e v) (hb : touches e b) :
    test w v b = loadRow e ⬝ᵥ w := by
  rw [bar_components]
  rcases hv with hv|hv <;> rcases hb with hb|hb
  · exact (ne (hv.symm.trans hb)).elim
  · rw [hv,hb]; rfl
  · rw [hv,hb,test_sym]; rfl
  exact (ne (hv.symm.trans hb)).elim

theorem test_neighbor (h : w ∈ Full A T) (m : b ∈ neighbors A v) : test w v b = 0 := by
  obtain ⟨ne,e,he,hv,hb⟩ := (One.graph_adj _ _ _).mp m
  rw [test_eval w ne hv hb]
  exact (pinned_iff.mp h).2 e he

theorem edge_pair (ne : v ≠ b) : ∃ e, touches e v ∧ touches e b := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(v,b),h⟩,.inl rfl,.inr rfl⟩
  exact ⟨⟨(b,v),h⟩,.inr rfl,.inl rfl⟩

theorem endpoints {p : Fin n → Prop} (ne : v ≠ b) (hv : touches e v) (hb : touches e b)
    (a : p v) (d : p b) : p e.val.1 ∧ p e.val.2 := by
  rcases hv with hv|hv <;> rcases hb with hb|hb
  · exact (ne (hv.symm.trans hb)).elim
  · rw [hv,hb];exact ⟨a,d⟩
  · rw [hv,hb];exact ⟨d,a⟩
  exact (ne (hv.symm.trans hb)).elim

def patch (A : Family (Edge n)) (v : Fin n) (S : Finset (Fin n)) :=
  fun e => A e ∨ touches e v ∧ ∃ b ∈ S, v ≠ b ∧ touches e b

theorem patch_iff : w ∈ Full (patch A v S) T ↔ w ∈ Full A T ∧ ∀ b ∈ S, test w v b = 0 := by
  constructor
  · intro h
    refine ⟨pinned_iff.mpr ⟨(pinned_iff.mp h).1,fun e he => (pinned_iff.mp h).2 e (.inl he)⟩,?_⟩
    intro b hb
    by_cases eq : v = b
    · simp [test,eq]
    obtain ⟨e,hv,tb⟩ := edge_pair eq
    rw [test_eval w eq hv tb]
    exact (pinned_iff.mp h).2 e (.inr ⟨hv,b,hb,eq,tb⟩)
  rintro ⟨h,eq⟩
  apply pinned_iff.mpr
  refine ⟨(pinned_iff.mp h).1,?_⟩
  rintro e (he|⟨hv,b,hb,ne,tb⟩)
  · exact (pinned_iff.mp h).2 e he
  rw [← test_eval w ne hv tb]
  exact eq b hb

theorem patch_old (old : incl A (oldPairs i)) (vi : v ≠ i) (sub : i ∉ S) :
    incl (patch A v S) (oldPairs i) := by
  rintro e (h|⟨hv,b,hb,ne,tb⟩)
  · exact old e h
  have g := endpoints (p:=fun a => a ≠ i) ne hv tb vi (fun t => sub (t ▸ hb))
  exact away.mpr (fun h => h.elim g.1 g.2)

theorem patch_deletes (old : incl A (oldPairs v)) : without (patch A v S) v = A := by
  funext e
  exact propext ⟨fun h => h.1.resolve_right (fun z => h.2 z.1),
    fun h => ⟨.inl h,away.mp (old e h)⟩⟩

theorem patch_neighbors (old : incl A (oldPairs v)) (off : v ∉ S) :
    neighbors (patch A v S) v = S := by
  ext b
  rw [neighbors,One.graph_adj]
  constructor
  · rintro ⟨ne,e,h,hv,hb⟩
    obtain ⟨_,a,ha,_,ta⟩ := h.resolve_left (fun g => away.mp (old e g) hv)
    have eq : a = b := by unfold touches at *;omega
    exact eq ▸ ha
  intro hb
  have ne : v ≠ b := fun e => off (e.symm ▸ hb)
  obtain ⟨e,hv,tb⟩ := edge_pair ne
  exact ⟨ne,e,.inr ⟨hv,b,hb,ne,tb⟩,hv,tb⟩

theorem pin_count (size : 3 ≤ T.card) (cl : incl (onSet T) A) :
    finrank (FieldAt n) ↥(Full A T) + spatial n A = spatial n (onSet (univ : Finset (Fin n))) := by
  have all : incl A (onSet univ) := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  rw [Full,pinned_dimension (subset_univ T) size cl all,dimension all]

theorem pin_spans (size : 3 ≤ T.card) (cl : incl (onSet T) A)
    (eq : ∀ w ∈ Full A T, loadRow e ⬝ᵥ w = 0) : (spatial n).spans A e := by
  have h := pin_count size cl
  have h' := pin_count (A:=Spokes.add A e) size (fun f g => .inl (cl f g))
  have sub : Full A T ≤ Full (Spokes.add A e) T := by
    intro w hw
    apply pinned_iff.mpr
    refine ⟨(pinned_iff.mp hw).1,?_⟩
    rintro f (hf|rfl)
    · exact (pinned_iff.mp hw).2 _ hf
    exact eq w hw
  have le := Submodule.finrank_mono sub
  have m := (spatial n).self_le A e
  unfold Spokes.Rank.spans
  omega


theorem eq_edge {e f : Edge n} (ne : k ≠ l) (hk : touches e k) (hl : touches e l)
    (gk : touches f k) (gl : touches f l) : e = f := by
  have a := e.property
  have b := f.property
  unfold touches at *
  apply Subtype.ext
  apply Prod.ext <;> omega

theorem star_bound (ne : k ≠ l) (cl : incl (onSet (others A k l)) (without A k)) :
    spatial n A ≤ spatial n (without A k) + 4 := by
  let U := others A k l
  let D := without A k
  let R := spatial n
  let C := onSet (insert k U)
  obtain ⟨f,hk,hl⟩ := edge_pair ne
  have cap : incl A (Spokes.add (join D C) f) := by
    intro e he
    by_cases touch : touches e k
    · by_cases mate : touches e l
      · exact .inr (eq_edge ne touch mate hk hl)
      have mem (a : Fin n) (ha : touches e a) : a ∈ insert k U := by
        by_cases ak : a = k
        · exact mem_insert.mpr (.inl ak)
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun t => mate (t ▸ ha),
          (One.graph_adj _ _ _).mpr ⟨Ne.symm ak,e,he,touch,ha⟩⟩)
      exact .inl (.inr ⟨mem _ (.inl rfl),mem _ (.inr rfl)⟩)
    exact .inl (.inl ⟨he,touch⟩)
  have overlap : incl (onSet U) (meet D C) := fun e he =>
    ⟨cl e he,mem_insert_of_mem he.1,mem_insert_of_mem he.2⟩
  have a := R.mono cap
  have b := R.unit (join D C) f
  have c := R.submod D C
  have d := R.mono overlap
  have e : R C = R (onSet U) + min U.card 3 := Complete.add_vertex (spatial_rules n)
    (fun m => off_neighbors (mem_erase.mp m).2)
  change R A ≤ R D + 4
  omega

theorem clique_small {G : Family (Edge n)} (s₀ : Site (W G i) T i k l s)
    (g : ∀ w ∈ Full (W G i) T, ∀ u v : Other (W G i) k l, test w u.val v.val = 0) :
    spatial n (W G i) ≤ spatial n (without (W G i) k) + 4 := by
  apply star_bound s₀.lk.symm
  intro e he
  have m (v : Fin n) (hv : v ∈ others (W G i) k l) : v ≠ i ∧ v ≠ k := by
    obtain ⟨ne,a,ha,_,h⟩ := (One.graph_adj _ _ _).mp (mem_erase.mp hv).2
    exact ⟨fun eq => away.mp ha.1 (eq ▸ h),ne.symm⟩
  have a := m _ he.1
  have b := m _ he.2
  have sp : (spatial n).spans (W G i) e := by
    apply pin_spans s₀.size s₀.clique
    intro w hw
    rw [← test_eval w (ne_of_lt e.property) (.inl rfl) (.inr rfl)]
    exact g w hw ⟨_,he.1⟩ ⟨_,he.2⟩
  have sp' : loadRow e ∈ bars (W G i) := (Isolated.spans_iff _ _ _).mp sp
  rw [bars_W] at sp'
  exact ⟨⟨away.mpr (fun t => t.elim a.1 b.1),(Isolated.spans_iff _ _ _).mpr sp'⟩,
    fun t => t.elim a.2 b.2⟩

end Graver.Mover
