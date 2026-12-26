import Graver.FlatProof.Base

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem join_edge {i j : Fin n} (_ij : i ≠ j) (a : touches e i) (b : touches e j)
    (m : j ∈ neighbors F i) : F e := by
  obtain ⟨_,f,h,u,w⟩ := (One.graph_adj _ _ _).mp m
  have eq : f = e := by
    have g := f.property
    have t := e.property
    apply Subtype.ext
    apply Prod.ext <;> unfold touches at * <;> omega
  exact eq ▸ h

theorem inside_closed (ex : incl (onSet b) F) (mem : v ∈ b) : b ⊆ insert v (neighbors F v) := by
  intro i hi
  by_cases eq : i = v
  · exact mem_insert.mpr (.inl eq)
  apply mem_insert_of_mem
  apply (One.graph_adj _ _ _).mpr
  rcases lt_or_gt_of_ne eq with lt|lt
  · exact ⟨Ne.symm eq,⟨(i,v),lt⟩,ex _ ⟨hi,mem⟩,.inr rfl,.inl rfl⟩
  exact ⟨Ne.symm eq,⟨(v,i),lt⟩,ex _ ⟨mem,hi⟩,.inl rfl,.inr rfl⟩

theorem add_center (old : incl (onSet b) F) (sub : b ⊆ neighbors F v) :
    incl (onSet (insert v b)) F := by
  intro e he
  have ne := ne_of_lt e.property
  rcases mem_insert.mp he.1 with i|i <;> rcases mem_insert.mp he.2 with j|j
  · exact (ne (i.trans j.symm)).elim
  · exact join_edge (i ▸ ne : v ≠ e.val.2) (.inl i) (.inr rfl) (sub j)
  · exact join_edge (j ▸ ne.symm : v ≠ e.val.1) (.inr j) (.inl rfl) (sub i)
  exact old e ⟨i,j⟩

theorem single_box (s : Simplicial F v) : insert v (neighbors F v) ∈ bodies F univ := by
  apply Cone.mem.mpr
  refine ⟨?_,subset_univ _,add_center s.2 Subset.rfl,?_⟩
  · rw [card_insert_of_not_mem off_neighbors,card_neighbors]; have := s.1; omega
  intro c sub _ clq
  exact Subset.antisymm (inside_closed clq (sub (mem_insert_self _ _))) sub

theorem unique_box (s : Simplicial F v) (hb : b ∈ bodies F univ) (hv : v ∈ b) :
    b = insert v (neighbors F v) := by
  have h := Cone.mem.mp hb
  exact (h.2.2.2 _ (inside_closed h.2.2.1 hv) (subset_univ _) (add_center s.2 Subset.rfl)).symm

theorem away_box (clq : incl (onSet b) (without F v)) (big : 5 ≤ b.card) : v ∉ b := by
  have sub : b ⊆ univ.erase v := clique_support (by omega) (fun _ m =>
    ⟨mem_erase.mpr ⟨fun e => (clq _ m).2 (.inl e),mem_univ _⟩,
     mem_erase.mpr ⟨fun e => (clq _ m).2 (.inr e),mem_univ _⟩⟩)
  exact fun m => (mem_erase.mp (sub m)).1 rfl

theorem away_clique (clq : incl (onSet b) F) (off : v ∉ b) :
    incl (onSet b) (without F v) := fun _ m => ⟨clq _ m,fun t => off (inside m t)⟩

theorem old_box (s : Simplicial F v) (hb : b ∈ bodies F univ) (hv : v ∉ b) :
    b ∈ bodies (without F v) univ ∧ b ≠ neighbors F v := by
  obtain ⟨big,sub,clq,maximal⟩ := Cone.mem.mp hb
  refine ⟨Cone.mem.mpr ⟨big,sub,away_clique clq hv,fun c bc cu cc =>
    maximal c bc cu (fun _ m => (cc _ m).1)⟩,?_⟩
  intro e
  subst b
  have eq := maximal _ (subset_insert _ _) (subset_univ _) (add_center s.2 (Subset.refl _))
  exact hv (eq ▸ mem_insert_self v (neighbors F v))

theorem lift_box (s : Simplicial F v) (hb : b ∈ bodies (without F v) univ)
    (ne : b ≠ neighbors F v) : b ∈ bodies F univ := by
  obtain ⟨big,sub,clq,maximal⟩ := Cone.mem.mp hb
  refine Cone.mem.mpr ⟨big,sub,fun _ m => (clq _ m).1,?_⟩
  intro c bc cu cc
  by_cases hv : v ∈ c
  · have off := away_box clq big
    have le : b ⊆ neighbors F v := fun i hi =>
      (mem_insert.mp (inside_closed cc hv (bc hi))).resolve_left (fun e => off (e ▸ hi))
    exact (ne (maximal _ le (subset_univ _) (away_clique s.2 off_neighbors)).symm).elim
  exact maximal c bc cu (away_clique cc hv)

theorem image_bodies (s : Simplicial F v) :
    (bodies F univ).image (fun b => b.erase v) =
      insert (neighbors F v) (bodies (without F v) univ) := by
  ext b
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    by_cases hv : v ∈ c
    · rw [unique_box s hc hv,erase_insert off_neighbors]
      exact mem_insert_self _ _
    rw [erase_eq_of_not_mem hv]
    exact mem_insert_of_mem (old_box s hc hv).1
  intro h
  by_cases eq : b = neighbors F v
  · subst b
    exact mem_image.mpr ⟨_,single_box s,erase_insert off_neighbors⟩
  have hb := (mem_insert.mp h).resolve_left eq
  have m := Cone.mem.mp hb
  exact mem_image.mpr ⟨b,lift_box s hb eq,erase_eq_of_not_mem (away_box m.2.2.1 m.1)⟩

theorem inj_bodies (s : Simplicial F v) :
    Set.InjOn (fun b : Finset (Fin n) => b.erase v) (bodies F univ) := by
  intro a ha b hb eq
  change a.erase v = b.erase v at eq
  by_cases va : v ∈ a <;> by_cases vb : v ∈ b
  · exact (unique_box s ha va).trans (unique_box s hb vb).symm
  · rw [unique_box s ha va,erase_insert off_neighbors,erase_eq_of_not_mem vb] at eq
    exact ((old_box s hb vb).2 eq.symm).elim
  · rw [unique_box s hb vb,erase_insert off_neighbors,erase_eq_of_not_mem va] at eq
    exact ((old_box s ha va).2 eq).elim
  rwa [erase_eq_of_not_mem va,erase_eq_of_not_mem vb] at eq

end Graver.FlatProof
