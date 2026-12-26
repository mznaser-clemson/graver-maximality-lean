import Graver.Bridge.Triangle

/-! Rank loss on deleting two adjacent degree-five vertices. -/
noncomputable section
namespace Graver.Stack
open Spokes Complete Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {i v : Fin n}

def doubleDelete (B : Family (Edge n)) (i v : Fin n) := without (without B i) v
def remain (i v : Fin n) := (univ.erase i).erase v
def completeRest (i v : Fin n) := onSet (remain i v)

theorem rest_iff (x : Fin n) : x ∈ remain i v ↔ x ≠ i ∧ x ≠ v := by
  simp [remain,and_comm]

theorem subRest : incl (doubleDelete B i v) (completeRest i v) := by
  intro e he
  exact ⟨(rest_iff _).mpr ⟨fun h => he.1.2 (.inl h),fun h => he.2 (.inl h)⟩,
    (rest_iff _).mpr ⟨fun h => he.1.2 (.inr h),fun h => he.2 (.inr h)⟩⟩

theorem restOld : incl (completeRest i v) (oldPairs v) :=
  fun _ he => away.mpr fun ht => ((rest_iff _).mp (inside he ht)).2 rfl

theorem deleted_neighbors (iv : i ≠ v) :
    neighbors (without B i) v = (neighbors B v).erase i := by
  ext x
  simp only [neighbors,mem_erase,One.graph_adj]
  constructor
  · rintro ⟨ne,e,h,hv,hx⟩
    exact ⟨fun xi => h.2 (xi ▸ hx),ne,e,h.1,hv,hx⟩
  · rintro ⟨xi,ne,e,h,hv,hx⟩
    refine ⟨ne,e,⟨h,?_⟩,hv,hx⟩
    unfold touches at *
    omega

theorem threeGain (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lv : valence B v = 5) (adj : (graphOf B).Adj i v) :
    spatial n (completeRest i v) = spatial n (doubleDelete B i v) + 3 := by
  have iv := adj.ne
  have here : i ∈ neighbors B v := by simpa [neighbors] using adj.symm
  have deg : valence (without B i) v = 4 := by
    rw [← card_neighbors,deleted_neighbors iv,card_erase_of_mem here,card_neighbors,lv]
  have old : spatial n (doubleDelete B i v) = size (doubleDelete B i v) := by
    rw [h.isolated _ v (fun _ he => he.2),w.hereditary (fun _ he => he.1.1)]
  have size1 := partition B i
  have size2 := partition (without B i) v
  have total := cofactor_full (n:=n) (by have := first_large h; omega)
  have eq := w.full
  have free := w.free
  have big := first_large h
  have card : (remain i v).card = n - 2 := by
    rw [remain,card_erase_of_mem (by simp [Ne.symm iv] : v ∈ univ.erase i),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  rw [completeRest,Complete.formula (spatial_rules n),card,if_neg (by omega),old,doubleDelete]
  omega


open Bridge Submodule

abbrev Triple (n : ℕ) := Fin 3 → FieldAt n

structure BasisThree (D T : Family (Edge n)) where
  e : Edge n
  f : Edge n
  g : Edge n
  inside : incl (add (add (add D e) f) g) T
  full : bars (add (add (add D e) f) g) = bars T
  X : Fin 3 → Velocity n
  valid : ∀ i, X i ∈ velocities D
  norm : ∀ i, X i (loadRow e) = (Pi.basisFun (FieldAt n) (Fin 3) i) 0 ∧
    X i (loadRow f) = (Pi.basisFun (FieldAt n) (Fin 3) i) 1 ∧
    X i (loadRow g) = (Pi.basisFun (FieldAt n) (Fin 3) i) 2

theorem killEdge {D : Family (Edge n)} {X : Velocity n} {e : Edge n}
    (h : X ∈ velocities D) (he : D e) : X (loadRow e) = 0 :=
  (mem_dualAnnihilator _).mp h _ (subset_span ⟨e,he,rfl⟩)

theorem makeThree {D T : Family (Edge n)} (sub : incl D T)
    (gain : spatial n T = spatial n D + 3) : Nonempty (BasisThree D T) := by
  let r := spatial n
  change r T = r D + 3 at gain
  obtain ⟨e,te,he⟩ := r.augment (listing n) (by simp [listing]) (show r D < r T by omega)
  obtain ⟨f,tf,hf⟩ := r.augment (listing n) (by simp [listing]) (show r (add D e) < r T by omega)
  obtain ⟨g,tg,hg⟩ := r.augment (listing n) (by simp [listing])
    (show r (add (add D e) f) < r T by omega)
  have inside : incl (add (add (add D e) f) g) T := by
    rintro _ (((h|rfl)|rfl)|rfl)
    · exact sub _ h
    · exact te
    · exact tf
    · exact tg
  have full : bars (add (add (add D e) f) g) = bars T := by
    apply Submodule.eq_of_le_of_finrank_eq (rows_mono _ inside)
    change r (add (add (add D e) f) g) = r T
    omega
  obtain ⟨x,hx,xe⟩ := separate (A:=D) (e:=e) (by change ¬ r.spans D e; unfold Spokes.Rank.spans; omega)
  obtain ⟨y,hy,yf⟩ := separate (A:=add D e) (e:=f)
    (by change ¬ r.spans (add D e) f; unfold Spokes.Rank.spans; omega)
  obtain ⟨z,hz,zg⟩ := separate (A:=add (add D e) f) (e:=g)
    (by change ¬ r.spans (add (add D e) f) g; unfold Spokes.Rank.spans; omega)
  have ye := killEdge (e:=e) hy (.inr rfl)
  have ze := killEdge (e:=e) hz (.inl (.inr rfl))
  have zf := killEdge (e:=f) hz (.inr rfl)
  let y' := y - y (loadRow g) • z
  let x' := x - x (loadRow f) • y' - x (loadRow g) • z
  have yd : y ∈ velocities D :=
    dualAnnihilator_anti (rows_mono _ (show incl D (add D e) from fun _ h => .inl h)) hy
  have zd : z ∈ velocities D := dualAnnihilator_anti (rows_mono _
    (show incl D (add (add D e) f) from fun _ h => .inl (.inl h))) hz
  have yd' : y' ∈ velocities D := sub_mem yd ((velocities D).smul_mem _ zd)
  have xd' : x' ∈ velocities D := sub_mem (sub_mem hx ((velocities D).smul_mem _ yd'))
    ((velocities D).smul_mem _ zd)
  refine ⟨⟨e,f,g,inside,full,![x',y',z],?_,?_⟩⟩
  · intro k
    fin_cases k
    · exact xd'
    · exact yd'
    · exact zd
  · intro k
    fin_cases k <;> simp [x',y',xe,ye,yf,ze,zf,zg,Pi.single_apply]


namespace BasisThree
variable {D T : Family (Edge n)} (q : BasisThree D T)

def move : Triple n →ₗ[FieldAt n] Velocity n :=
  (Pi.basisFun (FieldAt n) (Fin 3)).constr (FieldAt n) q.X

theorem move_basis (k : Fin 3) :
    q.move (Pi.basisFun (FieldAt n) (Fin 3) k) = q.X k := by
  simp [move,Pi.single_apply]

theorem moves (m : Triple n) : q.move m ∈ velocities D := by
  rw [← (Pi.basisFun (FieldAt n) (Fin 3)).sum_repr m,map_sum]
  apply sum_mem
  intro k _
  rw [map_smul,move_basis]
  exact (velocities D).smul_mem _ (q.valid k)

theorem values (m : Triple n) :
    q.move m (loadRow q.e) = m 0 ∧ q.move m (loadRow q.f) = m 1 ∧
      q.move m (loadRow q.g) = m 2 := by
  have aux (e : Edge n) (i : Fin 3)
      (h : ∀ k, q.X k (loadRow e) = (Pi.basisFun (FieldAt n) (Fin 3) k) i) :
      q.move m (loadRow e) = m i := by
    rw [← (Pi.basisFun (FieldAt n) (Fin 3)).sum_repr m,map_sum]
    simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,move_basis,h,
      Finset.sum_apply,Pi.smul_apply]
  exact ⟨aux _ _ (fun k => (q.norm k).1),aux _ _ (fun k => (q.norm k).2.1),
    aux _ _ (fun k => (q.norm k).2.2)⟩

theorem represent (u : Velocity n) (hu : u ∈ velocities D) :
    ∃ m : Triple n, ∀ e, T e → q.move m (loadRow e) = u (loadRow e) := by
  let m : Triple n := ![u (loadRow q.e),u (loadRow q.f),u (loadRow q.g)]
  let L := q.move m - u
  have valid : L ∈ velocities D := sub_mem (q.moves m) hu
  have cover : bars T ≤ LinearMap.ker L := by
    rw [← q.full]
    apply span_le.mpr
    rintro _ ⟨x,(((hx|rfl)|rfl)|rfl),rfl⟩
    · exact killEdge valid hx
    · exact sub_eq_zero.mpr (q.values m).1
    · exact sub_eq_zero.mpr (q.values m).2.1
    · exact sub_eq_zero.mpr (q.values m).2.2
  refine ⟨m,fun e he => ?_⟩
  exact sub_eq_zero.mp (show L (loadRow e) = 0 from cover (subset_span ⟨e,he,rfl⟩))

theorem old {F R : Family (Edge (n+1))} (q : BasisThree F R) (v : Fin (n+1))
    (sub : incl R (oldPairs v)) (k : Fin 3) (e : Edge (n+1)) (he : R e) :
    q.X k (loadRow e) ∈ Set.range (Isolated.renameField v) := by
  have vals (j : Fin 3) : Pi.basisFun (FieldAt (n+1)) (Fin 3) k j ∈
      Set.range (Isolated.renameField v) := by
    by_cases h : k = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [Pi.single_apply,Ne.symm h]⟩
  have mem : loadRow e ∈ bars (add (add (add F q.e) q.f) q.g) := by
    rw [q.full]
    exact subset_span ⟨e,he,rfl⟩
  refine old_eval v _ (fun x h => sub x (q.inside x h)) _ ?_ e (sub e he) mem
  rintro _ (((ha|rfl)|rfl)|rfl)
  · exact ⟨0,(map_zero _).trans (killEdge (q.valid k) ha).symm⟩
  · rw [(q.norm k).1]; exact vals _
  · rw [(q.norm k).2.1]; exact vals _
  · rw [(q.norm k).2.2]; exact vals _

end BasisThree






end Graver.Stack
