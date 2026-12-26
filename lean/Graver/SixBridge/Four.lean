import Graver.SixBridge.Spec
import Graver.Frame.Isolated
/-! # Four independent pair rates after deleting the adjacent centers -/
noncomputable section
namespace Graver.SixBridge
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

theorem four_gain (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (vi : v ∈ neighbors G i) (lv : valence G v = 6) :
    spatial n (completeRest i v) = spatial n (doubleDelete G i v) + 4 := by
  have iv := ((One.graph_adj _ _ _).mp vi).1
  have here := reverse_neighbor vi
  have deg : valence (without G i) v = 5 := by
    rw [← card_neighbors,deleted_neighbors iv,card_erase_of_mem here,card_neighbors,lv]
  have old : spatial n (doubleDelete G i v) = size (doubleDelete G i v) := by
    rw [h.isolated _ v (fun _ he => he.2),w.hereditary (fun _ he => he.1.1)]
  have size1 := partition G i
  have size2 := partition (without G i) v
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

structure Four (G : Family (Edge n)) (i v : Fin n) where
  e : Edge n
  t : BasisThree (add (doubleDelete G i v) e) (completeRest i v)
  z : Velocity n
  valid : z ∈ velocities (doubleDelete G i v)
  e1 : z (loadRow e) = 1
  a0 : z (loadRow t.e) = 0
  b0 : z (loadRow t.f) = 0
  c0 : z (loadRow t.g) = 0

theorem makeFour (h : FirstFailure n) (w : Witness G)
    (li : valence G i = 5) (vi : v ∈ neighbors G i) (lv : valence G v = 6) :
    Nonempty (Four G i v) := by
  let F := doubleDelete G i v
  let T := completeRest i v
  have g : spatial n T = spatial n F + 4 := four_gain h w li vi lv
  obtain ⟨e,he,r⟩ := (spatial n).augment (listing n) (by simp [listing])
    (show spatial n F < spatial n T by omega)
  have incl : incl (add F e) T := by
    rintro x (hx|rfl)
    · exact subRest _ hx
    exact he
  obtain ⟨t⟩ := makeThree incl (by omega)
  obtain ⟨z,hz,ze⟩ := separate (A:=F) (e:=e) (by unfold Spokes.Rank.spans; omega)
  let y : Stack.Triple n := ![z (loadRow t.e),z (loadRow t.f),z (loadRow t.g)]
  have te : t.move y (loadRow e) = 0 := killEdge (t.moves y) (.inr rfl)
  have tm : t.move y ∈ velocities F := Twin.vel_anti (fun _ a => .inl a) (t.moves y)
  refine ⟨⟨e,t,z - t.move y,sub_mem hz tm,by simp [ze,te],?_,?_,?_⟩⟩
  all_goals simp [(t.values y).1,(t.values y).2.1,(t.values y).2.2]
  all_goals simp [y]

namespace Four
variable (q : Four G i v)

def read : Velocity n →ₗ[FieldAt n] Space n where
  toFun u := ![u (loadRow q.e),u (loadRow q.t.e),u (loadRow q.t.f),u (loadRow q.t.g)]
  map_add' := by intro u w;funext j;fin_cases j <;> rfl
  map_smul' := by intro u w;funext j;fin_cases j <;> rfl

def move : Space n →ₗ[FieldAt n] Velocity n :=
  (LinearMap.proj 0).smulRight q.z +
    q.t.move.comp (LinearMap.pi fun j => LinearMap.proj j.succ)

theorem moves (m : Space n) : q.move m ∈ velocities (doubleDelete G i v) :=
  by
    have h : q.t.move (fun j => m j.succ) ∈ velocities (doubleDelete G i v) :=
      Twin.vel_anti (fun _ h => .inl h) (q.t.moves _)
    exact add_mem (Submodule.smul_mem _ (m 0) q.valid) h

theorem values (m : Space n) : q.read (q.move m) = m := by
  let y : Stack.Triple n := fun j => m j.succ
  have e : q.t.move y (loadRow q.e) = 0 := killEdge (q.t.moves y) (.inr rfl)
  obtain ⟨a,b,c⟩ := q.t.values y
  change q.read (m 0 • q.z + q.t.move y) = m
  funext j
  fin_cases j <;> simp [read,q.e1,q.a0,q.b0,q.c0,e,a,b,c]
  all_goals rfl


theorem read_equal {u w : Velocity n} (eq : ∀ e, completeRest i v e → u (loadRow e) = w (loadRow e)) :
    q.read u = q.read w := by
  have a := eq q.e (q.t.inside _ (.inl (.inl (.inl (.inr rfl)))))
  have b := eq q.t.e (q.t.inside _ (.inl (.inl (.inr rfl))))
  have c := eq q.t.f (q.t.inside _ (.inl (.inr rfl)))
  have d := eq q.t.g (q.t.inside _ (.inr rfl))
  simp [read,a,b,c,d]

theorem represent (u : Velocity n) (hu : u ∈ velocities (doubleDelete G i v))
    (e : Edge n) (he : completeRest i v e) : q.move (q.read u) (loadRow e) = u (loadRow e) := by
  let L := q.move (q.read u) - u
  have valid : L ∈ velocities (doubleDelete G i v) := sub_mem (q.moves _) hu
  have z : q.read L = 0 := by simp [L,values]
  have cover : bars (completeRest i v) ≤ LinearMap.ker L := by
    rw [← q.t.full]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,((((hx|rfl)|rfl)|rfl)|rfl),rfl⟩
    · exact killEdge valid hx
    · exact congrFun z 0
    · exact congrFun z 1
    · exact congrFun z 2
    exact congrFun z 3
  exact sub_eq_zero.mp (show L (loadRow e) = 0 from cover (Submodule.subset_span ⟨e,he,rfl⟩))

theorem pair (u : Velocity n) (hu : u ∈ velocities (doubleDelete G i v))
    (a b : Fin n) (ha : a ∈ remain i v) (hb : b ∈ remain i v) :
    pairRate a b (q.move (q.read u)) = pairRate a b u := by
  by_cases h : a = b
  · simp [h,pairRate]
  obtain ⟨e,ea,eb⟩ := Recipients.between h
  rw [Twin.edge_rate h ea eb,Twin.edge_rate h ea eb]
  apply q.represent u hu
  rcases ea with ea|ea <;> rcases eb with eb|eb
  · exact (h (ea.symm.trans eb)).elim
  · exact ⟨ea.symm ▸ ha,eb.symm ▸ hb⟩
  · exact ⟨eb.symm ▸ hb,ea.symm ▸ ha⟩
  exact (h (ea.symm.trans eb)).elim

theorem old {G : Family (Edge (n+1))} {i v : Fin (n+1)} (q : Four G i v) (o : J)
    (e : Edge (n+1)) (he : completeRest i v e) :
    q.move (Pi.basisFun _ J o) (loadRow e) ∈ Set.range (renameField v) := by
  let m := Pi.basisFun (FieldAt (n+1)) J o
  let u := q.move m
  have norm (j : J) : q.read u j ∈ Set.range (renameField v) := by
    change q.read (q.move m) j ∈ _
    rw [q.values]
    by_cases h : j = o
    · exact ⟨1,by simp [m,h]⟩
    exact ⟨0,by simp [m,Pi.single_apply,h]⟩
  have mem : loadRow e ∈ bars (add (add (add (add (doubleDelete G i v) q.e) q.t.e) q.t.f) q.t.g) := by
    rw [q.t.full]
    exact Submodule.subset_span ⟨e,he,rfl⟩
  refine old_eval v _ (fun x h => restOld x (q.t.inside x h)) u ?_ e (restOld e he) mem
  rintro _ ((((ha|rfl)|rfl)|rfl)|rfl)
  · exact ⟨0,(map_zero _).trans (killEdge (q.moves m) ha).symm⟩
  · exact norm 0
  · exact norm 1
  · exact norm 2
  exact norm 3

end Four
end Graver.SixBridge
