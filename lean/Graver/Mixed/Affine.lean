import Graver.Mixed.GraphPencil
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Isolated
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000


variable {n : ℕ} {B F : Family (Graver.Edge (n+1))} {c w v : Fin (n+1)}
variable {E : Basis J (FieldAt (n+1)) (Col (n+1))}




theorem quadratic_lift (s : Series B v F) (hE : TetraAt E) (fresh : s.t ∉ Set.range (renameField v))
    {S : Finset (Fin (n+1))} (hs : S.card = 4) (off : v ∉ S) (sub : incl (onSet S) F)
    (T : Col (n+1) →ₗ[FieldAt (n+1)] Generic.V (n+1))
    (agree : ∀ i ∈ S, T (P i) = augment i s.u) :
    ∃ Q : Quad (n+1), OldQ (renameField v) Q E (std _) ∧
      (∀ x y, Q x y s.dir = x (T y) + y (T x)) ∧
      (∀ i ∈ S, Q (P i) (P i) = 0) := by
  obtain ⟨b,A,r,hb,hA,hr⟩ := old_basis hE hs off
  let U (i : J) : Lin (n+1) := A.constr (FieldAt (n+1)) (fun j => s.R (b i) (b j))
  let Q : Quad (n+1) := A.constr (FieldAt (n+1)) U
  have eq (i j) : Q (A i) (A j) = s.R (b i) (b j) := by
    have e : Q (A i) = U i := Basis.constr_basis _ _ _ _
    rw [e]
    exact Basis.constr_basis _ _ _ _
  refine ⟨Q,rebaseQ _ _ _ A _ r hr ?_,?_,?_⟩
  · intro k
    choose g hg using fun i j => s.prev S sub _ (hb i) _ (hb j) k
    exact ⟨g,fun i j => by rw [eq,hg]⟩
  · have basis (i j) : Q (A i) (A j) s.dir = A i (T (A j)) + A j (T (A i)) := by
      rw [eq,hA,hA,agree _ (hb i),agree _ (hb j),P_apply,P_apply]
      exact (s.val _ _).trans (mixed _ _ _).symm
    have mid (i : J) : (Q (A i)).flip s.dir = (A i).comp T +
        Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1)) (T (A i)) :=
      A.ext (fun j => basis i j)
    intro x y
    have out : (Q.flip y).flip s.dir =
        Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1)) (T y) + y.comp T :=
      A.ext (fun i => LinearMap.congr_fun (mid i) y)
    exact LinearMap.congr_fun out x
  intro i hi
  have onto : univ.image b = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact hb l
    have inj : Function.Injective b := fun i k h =>
      A.injective (by rw [hA,hA,h])
    rw [card_image_of_injective _ inj,card_univ,hs]; decide
  rw [← onto] at hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp hi
  rw [← hA,eq]
  apply cancel_old s fresh _ (s.prev S sub _ (hb l) _ (hb l))
  exact (s.val _ _).trans (by simp [pairRate])

theorem Pencil.no_affine {s : Series B v F} (p : Pencil s E c w) (hE : TetraAt E)
    (h : FirstFailure (n+1)) (b : Witness B)
    {j : Fin (n+1)} (low : valence B j = 5) (a : ¬ HasPivot B j) (vj : v ∈ neighbors B j)
    (out : c ∉ neighbors B j) (sub : incl (onSet ((neighbors B j).erase v)) F) : False := by
  have rest : s.u ∈ velocities (without B j) :=
    Submodule.dualAnnihilator_anti (rows_mono _ (show incl (without B j) B from fun _ g => g.1)) s.hu
  obtain ⟨T,hT⟩ := all_affine h b low a s.u rest
  let S := (neighbors B j).erase v
  have card : S.card = 4 := by unfold S; rw [card_erase_of_mem vj,card_neighbors,low]
  have agree (i) (hi : i ∈ S) : T (P i) = augment i s.u := hT ⟨i,(mem_erase.mp hi).2⟩
  obtain ⟨Q,prev,val,diag⟩ := quadratic_lift s hE p.fresh card (by simp [S]) sub T agree
  have kill : Q (P v) (P v) s.dir = 0 := by
    have t : T (P v) = augment v s.u := hT ⟨v,vj⟩
    rw [val,t,P_apply]
    exact (mixed v v s.u).trans (by simp [pairRate])
  obtain ⟨U,subU,sz⟩ := exists_subset_card_eq (s:=S.erase w) (n:=3)
    (by simpa [card] using (pred_card_le_card_erase (s:=S) (a:=w)))
  have up {i} (hi : i ∈ U) : i ∈ S := (mem_erase.mp (subU hi)).2
  have nc {i} (hi : i ∈ U) : i ≠ c := fun e => out (e ▸ (mem_erase.mp (up hi)).2)
  have nw {i} (hi : i ∈ U) : i ≠ w := (mem_erase.mp (subU hi)).1
  apply a
  refine ⟨U,sz,fun i hi => (mem_erase.mp (up hi)).2,?_⟩
  intro e he
  by_contra miss
  have bad := p.secant hE prev kill (ne_of_lt e.property) (nc he.1) (nw he.1)
      (nc he.2) (nw he.2) (diag _ (up he.1)) (diag _ (up he.2))
  rw [val,val,agree _ (up he.1),agree _ (up he.2),P_apply,P_apply] at bad
  have eq := mixed e.val.1 e.val.2 s.u
  unfold evaluate at eq
  rw [pair_value] at eq
  apply detects_flex h b low s.u s.hu s.nu e miss
  linear_combination eq - bad / 2

end Graver.Mixed
