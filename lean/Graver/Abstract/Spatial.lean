import Graver.Abstract.Axioms
import Graver.AbstractSpatial.Closure
import Graver.Bridge.Rigid

/-! The generic three-dimensional rigidity matrix satisfies Graver's
closure axioms. The separating motion in A1 fixes the intersection. -/
noncomputable section
namespace Graver.Abstract
open Spokes Complete Finset Generic Bridge Module Submodule
open scoped Classical
set_option maxHeartbeats 750000
variable {n : ℕ} {F G : Family (Graver.Edge n)}
    {S T : Finset (Fin n)} {x y : Fin n} {e : Graver.Edge n}

theorem separator (big : 4 ≤ n) (small : T.card ≤ 2)
    (ox : x ∉ T) (oy : y ∉ T) (ne : x ≠ y) :
    ∃ f g : Aug n, P x f = 1 ∧ P y g = 1 ∧ P x g = 0 ∧ P y f = 0 ∧
      ∀ t ∈ T, P t f = 0 ∧ P t g = 0 := by
  let A := insert x (insert y T)
  have cnt : A.card ≤ 4 := by
    unfold A
    rw [card_insert_of_not_mem (by simp [ne,ox]),card_insert_of_not_mem oy]
    omega
  obtain ⟨W,sub,_,four⟩ := exists_subsuperset_card_eq (subset_univ A) cnt
    (by rwa [card_univ,Fintype.card_fin])
  obtain ⟨E,hE⟩ := fourBasis (show Fintype.card ↥W = 4 by simp [four])
    (fun i : W => i.val) Subtype.val_injective
  let f (i : W) := (Module.evalEquiv (FieldAt n) (Aug n)).symm (E.dualBasis i)
  have eq (i j : W) : P i.val (f j) = if i.val = j.val then 1 else 0 := by
    have act : E i (f j) = E.dualBasis j (E i) :=
      DFunLike.congr_fun ((Module.evalEquiv (FieldAt n) (Aug n)).apply_symm_apply (E.dualBasis j)) _
    rw [← hE i,act]
    by_cases h : i.val = j.val
    · rw [Subtype.ext h]; simp
    have h' : i ≠ j := fun e => h (congrArg Subtype.val e)
    simp [h,h',Finsupp.single_apply]
  let a : W := ⟨x,sub (by simp [A])⟩
  let b : W := ⟨y,sub (by simp [A])⟩
  refine ⟨f a,f b,?_,?_,?_,?_,?_⟩
  · simpa [a] using eq a a
  · simpa [b] using eq b b
  · simpa [a,b,ne] using eq a b
  · simpa [a,b,ne.symm] using eq b a
  intro t ht
  let c : W := ⟨t,sub (by simp [A,ht])⟩
  have tx : t ≠ x := fun e => ox (e ▸ ht)
  have ty : t ≠ y := fun e => oy (e ▸ ht)
  exact ⟨by simpa [a,c,tx] using eq c a,by simpa [b,c,ty] using eq c b⟩

theorem cut (big : 4 ≤ n) (small : (S ∩ T).card ≤ 2)
    (sub : incl F (join (onSet S) (onSet T)))
    (x : e.val.1 ∈ S) (ox : e.val.1 ∉ T) (oy : e.val.2 ∉ S) :
    ¬ (spatial n).spans F e := by
  obtain ⟨f,g,xf,yg,xg,yf,fix⟩ := separator big small
    (fun m => ox (mem_inter.mp m).2) (fun m => oy (mem_inter.mp m).1) e.property.ne
  let z (i : Fin n) : Aug n := if i ∈ S then P i f • g - P i g • f else 0
  have diag (i) : P i (z i) = 0 := by
    by_cases h : i ∈ S <;> simp [z,h,mul_comm]
  have pin (i) (h : i ∈ T) : z i = 0 := by
    by_cases m : i ∈ S
    · obtain ⟨l,r⟩ := fix i (mem_inter.mpr ⟨m,h⟩)
      simp [z,m,l,r]
    simp [z,m]
  have rate (a : Graver.Edge n) : P a.val.1 (z a.val.2) + P a.val.2 (z a.val.1) =
      -(asVelocity z) (loadRow a) := by
    have eq := Bridge.mixed a.val.1 a.val.2 (asVelocity z)
    rw [augmented z diag,augmented z diag,pair_value] at eq
    rw [P_apply,P_apply]
    exact eq
  have kills : bars F ≤ LinearMap.ker (asVelocity z) := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change asVelocity z (loadRow a) = 0
    apply neg_eq_zero.mp
    rw [← rate]
    rcases sub a ha with m|m
    · simp [z,m.1,m.2]
      ring
    simp [pin _ m.1,pin _ m.2]
  intro span
  have zero : asVelocity z (loadRow e) = 0 := kills ((Isolated.spans_iff _ _ _).mp span)
  have h := rate e
  simp [zero,z,x,oy,xf,yg,xg,yf] at h

theorem spatial_a1 (F G : Family (Graver.Edge n))
    (small : (vertices F ∩ vertices G).card ≤ 2) :
    incl ((spatial n).spans (join F G)) (join (onSet (vertices F)) (onSet (vertices G))) := by
  intro e h
  have sub : incl (join F G) (join (onSet (vertices F)) (onSet (vertices G))) :=
    fun a m => m.imp (endpoints a) (endpoints a)
  by_cases m : join F G e
  · exact sub _ m
  have big := span_large (spatial_rules n) h m
  have both := span_support (spatial_rules n) _ h
  rw [vertices_join] at both
  rcases mem_union.mp both.1 with a|a <;> rcases mem_union.mp both.2 with b|b
  · exact .inl ⟨a,b⟩
  · by_cases u : e.val.1 ∈ vertices G
    · exact .inr ⟨u,b⟩
    by_cases v : e.val.2 ∈ vertices F
    · exact .inl ⟨a,v⟩
    exact (cut big small sub a u v h).elim
  · by_cases u : e.val.1 ∈ vertices F
    · exact .inl ⟨u,b⟩
    by_cases v : e.val.2 ∈ vertices G
    · exact .inr ⟨a,v⟩
    rw [inter_comm] at small
    exact (cut big small (fun a m => (sub a m).symm) a u v h).elim
  exact .inr ⟨a,b⟩

theorem spatial_axioms (n : ℕ) : Axioms (spatial n) :=
  ⟨spatial_a1,glue (spatial_rules n)⟩

end Graver.Abstract
