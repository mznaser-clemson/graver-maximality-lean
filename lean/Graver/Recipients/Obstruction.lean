import Graver.Recipients.System

/-! Assemble the two-row argument. All matrix and rank reasoning here
works over an arbitrary characteristic-zero extension field. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

open Stack

variable [FiniteDimensional K W] [FiniteDimensional K Z] [CharZero K]
    {P : I → Z} {U V : Finset I} {p : I} {M : I → Row K Z W}
    {R : Submodule K (Row K Z W)} {Q : Quad K Z W} {E : Submodule K W}

def Obstruction (P : I → Z) (U V : Finset I) (Y : I → Row K Z W) : Prop :=
  ∃ T : Finset I, T.card = 3 ∧ T ⊆ V ∧
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ a ∉ T ∧ b ∉ T ∧
    ∃ X X' : W →ₗ[K] Dual K Z,
       3 ≤ finrank K (LinearMap.range (X.prod X')) ∧
       (∀ w, X w (P b) = 0 ∧ X' w (P a) = 0) ∧
       ∀ w, ∃ H : Z →ₗ[K] Dual K Z, (∀ y z, H y z = -H z y) ∧
         (∀ t ∈ T, ∀ z, Y t z w - H (P t) z = 0) ∧
         ∀ z, X w z = Y a z w - H (P a) z ∧ X' w z = Y b z w - H (P b) z

theorem obstruction (g : System P U V p E R Q M) (N : Quad K Z W) (Y : I → Row K Z W)
    (form : ∀ y z w, Q y z w = N y z w + N z y w)
    (fst : ∀ i ∈ U, ∀ z, N z (P i) = Y i z)
    (snd : ∀ i ∈ V, ∀ z w, M i z w = Y i z w + N (P i) z w) :
    Obstruction P U V Y := by
  obtain ⟨L,c,D,h,d⟩ := g.build
  obtain ⟨T,size,sub,pin,a,ha,b,hb,ne,ta,tb,za,zb,bound⟩ := d.select
  refine ⟨T,size,sub,a,ha,b,hb,ne,ta,tb,_,_,bound,?_,?_⟩
  · intro w
    change dot (L (P b)) (D w (P a)) = 0 ∧ dot (L (P a)) (D w (P b)) = 0
    rw [za,zb,zero_dot,zero_dot]
    exact ⟨rfl,rfl⟩
  intro w
  obtain ⟨H,skew,left,right⟩ := change_skew h N Y form fst snd w
  refine ⟨H,skew,?_,fun z => ⟨(left _ ha _).symm,(left _ hb _).symm⟩⟩
  intro i hi z
  rw [right _ (sub hi),pin _ hi,zero_dot]

theorem assemble {S J' : Type} [Field S] [Algebra S K]
    (P : I → Z) (U V : Finset I) (p : I)
    (N Q : Quad K Z W) (Y : I → Row K Z W)
    (M : V → W →ₗ[K] Dual K Z)
    (dimZ : finrank K Z = 4) (gen : Generic P K)
    (four : U.card = 4) (five : V.card = 5) (off : p ∉ U)
    (dim : finrank K W = 4) (T : Submodule K W) (two : finrank K T = 2)
    (form : ∀ y z w, Q y z w = N y z w + N z y w)
    (fst : ∀ i ∈ U, ∀ z, N z (P i) = Y i z)
    (snd : ∀ i : V, ∀ w z, M i w z = Y i.val z w + N (P i.val) z w)
    (self : ∀ i w, Y i (P i) w = 0)
    (van : ∀ i : V, ∀ w ∈ T, M i w (P p) = 0)
    (point : ∀ w ∈ T, Q (P p) (P p) w = 0)
    (inj : ∀ w ∈ T, (∀ y z, Q y z w = 0) → w = 0)
    (triangle : ∀ B : Finset I, B.card = 3 → B ⊆ U →
      ∃ w ∈ T, ∃ i ∈ B, ∃ j ∈ B, Q (P i) (P j) w ≠ 0)
    (restore : ∀ w (z : Dual K Z), (∀ i : V, M i w (P p) = z (P i.val)) →
      Q (P p) (P p) w = 2 * z (P p) → w ∈ T)
    (A : Basis J K Z) (B : Basis J' K W) (x : Fin 3 → K)
    (base : P p = lift A (bary x)) (fresh : AlgebraicIndependent S x)
    (om : ∀ i, OldD (algebraMap S K) (M i).flip A B)
    (oq : OldQ (algebraMap S K) Q A B)
    (many : ¬ RankOne M) : Obstruction P U V Y := by
  let R := span K (Set.range (fun i => (M i).flip))
  let M' (i : I) := if h : i ∈ V then (M ⟨i,h⟩).flip else 0
  have mem (i : V) : (M i).flip ∈ R := subset_span ⟨i,rfl⟩
  have coeff (i) (hi : i ∈ V) : M' i = (M ⟨i,hi⟩).flip := dif_pos hi
  have sym (y z) : Q y z = Q z y := by
    ext w
    rw [form,form,add_comm]
  have diag (i) (hi : i ∈ U) (w) : Q (P i) (P i) w = 0 := by
    rw [form,fst _ hi,self,add_zero]
  have kills (C) (hc : C ∈ R) (w) (hw : w ∈ T) : C (P p) w = 0 := by
    induction hc using Submodule.span_induction with
    | mem t mt => obtain ⟨i,rfl⟩ := mt; exact van _ _ hw
    | zero => rfl
    | add y z _ _ hy hz => simp [hy,hz]
    | smul a z _ hz => simp [hz]
  have joint (w) (zero : ∀ C ∈ R, ∀ z, C z w = 0) (q : ∀ y z, Q y z w = 0) : w = 0 :=
    inj _ (restore w 0 (fun i => zero _ (mem i) _) (by simp [q])) q
  have low : Small R Q := small_at (fun i => (M i).flip) Q A B om oq x fresh dim T two
    (fun i w hw => by rw [← base]; exact van _ _ hw)
    (fun w hw => by rw [← base]; exact point _ hw)
  obtain ⟨i,j,u,v,pivot⟩ := rank_at M A B om x fresh many
  rw [← base] at pivot
  have source : Source P U p T R Q :=
    ⟨dimZ,gen,four,off,dim,two,sym,diag,kills,inj,joint,triangle,low,
      _,mem i,_,mem j,u,v,pivot⟩
  have value (i) (hi : i ∈ V) (z w) : M' i z w = Y i z w + N (P i) z w := by
    rw [coeff _ hi]
    exact snd ⟨i,hi⟩ w z
  have sys : System P U V p T R Q M' := by
    refine ⟨source,five,?_,?_,?_,?_⟩
    · intro i hi
      rw [coeff _ hi]
      exact mem _
    · intro i hi w
      rw [form,value _ hi,self,zero_add,two_mul]
    · intro i hi hv w z
      rw [form,value _ hv,fst _ hi,add_comm]
    intro w z bar q
    apply restore w z _ q
    intro j
    have h := bar _ j.property
    rw [coeff _ j.property] at h
    exact h
  exact obstruction sys N Y form fst value

end Plane
end Graver.Recipients
