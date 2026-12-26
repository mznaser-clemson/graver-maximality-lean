import Graver.Mover.Bundle

/-! # Fixed neighbors, clique agreement and the exceptional plane -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Spokes Isolated Bridge Finset Module
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {A : Family (Edge n)} {T : Finset (Fin n)}
    {i k l : Fin n} {s : FieldAt n}

namespace Bundle
variable (B : Bundle A T i k l s)

theorem restores (y : Vec (FieldAt n)) (h : B.S.x ⬝ᵥ y = 0) :
    ∃ t, B.S.OK B.S.x y t := by
  obtain ⟨u,hu,pin,mv,mt⟩ := B.H.covers y h
  let w := (functional n).symm u
  have wh : w ∈ Full A T := full_iff.mpr ⟨by simp [w,hu],pin⟩
  have p : vel w l = y := mt
  have q : vel w k = s • y := mv
  have z : rel k l ⬝ᵥ y = 0 := h
  obtain ⟨t,ht,_⟩ := B.restore wh (by rw [q,p,F,rigid,z,zero_smul,add_zero,← B.affine])
  exact ⟨t,p ▸ ht⟩

theorem good (H : B.S.Data) {v : Other A k l} (g : B.S.Good v)
    {y : Vec (FieldAt n)} {t : FieldAt n} (ok : B.S.OK B.S.x y t) :
    vel (B.mix y t) v.val = B.F v.val y := by
  apply sub_eq_zero.mp
  funext j
  have eq := row_vanish g y t (ok v) (H.coeff v) (Pi.single j 1)
  rw [← B.residual,single_dotProduct,one_mul] at eq
  exact eq

theorem fixed (H : B.S.Data) {v : Other A k l} (zero : B.S.a v = 0) :
    Fixed A T k l v.val B.β B.ψ := by
  intro w hw
  obtain ⟨t,ht⟩ := B.split hw
  rw [← ht v]
  apply sub_eq_zero.mp
  funext j
  have eq := B.residual v (Pi.single j 1) (vel w l) t
  rw [single_dotProduct,one_mul,(H.good_of_zero zero) _ (by simp [zero]),zero] at eq
  simpa using eq

theorem kernel_zero (b : spatial n A ≤ spatial n (without A k) + 4) :
    B.a = 0 := by
  have bound : finrank (FieldAt n) ↥(kept A T i k) ≤ 3 := by
    have := B.H.counts
    omega
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨f,inj,base,fresh⟩ := relative k l B.H.lk
    have old : Old f (kept A T i k) := old_kernel k (fun _ h => away.mpr h.2) base
    have a := residual_dimension inj old (site_plane B.H fresh)
    have eq := B.H.counts
    have z : LinearMap.ker (projected (kept A T i k) (fun j => (l,j))) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [← a] at bound; omega)
    let x : kept A T i k := ⟨B.a,B.kernel_mem⟩
    have m : x ∈ LinearMap.ker (projected (kept A T i k) (fun j => (l,j))) :=
      LinearMap.mem_ker.mpr (funext B.kernel_eq)
    rw [z,Submodule.mem_bot] at m
    exact congrArg Subtype.val m

end Bundle

variable {W : Family (Edge (n+1))} {Y : Finset (Fin (n+1))}
    {c x m : Fin (n+1)} {σ : FieldAt (n+1)}

theorem assemble (H : Site W Y c x m σ)
    (b : spatial (n+1) W ≤ spatial (n+1) (without W x) + 5) :
    ∃ B : Bundle W Y c x m σ, B.S.Data ∧ ∀ j, ∃ a, renameField x a = B.ψ j := by
  obtain ⟨f,inj,base,fresh⟩ := relative x m H.lk
  obtain ⟨β,ψ,eq⟩ := site_affine H b
  have old : Old f (kept W Y c x) := old_kernel x (fun _ h => away.mpr h.2) base
  have bound : finrank (FieldAt (n+1)) ↥(kept W Y c x) ≤ 4 := by
    have := H.counts
    omega
  obtain ⟨u,a,hu,ha,eu,ea,split⟩ := coordinates inj old (site_plane H fresh)
    bound
  let B : Bundle W Y c x m σ :=
    ⟨H,renameField x β,fun j => renameField x (ψ j),fun j p => f (C (u j p)),
      fun p => f (C (a p)),eq,hu,ha,by simp [eu,apply_ite f],by simp [ea],split⟩
  refine ⟨B,?_,fun j => ⟨ψ j,rfl⟩⟩
  apply Tests.data inj (fun v => rel_ne (mem_erase.mp v.property).1) B.restores
  · intro z j
    simpa only [fresh] using (Lift.coord (f:=f) (z:=z) j)
  intro z v j
  have keep (r) : Lift f z (renameField x r) (renameField x r) :=
    (base r) ▸ (Lift.old (f:=f) (z:=z) r)
  have hp (v : Fin (n+1)) (ne : v ≠ x) (j) : Lift f z (pos v j) (pos v j) := by
    obtain ⟨r,hr⟩ := retained_pos x v ne j
    rw [← hr]
    exact keep _
  have e (i) : Lift f z (rel v.val m i) (rel v.val m i) :=
    (hp _ ((Stack.rest_iff _).mp (B.retained v)).2 i).sub (hp _ H.lk i)
  refine ⟨e j,Lift.old _,fun r => ?_⟩
  have g (i) : Lift f z ((Pi.single r 1 : Vec (FieldAt (n+1))) i) ((Pi.single r 1 : Vec (FieldAt (n+1))) i) := by
    simp only [Pi.single_apply]
    split_ifs
    · simpa using keep 1
    simpa using keep 0
  exact (Lift.old _).sub ((((keep β).sub (Lift.dot (fun j => keep (ψ j)) e)).mul (g j)).add
    ((Lift.dot e g).mul (keep (ψ j))))

end Graver.Mover
