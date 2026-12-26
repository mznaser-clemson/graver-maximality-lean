import Graver.Mover.Fixed
import Graver.Recipients.RankOne
/-! # An isotropic subspace of the pin-preserving motions -/
noncomputable section
namespace Graver.SixBridge
open Mover
open Spokes Complete Finset Module Bridge Generic Stack Recipients Isolated Spatial
open scoped Classical
attribute [local instance] Graver.Midpoint.charZero
variable {n : ℕ} {G F : Family (Edge n)} {i v : Fin n} {A B : Finset (Fin n)}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


variable {a b : Fin n} {T : Finset (Fin n)} {u w : Loads n}

def Transverse (F : Family (Edge n)) (T : Finset (Fin n)) (a b : Fin n) :=
  ∀ u ∈ velocities F, (∀ t ∈ T, augment t u = 0) →
    P b (augment a u) = 0 ∧ P a (augment b u) = 0

theorem transverse_dot (h : Transverse F T a b) (hu : u ∈ Full F T) :
    rel a b ⬝ᵥ vel u a = 0 ∧ rel a b ⬝ᵥ vel u b = 0 := by
  obtain ⟨valid,pin⟩ := full_iff.mp hu
  obtain ⟨x,y⟩ := h _ valid (by
    intro t ht
    have eq := (vel_eq u t).trans (pin t ht)
    funext j
    cases j with
    | none =>
      change -(∑ m, pos t m * component (functional n u) t m) = 0
      simp [eq]
    | some j => exact congrFun eq j)
  rw [P_apply] at x y
  change -(∑ j, pos a j * component (functional n u) a j) +
    ∑ j, pos b j * component (functional n u) a j = 0 at x
  change -(∑ j, pos b j * component (functional n u) b j) +
    ∑ j, pos a j * component (functional n u) b j = 0 at y
  rw [vel_eq] at x y
  simp only [rel,sub_dotProduct]
  simp only [dotProduct]
  constructor
  · linear_combination -x
  linear_combination y

theorem transverse_pair (h : Transverse F T a b) (hu : u ∈ Full F T) (hw : w ∈ Full F T) :
    vel u a ⬝ᵥ vel w b = vel u b ⬝ᵥ vel w a := by
  have eq := (transverse_dot h (bracket_mem hu hw)).1
  have x := congrArg (D u) (transverse_dot h hw).1
  have y := congrArg (D w) (transverse_dot h hu).1
  rw [D_dot,D_rel,sub_dotProduct,map_zero] at x y
  have br : vel (bracket u w) a = along u (vel w a) - along w (vel u a) := rfl
  rw [br,dotProduct_sub] at eq
  rw [dotProduct_comm (vel w a),dotProduct_comm (vel w b)] at y
  linear_combination x - y - eq

theorem sums {u v : Fin 3 → FieldAt n} (h : u ⬝ᵥ u + v ⬝ᵥ v = 0) : u = 0 ∧ v = 0 := by
  obtain ⟨p,hp⟩ := Placement.exists_real n
  let f : FieldAt n →+* ℝ := IsFractionRing.lift
    (g := (MvPolynomial.aeval p : Graver.Poly n →ₐ[ℚ] ℝ).toRingHom) hp
  let x := fun i => f (u i)
  let y := fun i => f (v i)
  have eq : x ⬝ᵥ x + y ⬝ᵥ y = 0 := by
    simpa only [x,y,dotProduct,map_sum,map_mul,map_zero,map_add] using congrArg f h
  have a : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have b : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have ax : x = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have by' : y = 0 := dotProduct_self_eq_zero.mp (by linarith)
  constructor
  · funext j; apply f.injective; rw [Pi.zero_apply,map_zero];exact congrFun ax j
  funext j; apply f.injective; rw [Pi.zero_apply,map_zero]; exact congrFun by' j

theorem isotropic {V : Type} [AddCommGroup V] [Module (FieldAt n) V] [FiniteDimensional (FieldAt n) V]
    (X Y : V →ₗ[FieldAt n] (Fin 3 → FieldAt n)) (e : Fin 3 → FieldAt n)
    (ne : e ≠ 0) (ker : ∀ u, X u = 0 → Y u = 0 → u = 0)
    (perp : ∀ u, e ⬝ᵥ X u = 0 ∧ e ⬝ᵥ Y u = 0)
    (alt : ∀ u w, X u ⬝ᵥ Y w = Y u ⬝ᵥ X w) : finrank (FieldAt n) V ≤ 2 := by
  let L : (V × V × FieldAt n) →ₗ[FieldAt n] ((Fin 3 → FieldAt n) × (Fin 3 → FieldAt n)) :=
    { toFun := fun p => (X p.1 + Y p.2.1 + p.2.2 • e,Y p.1 - X p.2.1)
      map_add' := by intro p q; apply Prod.ext <;> simp [add_smul] <;> abel
      map_smul' := by intro r p; apply Prod.ext <;> simp [smul_add,smul_sub,smul_smul] }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    rintro ⟨u,w,t⟩ h
    have h₁ : X u + Y w + t • e = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp h)
    have h₂ : Y u - X w = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp h)
    have dot := congrArg (fun z => e ⬝ᵥ z) h₁
    simp only [dotProduct_add,dotProduct_smul,dotProduct_zero,(perp _).1,(perp _).2,zero_add,
      smul_eq_mul] at dot
    have ht := (mul_eq_zero.mp dot).resolve_right (norm_ne ne)
    rw [ht,zero_smul,add_zero] at h₁
    have h₃ := alt u w
    rw [eq_neg_of_add_eq_zero_left h₁,sub_eq_zero.mp h₂,neg_dotProduct] at h₃
    obtain ⟨a,b⟩ := sums (u:=Y w) (v:=X w) (by linear_combination -h₃)
    have hw := ker _ b a
    have hu := ker u (by simpa [a] using h₁) (by simpa [b] using h₂)
    rw [hu,hw,ht]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_prod,finrank_prod,finrank_pi,Fintype.card_fin,finrank_self] at dim
  omega

def get : DualCol n →ₗ[FieldAt n] (Fin 3 → FieldAt n) :=
  LinearMap.pi fun j => (Module.Dual.eval (FieldAt n) (Col n)) (LinearMap.proj (some j))

theorem pair_bound (ne : a ≠ b)
    (perp : ∀ u ∈ velocities F, (∀ t ∈ T, augment t u = 0) →
      P b (augment a u) = 0 ∧ P a (augment b u) = 0)
    {W : Type} [AddCommGroup W] [Module (FieldAt n) W]
    (L : W →ₗ[FieldAt n] (DualCol n × DualCol n))
    (rep : ∀ w, ∃ u ∈ velocities F, (∀ t ∈ T, augment t u = 0) ∧
      ∀ z : Col n, (L w).1 z = z (augment a u) ∧ (L w).2 z = z (augment b u)) :
    finrank (FieldAt n) (LinearMap.range L) ≤ 2 := by
  let V := LinearMap.range L
  let X : V →ₗ[FieldAt n] (Fin 3 → FieldAt n) := get.comp ((LinearMap.fst _ _ _).comp V.subtype)
  let Y : V →ₗ[FieldAt n] (Fin 3 → FieldAt n) := get.comp ((LinearMap.snd _ _ _).comp V.subtype)
  have match_vel (p : V) : ∃ u ∈ Full F T, X p = vel u a ∧ Y p = vel u b ∧
      ∀ z : Col n, p.val.1 z = z (augment a (functional n u)) ∧ p.val.2 z = z (augment b (functional n u)) := by
    obtain ⟨p,w,rfl⟩ := p
    obtain ⟨u,hu,pin,g⟩ := rep w
    let d := (functional n).symm u
    have hd : d ∈ Full F T := by
      rw [full_iff]
      exact ⟨by simp [d,hu],fun t ht => funext fun j => congrFun (pin t ht) (some j)⟩
    refine ⟨d,hd,funext (fun j => (g (LinearMap.proj (some j))).1),
      funext (fun j => (g (LinearMap.proj (some j))).2),?_⟩
    simpa [d] using g
  have zero (p : V) (x : X p = 0) (y : Y p = 0) : p = 0 := by
    obtain ⟨u,_,gx,gy,g⟩ := match_vel p
    have z (t : Fin n) (e : vel u t = 0) : augment t (functional n u) = 0 := by
      have h := (vel_eq u t).trans e
      funext j
      cases j with
      | none =>
        change -(∑ j, pos t j * component (functional n u) t j) = 0
        simp [h]
      | some j => exact congrFun h j
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext
      intro r
      rw [(g r).1,z _ (gx.symm.trans x),map_zero]
      rfl
    apply LinearMap.ext
    intro r
    rw [(g r).2,z _ (gy.symm.trans y),map_zero]
    rfl
  refine isotropic (V:=↥V) X Y (rel a b) (fun eq => pos_ne ne 0 (sub_eq_zero.mp (congrFun eq 0))) zero ?_ ?_
  · intro p
    obtain ⟨u,hu,gx,gy,_⟩ := match_vel p
    rw [gx,gy]
    exact transverse_dot perp hu
  intro p q
  obtain ⟨u,hu,gx,gy,_⟩ := match_vel p
  obtain ⟨w,hw,hx,hy,_⟩ := match_vel q
  rw [gx,gy,hx,hy]
  exact transverse_pair perp hu hw

end Graver.SixBridge
