import Graver.Mover.Forms
import Graver.Mover.Single

/-! # The impossible neighbor on the actual retained graph -/
noncomputable section
namespace Graver.Mover
open Matrix MvPolynomial Spokes Bridge Isolated Finset
open scoped Classical

variable {n : ℕ} {A : Family (Edge n)} {T : Finset (Fin n)}
    {i k l v : Fin n} {s : FieldAt n}

theorem full_iff {u : Loads n} : u ∈ Full A T ↔
    functional n u ∈ velocities A ∧ ∀ v ∈ T, vel u v = 0 := by
  have eq : functional n u ∈ velocities A ↔
      ∀ e : Edge n, A e → loadRow e ⬝ᵥ u = 0 := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · exact fun h e he => h _ (Submodule.subset_span ⟨e,he,rfl⟩)
    · intro h
      have le : bars A ≤ LinearMap.ker (functional n u) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        exact h e he
      exact fun _ he => le he
  rw [pinned_iff,eq]
  constructor
  · exact fun h => ⟨h.2,fun i hi => funext fun j => h.1 i (.inr hi) j⟩
  · exact fun h => ⟨fun i hi j => congrFun (h.2 i (hi.resolve_left (not_not.mpr (mem_univ _)))) j,h.1⟩

theorem vel_eq (u : Loads n) (v : Fin n) :
    component (functional n u) v = vel u v := by
  funext j
  simp [component,functional,vel]

theorem site_onto (H : Site A T i k l s) :
    ∀ y : Triple (FieldAt n), rel k l ⬝ᵥ y = 0 → ∃ u ∈ Full A T, vel u l = y := by
  intro y hy
  obtain ⟨w,hw,pin,_,e⟩ := H.covers y hy
  refine ⟨(functional n).symm w,full_iff.mpr ⟨by rwa [LinearEquiv.apply_symm_apply],?_⟩,e⟩
  exact pin

theorem site_coupled {k l : Label A i}
    (rep : ∀ x y : Triple (FieldAt n),
      (∃ u ∈ velocities (without A i), pinnedAt u k l ∧
        component u k.val = x ∧ component u l.val = y) ↔
      x = s • y ∧ ∑ j, (pos k.val j - pos l.val j) * y j = 0) :
    Couples (W A i) (anchors k l) k.val l.val s := by
  intro u hu
  obtain ⟨valid,pin⟩ := full_iff.mp hu
  unfold velocities at valid
  rw [bars_W] at valid
  have p : pinnedAt (functional n u) k l := by
    intro a ak al
    have mem : a.val ∈ anchors k l := mem_erase.mpr
      ⟨fun h => al (Subtype.ext h),mem_erase.mpr ⟨fun h => ak (Subtype.ext h),a.property⟩⟩
    have eq := (vel_eq u a.val).trans (pin _ mem)
    funext j
    cases j with
    | none =>
      change -(∑ m, pos a.val m * component (functional n u) a.val m) = 0
      simp [eq]
    | some j => exact congrFun eq j
  exact ((rep _ _).mp ⟨_,valid,p,vel_eq _ _,vel_eq _ _⟩).1

theorem full_keep {u : Loads n} (h : u ∈ kept A T i k) :
    u ∈ Full (without A k) T :=
  pinned_iff.mpr ⟨fun a ha => (pinned_iff.mp h).1 a
    (.inr (ha.resolve_left (not_not.mpr (mem_univ _)))),(pinned_iff.mp h).2⟩

def ratio (β : FieldAt n) (ψ : Triple (FieldAt n)) (v l : Fin n) :=
  β - ψ ⬝ᵥ rel v l

def rigid (β : FieldAt n) (ψ : Triple (FieldAt n)) (l v : Fin n)
    (y : Triple (FieldAt n)) :=
  ratio β ψ v l • y + (rel v l ⬝ᵥ y) • ψ

def Fixed (A : Family (Edge n)) (T : Finset (Fin n)) (k l v : Fin n)
    (β : FieldAt n) (ψ : Triple (FieldAt n)) :=
  ∀ u ∈ Full (without A k) T, vel u v = rigid β ψ l v (vel u l)

section
variable {B : Family (Edge (n+1))} {Y : Finset (Fin (n+1))}
    {c x m b : Fin (n+1)} {σ β : FieldAt (n+1)} {ψ : Triple (FieldAt (n+1))}

theorem witness_old (H : Site B Y c x m σ) (bm : b ≠ m) :
    ∃ w ∈ Full (without B x) Y, (∀ i, i ≠ x → ∀ j, ∃ a, renameField x a = w (i,j)) ∧
      rate b m w ≠ 0 := by
  obtain ⟨f,inj,base,fresh⟩ := relative x m H.lk
  have old : Old f (kept B Y c x) := old_kernel x (fun _ h => away.mpr h.2) base
  obtain ⟨w,hw,eq⟩ := unit_mate inj old (site_plane H fresh) 0
  refine ⟨_,full_keep hw,fun i _ j => ⟨w (i,j),(base _).symm⟩,?_⟩
  change rel b m ⬝ᵥ (fun j => f (C (w (m,j)))) ≠ 0
  simp [rel,dotProduct,Fin.sum_univ_three,eq,sub_ne_zero.mpr (pos_ne bm 0)]

theorem fixed_nonzero (H : Site B Y c x m σ)
    (couple : Couples B Y x m σ) (ns : σ ≠ 0)
    (rep : σ = ratio β ψ x m) (old : ∀ j, ∃ a, renameField x a = ψ j)
    (bm : b ≠ m) (bx : b ≠ x) (fixed : Fixed B Y x m b β ψ) :
    ratio β ψ b m ≠ 0 := by
  intro zero
  have fiber : Fiber (without B x) Y b m ψ := by
    intro u hu
    rw [fixed _ hu,rigid,zero,zero_smul,zero_add]
    rfl
  obtain ⟨w,hw,ow,nw⟩ := witness_old H bm
  apply pole_excluded H.lk bm bx ns fiber couple (site_onto H) old hw ow nw
  rw [rep,ratio,rel,rel,dotProduct_sub,dotProduct_sub]
  rw [ratio,rel,dotProduct_sub] at zero
  linear_combination zero

end

end Graver.Mover
