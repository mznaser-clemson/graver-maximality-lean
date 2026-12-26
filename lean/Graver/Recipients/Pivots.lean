import Graver.Recipients.RankOne

/-! Elementary two-row pivots and the degree-two interpolation principle
for the moving linear stack. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

abbrev Row (K Z W : Type) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] := Z →ₗ[K] Dual K W

abbrev Quad (K Z W : Type) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] := Z →ₗ[K] Row K Z W

def Minor (a b : Dual K W) (u v : W) := a u * b v - a v * b u

structure Frame (a b : Dual K W) (u v : W) : Prop where
  au : a u = 1
  av : a v = 0
  bu : b u = 0
  bv : b v = 1

def Planar (a b c : Dual K W) := ∃ r s : K, c = r • a + s • b

theorem normalize {a b : Dual K W} {u v : W} (ne : Minor a b u v ≠ 0)
    (L : Submodule K W) (hu : u ∈ L) (hv : v ∈ L) :
    ∃ p ∈ L, ∃ q ∈ L, Frame a b p q := by
  let d := Minor a b u v
  refine ⟨d⁻¹ • (b v • u - b u • v),L.smul_mem _ (L.sub_mem (L.smul_mem _ hu) (L.smul_mem _ hv)),
    d⁻¹ • (a u • v - a v • u),L.smul_mem _ (L.sub_mem (L.smul_mem _ hv) (L.smul_mem _ hu)),?_⟩
  constructor <;> simp only [map_smul,map_sub,smul_eq_mul,d] <;> field_simp <;> (try unfold Minor) <;> ring

theorem normalize' {a b : Dual K W} {u v : W} (ne : Minor a b u v ≠ 0) :
    ∃ p q, Frame a b p q := by
  obtain ⟨p,_,q,_,f⟩ := normalize ne ⊤ mem_top mem_top
  exact ⟨p,q,f⟩

theorem Frame.nonzero {a b : Dual K W} {u v : W} (p : Frame a b u v) :
    Minor a b u v ≠ 0 := by simp [Minor,p.au,p.av,p.bu,p.bv]

theorem Frame.coefficients {a b c : Dual K W} {u v : W}
    (p : Frame a b u v) (h : Planar a b c) :
    c = c u • a + c v • b := by
  obtain ⟨r,s,rfl⟩ := h
  simp [p.au,p.av,p.bu,p.bv]

theorem Frame.zero {a b c : Dual K W} {u v : W}
    (p : Frame a b u v) (h : Planar a b c) {w : W} (ha : a w = 0) (hb : b w = 0) :
    c w = 0 := by
  rw [p.coefficients h]
  simp [ha,hb]

variable [CharZero K]

/-- Two quadratic expressions cannot vanish alternately on every
parameter unless one vanishes identically. We only need the corner
coefficients. -/
theorem quad_corner (a b c d e f : K) (na : a ≠ 0)
    (zero : ∀ t, a + t*b + t^2*c ≠ 0 → d + t*e + t^2*f = 0) : f = 0 := by
  have h (t : K) : (a + t*b + t^2*c) * (d + t*e + t^2*f) = 0 := by
    by_cases z : a + t*b + t^2*c = 0
    · rw [z,zero_mul]
    rw [zero t z,mul_zero]
  have zd : d = 0 := by simpa using zero 0 (by simpa)
  subst d
  have ze : e = 0 := by
    apply (mul_eq_zero.mp (show a*e = 0 from ?_)).resolve_left na
    linear_combination (8*h 1 - 8*h (-1) - h 2 + h (-2))/12
  subst e
  apply (mul_eq_zero.mp (show a*f = 0 from ?_)).resolve_left na
  linear_combination (16*h 1 + 16*h (-1) - h 2 - h (-2))/24

theorem dense (A B : Row K Z W) (r s : W) (y : Z)
    (nz : Minor (A y) (B y) r s ≠ 0) (h : Z → K)
    (degree : ∀ z, ∃ d e, ∀ t : K, h (y+t • z) = d + t*e + t^2*h z)
    (zero : ∀ z, Minor (A z) (B z) r s ≠ 0 → h z = 0) : ∀ z, h z = 0 := by
  intro z
  obtain ⟨d,e,eq⟩ := degree z
  let b := A z r * B y s + A y r * B z s - A z s * B y r - A y s * B z r
  apply quad_corner _ b (Minor (A z) (B z) r s) d e _ nz
  intro t ne
  rw [← eq]
  apply zero
  convert ne using 2
  simp [Minor,b]
  ring

theorem dense_linear (A B : Row K Z W) (r s : W) (y : Z)
    (nz : Minor (A y) (B y) r s ≠ 0) (h : Dual K Z)
    (zero : ∀ z, Minor (A z) (B z) r s ≠ 0 → h z = 0) : h = 0 := by
  have sq := dense A B r s y nz (fun z => h z ^ 2)
    (fun z => ⟨h y ^ 2,2 * h y * h z,fun t => by simp; ring⟩) (by
      intro z n
      simp [zero z n])
  apply LinearMap.ext
  intro z
  exact sq_eq_zero_iff.mp (sq z)

/-- Two complementary row planes, recorded by the two by two pivot
on the kernel of the first plane. -/
def Separate (A B : Row K Z W) (x y : Z) : Prop :=
  ∃ u v r s, Frame (A x) (B x) u v ∧ A x r = 0 ∧ A x s = 0 ∧ B x r = 0 ∧ B x s = 0 ∧
    Minor (A y) (B y) r s ≠ 0

structure Chart (A B : Row K Z W) (x y : Z) (u v r s : W) : Prop where
  fst : Frame (A x) (B x) u v
  snd : Frame (A y) (B y) r s
  ar : A x r = 0
  as' : A x s = 0
  br : B x r = 0
  bs : B x s = 0
  au : A y u = 0
  av : A y v = 0
  bu : B y u = 0
  bv : B y v = 0

omit [CharZero K] in
theorem Separate.chart {A B : Row K Z W} {x y : Z} (h : Separate A B x y) :
    ∃ u v r s, Chart A B x y u v r s := by
  obtain ⟨u,v,k,l,p,ak,al,bk,bl,hkl⟩ := h
  obtain ⟨r,⟨ar,br⟩,s,⟨as',bs⟩,q⟩ := normalize hkl (LinearMap.ker (A x) ⊓ LinearMap.ker (B x))
    ⟨ak,bk⟩ ⟨al,bl⟩
  change A x r = 0 at ar
  change A x s = 0 at as'
  change B x r = 0 at br
  change B x s = 0 at bs
  let erase (w : W) := w - A y w • r - B y w • s
  refine ⟨erase u,erase v,r,s,⟨?_,q,ar,as',br,bs,?_,?_,?_,?_⟩⟩
  · constructor <;> simp [erase,p.au,p.av,p.bu,p.bv,ar,br,as',bs]
  all_goals simp [erase,q.au,q.av,q.bu,q.bv]

end Plane
end Graver.Recipients
