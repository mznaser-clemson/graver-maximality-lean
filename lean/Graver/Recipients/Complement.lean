import Graver.Recipients.Pivots

/-! Two complementary row planes determine every linear and quadratic
row in the moving plane. Polarization replaces polynomial division. -/
noncomputable section
namespace Graver.Recipients
open Module Submodule Finset Spatial
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
namespace Plane
variable {K W Z I : Type} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

variable [CharZero K] {A B C : Row K Z W} {Q : Quad K Z W}
    {x y : Z} {u v r s : W}

def Dependent (A B : Row K Z W) (c : Z → Dual K W) : Prop :=
  ∀ x u v, Frame (A x) (B x) u v → Planar (A x) (B x) (c x)

omit [CharZero K] in
theorem Chart.plus (h : Chart A B x y u v r s) : Frame (A (x+y)) (B (x+y)) u v := by
  constructor <;> simp [h.fst.au,h.fst.av,h.fst.bu,h.fst.bv,h.au,h.av,h.bu,h.bv]

omit [CharZero K] in
theorem Chart.minus (h : Chart A B x y u v r s) : Frame (A (x-y)) (B (x-y)) u v := by
  constructor <;> simp [h.fst.au,h.fst.av,h.fst.bu,h.fst.bv,h.au,h.av,h.bu,h.bv]

omit [CharZero K] in
theorem Chart.linear (h : Chart A B x y u v r s) (dep : Dependent A B C)
    (a b : K) (hx : C x = a • A x + b • B x) :
    C y = a • A y + b • B y := by
  obtain ⟨i,j,hy⟩ := dep y r s h.snd
  obtain ⟨k,l,hz⟩ := dep (x+y) u v h.plus
  rw [map_add,hx,hy,map_add,map_add] at hz
  have eu := DFunLike.congr_fun hz u
  have ev := DFunLike.congr_fun hz v
  have er := DFunLike.congr_fun hz r
  have es := DFunLike.congr_fun hz s
  simp [h.fst.au,h.fst.av,h.fst.bu,h.fst.bv,h.snd.au,h.snd.av,h.snd.bu,h.snd.bv,
    h.au,h.av,h.bu,h.bv,h.ar,h.as',h.br,h.bs] at eu ev er es
  rw [hy,eu,ev,er,es]

theorem linear (h : Separate A B x y) (dep : Dependent A B C) : ∃ a b : K, C = a • A + b • B := by
  obtain ⟨u,v,r,s,f,ar,as',br,bs,nz⟩ := h
  obtain ⟨a,b,hx⟩ := dep x u v f
  refine ⟨a,b,?_⟩
  ext z w
  let L : Row K Z W := C - (a • A + b • B)
  have zro : L.flip w = 0 := by
    apply dense_linear A B r s y nz
    intro t n
    obtain ⟨u',v',r',s',chart⟩ := Separate.chart (A:=A) (B:=B) (x:=x) (y:=t)
      ⟨u,v,r,s,f,ar,as',br,bs,n⟩
    simp [L,chart.linear dep a b hx]
  exact sub_eq_zero.mp (DFunLike.congr_fun zro z)

theorem Chart.polarize (h : Chart A B x y u v r s)
    (dep : Dependent A B (fun z => Q z z)) (sym : ∀ z t, Q z t = Q t z)
    {a b c d : K} (hx : Q x x = a • A x + b • B x) (hy : Q y y = c • A y + d • B y) :
    ∀ w, 2*Q x y w = a*A y w + b*B y w + c*A x w + d*B x w := by
  obtain ⟨j,k,hp⟩ := dep (x+y) u v h.plus
  obtain ⟨l,m,hn⟩ := dep (x-y) u v h.minus
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,sym y x,hx,hy] at hp hn
  have e (w) : (j+l-2*a)*A x w + (k+m-2*b)*B x w +
      (j-l-2*c)*A y w + (k-m-2*d)*B y w = 0 := by
    have ep := DFunLike.congr_fun hp w
    have en := DFunLike.congr_fun hn w
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ep en
    linear_combination -ep - en
  have eu := e u
  have ev := e v
  have er := e r
  have es := e s
  simp [h.fst.au,h.fst.av,h.fst.bu,h.fst.bv,h.snd.au,h.snd.av,h.snd.bu,h.snd.bv,
    h.au,h.av,h.bu,h.bv,h.ar,h.as',h.br,h.bs] at eu ev er es
  intro w
  have ep := DFunLike.congr_fun hp w
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ep
  linear_combination ep + ((A x w + A y w)*(eu+er) + (B x w + B y w)*(ev+es))/2

def residual (A B : Row K Z W) (Q : Quad K Z W) (x : Z) (a b : K) : Row K Z W :=
  (2 : K) • Q x - a • A - b • B

theorem exact_polar (h : Separate A B x y)
    (dep : Dependent A B (fun z => Q z z)) (sym : ∀ z t, Q z t = Q t z)
    {a b : K} (hx : Q x x = a • A x + b • B x)
    {p q : W} (f : Frame (A x) (B x) p q) :
    Q y y = residual A B Q x a b y p • A y + residual A B Q x a b y q • B y := by
  obtain ⟨u,v,r,s,chart⟩ := h.chart
  obtain ⟨c,d,hy⟩ := dep y r s chart.snd
  have e (w) : residual A B Q x a b y w = c*A x w + d*B x w := by
    simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination chart.polarize dep sym hx hy w
  dsimp only at hy
  rw [hy,e,e]
  simp [f.au,f.av,f.bu,f.bv]

theorem quadratic (h : Separate A B x y)
    (dep : Dependent A B (fun z => Q z z)) (sym : ∀ z t, Q z t = Q t z) :
    ∃ l m : Dual K Z, ∀ z t w, Q z t w =
      l z * A t w + m z * B t w + l t * A z w + m t * B z w := by
  obtain ⟨u,v,r,s,f,ar,as',br,bs,nz⟩ := h
  obtain ⟨a,b,hx⟩ := dep x u v f
  let R := residual A B Q x a b
  let L := R.flip u
  let M := R.flip v
  have eq (w : W) : ∀ z, Q z z w - (L z * A z w + M z * B z w) = 0 := by
    apply dense A B r s y nz
    · intro z
      refine ⟨Q y y w - (L y * A y w + M y * B y w),
        Q y z w + Q z y w - (L y * A z w + L z * A y w + M y * B z w + M z * B y w),?_⟩
      intro t
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    intro z n
    have sep : Separate A B x z := ⟨u,v,r,s,f,ar,as',br,bs,n⟩
    have act := exact_polar sep dep sym hx f
    exact sub_eq_zero.mpr (DFunLike.congr_fun act w)
  refine ⟨(2:K)⁻¹ • L,(2:K)⁻¹ • M,fun z t w => ?_⟩
  have e := eq w (z+t)
  simp only [map_add,LinearMap.add_apply,sym t z] at e
  simp only [LinearMap.smul_apply,smul_eq_mul]
  linear_combination (e - eq w z - eq w t)/2

end Plane
end Graver.Recipients
