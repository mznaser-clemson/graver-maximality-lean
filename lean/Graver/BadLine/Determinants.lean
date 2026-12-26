import Graver.BadLine.Related

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

variable {T : Finset (Fin n)}

def H (c i j v : Fin n) := B i j c * B i j v
def Δ (c v l i j k : Fin n) := H c i j v * H c j k l - H c i j l * H c j k v

theorem mapH (c i j v : Fin n) :
    embed n (H c i j v) = bracket i j c * bracket i j v := by
  rw [H,map_mul,mapB,mapB]

theorem goodH (mc : c ∈ T) (a : i ∈ T) (b : j ∈ T) (m : v ∈ T)
    (ij : i ≠ j) (ic : i ≠ c) (jc : j ≠ c) (iv : i ≠ v) (jv : j ≠ v) : Good T (H c i j v) :=
  ⟨(localB a b mc).mul (localB a b m),by rw [mapH]; exact mul_ne_zero (bracket_ne ij ic jc) (bracket_ne ij iv jv)⟩

theorem plucker (i j k v l : Fin n) :
    bracket i j v * bracket j k l - bracket i j l * bracket j k v =
      bracket i j k * bracket v l j := by
  simp only [bracket,area]
  ring

theorem goodD (a : Good T (H c i j v)) (b : Good T (H c j k l))
    (d : Good T (H c i j l)) (r : Good T (H c j k v))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (vl : v ≠ l) (vj : v ≠ j) (lj : l ≠ j) :
    Good T (Δ c v l i j k) := by
  refine ⟨(a.fixed.mul b.fixed).sub (d.fixed.mul r.fixed),?_⟩
  have x := a.nz
  have y := b.nz
  rw [mapH] at x y
  have eq : embed n (Δ c v l i j k) =
      (bracket i j c * bracket j k c) * (bracket i j k * bracket v l j) := by
    simp only [Δ,map_sub,map_mul,mapH,← plucker i j k v l]
    ring
  rw [eq]
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul x) (left_ne_zero_of_mul y))
    (mul_ne_zero (bracket_ne ij ik jk) (bracket_ne vl vj lj))

theorem eliminate {K : Type} [Field K] (x y z a b c d e f : K)
    (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0) (ne : e ≠ 0) (nf : f ≠ 0)
    (u : x/a + y/b + z/c = 0) (w : x/d + y/e + z/f = 0) :
    x * ((c*d - f*a)*b*e) = y * ((b*f - e*c)*a*d) := by
  field_simp at u w
  linear_combination d * e * u - a * b * w

end Graver.BadLine
