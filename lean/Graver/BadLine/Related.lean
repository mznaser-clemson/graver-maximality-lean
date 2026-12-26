import Graver.BadLine.Setup

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

variable {T : Finset (Fin n)}
abbrev embed (n : ℕ) := algebraMap (Poly n) (FieldAt n)

def Local (T : Finset (Fin n)) (p : Poly n) : Prop :=
  ∀ u ∉ T, ∀ z, MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) (Crossing.draw u z) p = embed n p

structure Good (T : Finset (Fin n)) (p : Poly n) : Prop where
  fixed : Local T p
  nz : embed n p ≠ 0

variable {a b : Poly n}
theorem Local.sub (h : Local T a) (g : Local T b) : Local T (a-b) := by
  intro u m z
  rw [map_sub,h u m z,g u m z,map_sub]

theorem Local.mul (h : Local T a) (g : Local T b) : Local T (a*b) := by
  intro u m z
  rw [map_mul,h u m z,g u m z,map_mul]

theorem Good.mul (h : Good T a) (g : Good T b) : Good T (a*b) :=
  ⟨h.fixed.mul g.fixed,by rw [map_mul];exact mul_ne_zero h.nz g.nz⟩

theorem unit (T : Finset (Fin n)) : Good T 1 := ⟨by intro u _ z; simp,by simp⟩

def B (i j c : Fin n) : Poly n :=
  let X : Slot n → Poly n := MvPolynomial.X
  (X (i,0) - X (c,0)) * (X (j,1) - X (c,1)) -
    (X (i,1) - X (c,1)) * (X (j,0) - X (c,0))

theorem mapB (i j c : Fin n) : embed n (B i j c) = bracket i j c := by
  simp only [B,map_sub,map_mul]
  rfl

theorem localB (a : i ∈ T) (b : j ∈ T) (m : c ∈ T) : Local T (B i j c) := by
  intro u hu z
  have ni : i ≠ u := fun h => hu (h ▸ a)
  have nj : j ≠ u := fun h => hu (h ▸ b)
  have nc : c ≠ u := fun h => hu (h ▸ m)
  rw [mapB]
  simp [B,MvPolynomial.eval₂Hom_X',Crossing.draw,ni,nj,nc,bracket,area]

def Related (T : Finset (Fin n)) (x y : FieldAt n) :=
  ∃ a b : Poly n, Good T a ∧ Good T b ∧ x * embed n a = y * embed n b

variable {x y z : FieldAt n}
theorem Related.refl (T : Finset (Fin n)) (x : FieldAt n) : Related T x x :=
  ⟨1,1,unit T,unit T,rfl⟩

theorem Related.symm (h : Related T x y) : Related T y x := by
  obtain ⟨a,b,u,w,r⟩ := h
  exact ⟨b,a,w,u,r.symm⟩

theorem Related.trans (h : Related T x y) (g : Related T y z) : Related T x z := by
  obtain ⟨a,b,u,w,r⟩ := h
  obtain ⟨c,d,s,t,p⟩ := g
  refine ⟨a*c,b*d,u.mul s,w.mul t,?_⟩
  rw [map_mul,map_mul,← mul_assoc,r,mul_right_comm,p]
  ring

theorem Related.neg (x : FieldAt n) (T : Finset (Fin n)) : Related T x (-x) := by
  refine ⟨-1,1,⟨?_,?_⟩,unit T,?_⟩ <;> simp [Local]

end Graver.BadLine
