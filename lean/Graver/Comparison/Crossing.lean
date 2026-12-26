import Graver.Comparison.Table

/-! # Specializing the apex to the intersection of two disjoint lines -/

noncomputable section
namespace Graver.Comparison.Crossing
open Midpoint Matrix MvPolynomial
variable {n : ℕ}

section Geometry
variable {R : Type} [CommRing R]
abbrev V (R : Type) := Fin 3 → R

def det (x y : V R) := x 0 * y 1 - x 1 * y 0
def den (a b c d : V R) := det (b - a) (d - c)
def t (a _b c d : V R) := det (c - a) (d - c)
def u (a b c _d : V R) := det (c - a) (b - a)

def tail (a b c d e : V R) : V R :=
  den a b c d • (a - e) + t a b c d • (b - a)

def axes (a b c d e : V R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![square (a - b),square (c - d),square (tail a b c d e)]

def check (a b c d e : V R) : R :=
  den a b c d * t a b c d * (den a b c d - t a b c d) *
    u a b c d * (den a b c d - u a b c d) * (axes a b c d e).det

theorem map_check {L : Type} [CommRing L] (f : R →+* L) (a b c d e : V R) :
    f (check a b c d e) = check (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) (f ∘ e) := by
  have h : f.mapMatrix (axes a b c d e) =
      axes (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) (f ∘ e) := by
    ext i j
    change f (axes a b c d e i j) = _
    fin_cases i <;> fin_cases j <;>
      simp [axes,square,tail,den,t,det,show (2:Fin 3) ≠ 0 by decide,
        show (2:Fin 3) ≠ 1 by decide]
  simp only [check,map_mul,map_sub, RingHom.map_det,h]
  simp [den,t,u,det]

end Geometry

def sample (a b c d : Fin n) (s : Slot n) : ℚ :=
  if s.1 = a then ![-1,0,0] s.2 else
  if s.1 = b then ![1,0,0] s.2 else
  if s.1 = c then ![0,-1,0] s.2 else
  if s.1 = d then ![0,1,0] s.2 else 1

theorem regular (a b c d e : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    check (pos a) (pos b) (pos c) (pos d) (pos e) ≠ 0 := by
  let P := fun i : Fin n => fun j : Fin 3 => (X (i,j) : Poly n)
  let f := algebraMap (Poly n) (FieldAt n)
  let g := eval (sample a b c d)
  intro hz
  have heq : check (P a) (P b) (P c) (P d) (P e) = 0 := by
    apply IsFractionRing.injective (Poly n) (FieldAt n)
    rw [map_check,map_zero]
    exact hz
  have he := congrArg g heq
  rw [map_check,map_zero] at he
  have ha : g ∘ P a = ![-1,0,0] := by funext i;simp [g,P,sample]
  have hb : g ∘ P b = ![1,0,0] := by funext i;simp [g,P,sample,ab.symm]
  have hc : g ∘ P c = ![0,-1,0] := by funext i;simp [g,P,sample,ac.symm,bc.symm]
  have hd : g ∘ P d = ![0,1,0] := by funext i;simp [g,P,sample,ad.symm,bd.symm,cd.symm]
  have hj : g ∘ P e = ![1,1,1] := by
    funext i
    fin_cases i <;> simp [g,P,sample,ae.symm,be.symm,ce.symm,de.symm]
  rw [ha,hb,hc,hd,hj] at he
  norm_num [check,axes,Matrix.det_fin_three,square,tail,den,t,u,det,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] at he

  change (16:ℚ) = 0 at he
  norm_num at he

section Field
variable {K : Type} [Field K]

theorem scale {x y : V K} (r : K) (h₀ : x 0 = r * y 0) (h₁ : x 1 = r * y 1) :
    square x = (r ^ 2) • square y := by
  funext i
  simp only [square,Pi.smul_apply,smul_eq_mul,h₀,h₁]
  split_ifs <;> ring

def Parallel (q a b : V K) : Prop :=
  (∃ r : K, r ≠ 0 ∧ square (q - a) = r • square (a - b)) ∧
  (∃ r : K, r ≠ 0 ∧ square (q - b) = r • square (a - b))

theorem parallel_of_line (q a b : V K) (r D : K) (hr : r ≠ 0) (hD : D ≠ 0)
    (hs : D - r ≠ 0) (h : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      D * (q i - a i) = r * (b i - a i)) : Parallel q a b := by
  have left (i) (hi : i = 0 ∨ i = 1) : (q - a) i = (-r / D) * (a - b) i := by
    simp only [Pi.sub_apply]
    field_simp
    linear_combination h i hi
  have right (i) (hi : i = 0 ∨ i = 1) : (q - b) i = ((D - r) / D) * (a - b) i := by
    simp only [Pi.sub_apply]
    field_simp
    linear_combination h i hi
  exact ⟨⟨_,pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hr) hD),
    scale _ (left 0 (.inl rfl)) (left 1 (.inr rfl))⟩,
    ⟨_,pow_ne_zero _ (div_ne_zero hs hD),scale _ (right 0 (.inl rfl)) (right 1 (.inr rfl))⟩⟩

theorem intersection {a b c d e : V K} (h : check a b c d e ≠ 0) :
    ∃ q : V K, Parallel q a b ∧ Parallel q c d ∧
      (∃ r : K, square (tail a b c d e) = r • square (q - e)) ∧
      LinearIndependent K (axes a b c d e).row := by
  simp only [check, ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨⟨⟨⟨⟨hD,ht⟩,hst⟩,hu⟩,hsu⟩,hi⟩ := h
  let D := den a b c d
  let q := fun i => a i + (t a b c d / D) * (b i - a i)
  have line (i : Fin 3) : D * (q i - a i) = t a b c d * (b i - a i) := by
    have hd : D ≠ 0 := hD
    unfold q
    field_simp
    ring
  refine ⟨q,parallel_of_line q a b _ _ ht hD hst (fun i _ => line i),
    parallel_of_line q c d _ _ hu hD hsu ?_,?_,?_⟩
  · intro i h
    have l := line i
    change D * _ = _
    rw [show q i - c i = q i - a i + (a i - c i) by ring,mul_add,l]
    rcases h with rfl|rfl <;>
      simp only [D,den,t,u,det,Pi.sub_apply] <;> ring
  · have eq : tail a b c d e = D • (q - e) := by
      funext i
      change D * (a i - e i) + _ = D * (q i - e i)
      rw [show q i - e i = q i - a i + (a i - e i) by ring,mul_add,line]
      exact add_comm _ _
    rw [eq]
    exact ⟨_,scale D rfl rfl⟩
  · rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact hi

end Field

end Graver.Comparison.Crossing
