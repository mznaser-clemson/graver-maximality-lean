import Std

/-! Numerical consequences of the geometric arguments of §§3, 7 and 8.
The measured ranks and dimensions refer to the graphs indicated in the
declarations. Statements about realizations are explicit premises. -/

namespace Graver.Spokes.Shared

/-- The graph remaining after deleting an entire twin group has
2t degrees of freedom modulo rigid motions. The restriction to the
five-set injects these motions into a space of dimension nine. -/
theorem twin_size {n t bars remVerts remRank dim : Nat}
    (basis : bars + 6 = 3*n) (verts : remVerts + t = n)
    (independent : remRank + 5*t = bars)
    (nullity : remRank + 6 + dim = 3*remVerts)
    (injects : dim ≤ 9) : dim = 2*t ∧ t ≤ 4 := by omega

/-- Change in the sum of the squared twin-group sizes. Both groups
are represented even when one disappears after replacement. -/
theorem twin_score (u v : Nat) (hv : 1 ≤ v) :
    (u+1)*(u+1) + (v-1)*(v-1) + 2*v = u*u + v*v + 2*u + 2 := by
  cases v with
  | zero => omega
  | succ v =>
    simp only [Nat.succ_sub_one, Nat.mul_succ, Nat.succ_mul]
    omega

/-- Lexicographic optimality excludes gain two if the geometric
replacement exists. The two scores count all type A lows and the
sum of squares of their group sizes. -/
theorem twin_gain {u v g count rest : Nat} (h : v ≤ u) (hv : 1 ≤ v)
    (motion : 0 < g) (dimension : g ≤ 2)
    (witness : Nat → Nat → Prop)
    (opt : ∀ a b, witness a b → a < count ∨
      a = count ∧ b ≤ rest + u*u + v*v)
    (replacement : g = 2 → ∃ a b, witness a b ∧ count ≤ a ∧
      (a = count → rest + (u+1)*(u+1) + (v-1)*(v-1) ≤ b)) :
    g = 1 := by
  by_cases e : g = 2
  · obtain ⟨a,b,w,ha,hb⟩ := replacement e
    have best := opt a b w
    have eq : a = count := by omega
    specialize hb eq
    have score := twin_score u v hv
    omega
  · omega

/-- H = G-x-v, L = G-x + K(B_c), F = cl(L). Subscript "del"
means removal of v. The closure can introduce extra rows avoiding v. -/
structure Mixed (d : Nat) where
  H : Nat
  Gx : Nat
  L : Nat
  F : Nat
  delL : Nat
  delF : Nat
  h : Nat
  independent : Gx + 1 = H + d
  gain : L = Gx + 1
  closure : F = L
  contained : delL ≤ delF
  addition : delL = H + h
  deletion : delF + 6 ≤ F

theorem mixed_loss {d : Nat} (m : Mixed d) :
    6 ≤ m.F - m.delF ∧ m.F - m.delF ≤ m.L - m.delL ∧
    m.L - m.delL + m.h = d := by
  cases m
  simp only
  omega

theorem mixed_degree {d : Nat} (m : Mixed d) (variation : 2 ≤ m.h) :
    8 ≤ d ∧ (d = 8 → m.h = 2 ∧ m.delF = m.delL ∧ m.L = m.delL + 6) := by
  cases m
  simp only at variation ⊢
  omega

/-- The marks describe the incident bars of L at v. "excluded"
marks bars to the other counted lows after x and c are set aside.
"used" marks the nonzero coefficients of a single stress. -/
structure Incident where
  excluded : Bool
  used : Bool

def excludedCount (bars : List Incident) : Nat := (bars.filter Incident.excluded).length
def stressCount (bars : List Incident) : Nat := (bars.filter Incident.used).length

theorem support_count (bars : List Incident)
    (zero : ∀ b ∈ bars, b.excluded = true → b.used = false) :
    excludedCount bars + stressCount bars ≤ bars.length := by
  induction bars with
  | nil => simp [excludedCount, stressCount]
  | cons b bs ih =>
    specialize ih (fun j hj => zero j (List.mem_cons_of_mem _ hj))
    have hz := zero b (by simp)
    unfold excludedCount stressCount at *
    cases e : b.excluded <;> cases s : b.used <;>
      simp [e,s] at hz ⊢ <;> omega

theorem mixed_eight {m t : Nat} (r : Mixed 8) (variation : 2 ≤ r.h)
    (bars : List Incident) (degree : bars.length = 7)
    (counted : excludedCount bars + 2 = m + t)
    (zero : ∀ b ∈ bars, b.excluded = true → b.used = false)
    (stress : r.L - r.delL < bars.length → 0 < stressCount bars)
    (equilibrium : 0 < stressCount bars → 4 ≤ stressCount bars) :
    m + t ≤ 5 := by
  obtain ⟨_,_,loss⟩ := (mixed_degree r variation).2 rfl
  have size := equilibrium (stress (by omega))
  have support := support_count bars zero
  omega

/-- Number of coefficients of a quadratic after projecting out t columns. -/
def capacity (t : Nat) : Nat := (4-t)*(5-t)/2

/-- The common kernel sits inside the projected quadrics through all
remaining labels. Here k denotes its dimension. -/
theorem kernel_bound {k t : Nat} (overlap : t ≤ 4)
    (generic : k ≤ capacity t - (9 - 2*t)) :
    k ≤ 1 ∧ (0 < t → k = 0) := by
  have e : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [capacity] at generic <;> omega

/-- Rank-one alternative in Lemma 8.2. If the common row line alternative
held, it would vanish on a three-dimensional space. In the other case
d is the rank of the map to four-vectors. -/
theorem kernel_alternative {k t d : Nat} (overlap : t ≤ 4)
    (generic : k ≤ capacity t - (9 - 2*t))
    (rankOne : 3 ≤ k ∨ k + d = 4) :
    k + d = 4 ∧ 3 ≤ d ∧ (0 < t → d = 4) := by
  have ke := kernel_bound overlap generic
  omega

/-- After factoring M, q denotes the rank of w ↦ Q_w, m is the number of
active labels. At d = 4, common labels are inactive and singular.
For one common label, ker Q injects into the annihilator of the active
columns. The generic point count also applies to d = 3 when t = 0. -/
theorem activity {k t d q m : Nat} (overlap : t ≤ 4)
    (generic : k ≤ capacity t - (9 - 2*t))
    (rankOne : 3 ≤ k ∨ k + d = 4)
    (quadrics : 3 ≤ q)
    (inactive : d = 4 → t + m ≤ 5)
    (points : t = 0 ∨ d = 4 → q ≤ capacity t - ((4-t) + (5-t-m)))
    (annihilator : t = 1 → d = 4 → 4 - q ≤ 4 - m) :
    t = 0 ∧ 2 ≤ m ∧ (d = 3 ∨ d = 4) := by
  have ranks := kernel_alternative overlap generic rankOne
  specialize points (by omega)
  have e : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [capacity] at points <;>
    simp at annihilator <;> omega

/-- Constancy of the normalized list at rank four. -/
theorem constant_line {a b : Nat} (p : Prop)
    (old : a = 6) (extension : b + 4 ≤ a + 3)
    (disjoint : ¬p → 3 + 3 ≤ b) : p := by
  apply Classical.byContradiction
  intro h
  specialize disjoint h
  omega

end Graver.Spokes.Shared
