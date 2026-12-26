import Graver.Mixed.Series
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution Isolated
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {B F : Family (Graver.Edge (n+1))} {c w v : Fin (n+1)}

abbrev Lin (n : ℕ) := Col n →ₗ[FieldAt n] Coeff n
abbrev Quad (n : ℕ) := Col n →ₗ[FieldAt n] Lin n
def Series.dir (s : Series B v F) : Modes (n+1) := std _ 0 + s.t • std _ 1

def TetraAt (E : Basis J (FieldAt n) (Col n)) := ∀ a : Fin n, P a = lift E (bary (pos a))

theorem oldP {E : Basis J (FieldAt (n+1)) (Col (n+1))} (hE : TetraAt E)
    {a : Fin (n+1)} (av : a ≠ v) :
    ∃ r : J → FieldAt n, P a = lift E (renameField v ∘ r) := by
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq av
  have e : renameField v ∘ bary (pos s) = bary (pos a) := by
    funext i
    cases i using Fin.cases <;> simp [bary,rename_pos,hs]
  exact ⟨bary (pos s),by rw [e,hE a]⟩

theorem old_basis {E : Basis J (FieldAt (n+1)) (Col (n+1))} (hE : TetraAt E)
    {S : Finset (Fin (n+1))} (hs : S.card = 4) (off : v ∉ S) :
    ∃ (b : J → Fin (n+1)) (A : Basis J (FieldAt (n+1)) (Col (n+1)))
      (r : J → J → FieldAt n), (∀ i, b i ∈ S) ∧ (∀ i, A i = P (b i)) ∧
      (∀ i, E i = lift A (renameField v ∘ r i)) := by
  obtain ⟨b,_,lists,hb,_⟩ := align S S hs hs
  obtain ⟨A,hA⟩ := anchorBasis lists
  choose x hx using fun i => oldP (v:=v) (a:=b i) hE (fun e => off (e ▸ hb i))
  obtain ⟨r,hr⟩ := rebase (renameField v) E A x (fun i => (hA i).trans (hx i))
  exact ⟨b,A,r,hb,hA,hr⟩

theorem linear_lift (s : Series B v F) {E : Basis J (FieldAt (n+1)) (Col (n+1))}
    (hE : TetraAt E) {S : Finset (Fin (n+1))}
    (hs : S.card = 4) (off : v ∉ S) (sub : incl (onSet S) F)
    (hw : w ∈ S) (y : Aug (n+1)) (hy : ∀ i ∈ S, P i y = -pairRate i w s.u) :
    ∃ D : Lin (n+1), OldD (renameField v) D E (std _) ∧ ∀ z, D z s.dir = z y := by
  obtain ⟨b,A,r,hb,hA,hr⟩ := old_basis hE hs off
  let D : Lin (n+1) := A.constr (FieldAt (n+1)) (fun i => s.R (b i) w)
  have eq (i) : D (A i) = s.R (b i) w := Basis.constr_basis _ _ _ _
  refine ⟨D,rebaseD _ _ _ A _ r hr ?_,?_⟩
  · intro k
    choose g hg using fun i => s.prev S sub _ (hb i) _ hw k
    exact ⟨g,fun i => by rw [eq,hg]⟩
  have atDir : D.flip s.dir = Module.Dual.eval (FieldAt (n+1)) (Generic.V (n+1)) y := by
    apply A.ext
    intro i
    change D (A i) s.dir = A i y
    rw [eq,hA,hy _ (hb i)]
    exact s.val _ _
  exact fun z => LinearMap.congr_fun atDir z

theorem old_D {E : Basis J (FieldAt (n+1)) (Col (n+1))} (hE : TetraAt E)
    {D : Lin (n+1)} (hd : OldD (renameField v) D E (std _))
    {i : Fin (n+1)} (hi : i ≠ v) (k : Fin 2) :
    D (P i) (std _ k) ∈ Set.range (renameField v) := by
  obtain ⟨r,hr⟩ := oldP hE hi
  obtain ⟨a,ha⟩ := hd k
  refine ⟨∑ j, r j * a j,?_⟩
  rw [hr]
  simp only [lift,Function.comp_apply,map_sum,map_mul,ha,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem avoid {E : Basis J (FieldAt (n+1)) (Col (n+1))} (hE : TetraAt E)
    {D : Lin (n+1)} (hd : OldD (renameField v) D E (std _))
    {S : Finset (Fin (n+1))} (hs : S.card = 4) (off : v ∉ S)
    (nonzero : D ≠ 0) : D (P v) ≠ 0 := by
  intro eq
  apply nonzero
  apply LinearMap.ext
  intro z
  apply (std _).ext
  intro k
  obtain ⟨y,hy⟩ := (Module.evalEquiv (FieldAt (n+1)) (Generic.V (n+1))).surjective (D.flip (std _ k))
  have eval (x : Col (n+1)) : x y = D x (std _ k) := DFunLike.congr_fun hy x
  have zero := old_zero v S hs off y (by rw [eval,eq,LinearMap.zero_apply])
    (fun i hi => by rw [eval]; exact old_D hE hd (fun e => off (e ▸ hi)) k)
  exact (eval z).symm.trans (zero z)

theorem direction {E : Basis J (FieldAt (n+1)) (Col (n+1))} (hE : TetraAt E)
    {D : Lin (n+1)} (hd : OldD (renameField v) D E (std _))
    {S : Finset (Fin (n+1))} (hs : S.card = 4) (off : v ∉ S)
    (s : Series B v F) (kill : D (P v) s.dir = 0)
    (nz : ∃ z, D z s.dir ≠ 0) : s.t ∉ Set.range (renameField v) := by
  rintro ⟨a,ha⟩
  obtain ⟨y,hy⟩ := (Module.evalEquiv (FieldAt (n+1)) (Generic.V (n+1))).surjective (D.flip s.dir)
  have eval (x : Col (n+1)) : x y = D x s.dir := DFunLike.congr_fun hy x
  have zero := old_zero v S hs off y ((eval _).trans kill) (by
    intro i hi
    have prev := old_D hE hd (i:=i) (fun e => off (e ▸ hi))
    obtain ⟨b,hb⟩ := prev 0
    obtain ⟨d,hd⟩ := prev 1
    exact ⟨b+a*d,by rw [map_add,map_mul,ha,hb,hd,eval,Series.dir,map_add,map_smul,smul_eq_mul]⟩)
  obtain ⟨z,n⟩ := nz
  exact n ((eval z).symm.trans (zero z))

theorem cancel_old (s : Series B v F) (ht : s.t ∉ Set.range (renameField v))
    (r : Coeff (n+1)) (prev : ∀ k, r (std _ k) ∈ Set.range (renameField v))
    (kill : r s.dir = 0) : r = 0 := by
  rw [Series.dir,map_add,map_smul,smul_eq_mul] at kill
  have hz : r (std _ 1) = 0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := prev 0
    obtain ⟨b,hb⟩ := prev 1
    apply ht
    refine ⟨-a/b,?_⟩
    rw [map_div₀,map_neg,ha,hb,div_eq_iff ne]
    linear_combination -kill
  rw [hz,mul_zero,add_zero] at kill
  apply (std _).ext
  intro k
  fin_cases k
  · exact kill
  exact hz

end Graver.Mixed
