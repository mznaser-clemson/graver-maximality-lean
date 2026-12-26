import Graver.Mixed.Pivot

/-! # A plane of old coefficients on the retained part of the flat -/
noncomputable section
namespace Graver.Mixed
open Spokes Complete Finset Module Stack Bridge Generic Spatial Sharing Distribution
open scoped Classical
attribute [local instance] Midpoint.charZero
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

abbrev Modes (n : ℕ) := Fin 2 → FieldAt n
abbrev Coeff (n : ℕ) := Rate (FieldAt n) (Modes n)
abbrev std (n : ℕ) := Pi.basisFun (FieldAt n) (Fin 2)

variable {n : ℕ} {B : Family (Graver.Edge (n+1))} {c v x : Fin (n+1)}

def retainedFlat (B : Family (Graver.Edge n)) (x c v : Fin n) :=
  without (Sharing.close x (L B x c v)) v

structure Series (B : Family (Graver.Edge (n+1))) (v : Fin (n+1)) (F : Family (Graver.Edge (n+1))) where
  u : Velocity (n+1)
  hu : u ∈ velocities B
  nu : u ∉ velocities (allEdges (Graver.Edge (n+1)))
  t : FieldAt (n+1)
  R : Fin (n+1) → Fin (n+1) → Coeff (n+1)
  val : ∀ i j, R i j (std _ 0 + t • std _ 1) = -pairRate i j u
  prev : ∀ S, incl (onSet S) F → ∀ i ∈ S, ∀ j ∈ S, ∀ k,
    R i j (std _ k) ∈ Set.range (Isolated.renameField v)

theorem makeSeries (h : FirstFailure (n+1)) (w : Witness B)
    (low : valence B c = 5) (vc : v ∈ neighbors B c) (out : x ∉ neighbors B c)
    (two : loss B x c v = 2)
    (eq : spatial _ (retainedFlat B x c v) = spatial _ (Hplus B x c v)) :
    Nonempty (Series B v (retainedFlat B x c v)) := by
  let S := (neighbors B c).erase v
  let H := doubleDelete B x v
  let F := retainedFlat B x c v
  let r := spatial (n+1)
  have sub := erase_subset v (neighbors B c)
  obtain ⟨e,he,miss⟩ := no_four h w sub (by rw [card_erase_of_mem vc,card_neighbors,low])
  have no : ¬ r.spans B e :=
    fun ok => miss ((retained_one w low (pair_old ⟨sub he.1,sub he.2⟩)).mp ok)
  have gain : r (Hplus B x c v) = r H + 2 := by
    change r (Hplus B x c v) - r H = 2 at two
    omega
  have le := r.unit H e
  obtain ⟨f,mf,hf⟩ := r.augment (listing _) (by simp [listing])
    (show r (add H e) < r (Hplus B x c v) by omega)
  have fn : ¬ r.spans (add H e) f := by unfold Spokes.Rank.spans; omega
  let A := add (add H e) f
  have ih : incl (Hplus B x c v) F := by
    unfold F retainedFlat
    rw [← delL]
    exact fun a m => ⟨sub_close (fun g z => Sharing.old out g (smaller g z)) _ m.1,m.2⟩
  have inc : incl A F := by
    rintro _ ((a|rfl)|rfl)
    · exact ih _ (.inl a)
    · exact ih _ (.inr he)
    exact ih _ mf
  have same : r A = r F := by
    have gt : ¬r.spans H e := fun hz => no (r.spans_mono (fun _ g => g.1.1) hz)
    have lo := r.self_le H e
    have hi := r.mono inc
    unfold Spokes.Rank.spans at gt
    change r F = r (Hplus B x c v) at eq
    change r A = r (add H e) + 1 at hf
    omega
  obtain ⟨u,hu,ue⟩ := separate no
  obtain ⟨y,hy,yf⟩ := separate fn
  have ye : y (loadRow e) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hy _ (Submodule.subset_span ⟨e,.inr rfl,rfl⟩)
  let t := u (loadRow f)
  let X := u - t • y
  let Z : Fin 2 → Velocity (n+1) := ![X,y]
  let R (i j : Fin (n+1)) := (std (n+1)).constr (FieldAt (n+1))
    (fun k => -pairRate i j (Z k))
  have val (i j : Fin (n+1)) (k : Fin 2) : R i j (std _ k) = -pairRate i j (Z k) :=
    Basis.constr_basis _ _ _ _
  have nu : u ∉ velocities (allEdges (Graver.Edge (n+1))) := by
    intro bad
    have bad' : u (loadRow e) = 0 := (Submodule.mem_dualAnnihilator _).mp bad _
      (Submodule.subset_span ⟨e,trivial,rfl⟩)
    exact one_ne_zero (ue.symm.trans bad')
  refine ⟨⟨u,hu,nu,t,R,?_,?_⟩⟩
  · intro i j
    rw [map_add,map_smul,val,val,smul_eq_mul]
    change -pairRate i j (u - t • y) + t * -pairRate i j y = _
    simp only [pairRate,component,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      ← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have prev (k : Fin 2) (a) (ha : A a) : Z k (loadRow a) ∈ Set.range (Isolated.renameField v) := by
    rcases ha with (g|rfl)|rfl
    · have p : u (loadRow a) = 0 := (Submodule.mem_dualAnnihilator _).mp hu _
        (Submodule.subset_span ⟨a,g.1.1,rfl⟩)
      have q : y (loadRow a) = 0 := (Submodule.mem_dualAnnihilator _).mp hy _
        (Submodule.subset_span ⟨a,.inl g,rfl⟩)
      exact ⟨0,by fin_cases k <;> simp [Z,X,p,q]⟩
    · fin_cases k
      · exact ⟨1,by simp [Z,X,ue,ye]⟩
      exact ⟨0,by simp [Z,ye]⟩
    fin_cases k
    · exact ⟨0,by simp [Z,X,yf,t]⟩
    exact ⟨1,by simp [Z,yf]⟩
  intro D sub i hi j hj k
  have off : incl F (oldPairs v) := fun _ h => away.mpr h.2
  have aux (i j : Fin (n+1)) (hi : i ∈ D) (hj : j ∈ D) (lt : i < j) :
      -pairRate i j (Z k) ∈ Set.range (Isolated.renameField v) := by
    let g : Graver.Edge (n+1) := ⟨(i,j),lt⟩
    have mem : F g := sub g ⟨hi,hj⟩
    have sp := (in_close (off _ mem) inc same mem).2
    obtain ⟨a,ha⟩ := old_eval v A (fun g h => off _ (inc g h)) _ (prev k) g (off _ mem)
      ((Isolated.spans_iff (Zero.row false) _ _).mp sp)
    exact ⟨-a,by rw [map_neg,ha,← pair_value]⟩
  rw [val]
  rcases lt_trichotomy i j with lt|e|gt
  · exact aux i j hi hj lt
  · exact ⟨0,by simp [pairRate,e]⟩
  rw [exchange]
  exact aux j i hj hi gt

end Graver.Mixed
