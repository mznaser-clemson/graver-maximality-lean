import Graver.Witness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Removing an isolated label renames the variables of the rational
function field and discards three zero columns. The two operations
preserve the closure, hence the rank, of every row family. -/

noncomputable section
namespace Graver.Isolated
open Spokes Module Submodule

section ScalarExtension

variable {K L E I J : Type} [Field K] [Field L]

/-- Membership in the span is unchanged under extension of scalars
and insertion of zero coordinates. For descent, project L linearly
onto K and apply the projection to coefficients of the relation. -/
theorem span_transfer (φ : K →+* L) (τ : I → J)
    (u : E → I → K) (w : E → J → L)
    (inside : ∀ e i, w e (τ i) = φ (u e i))
    (outside : ∀ e j, j ∉ Set.range τ → w e j = 0)
    (A : Family E) (e : E) :
    u e ∈ rows K u A ↔ w e ∈ rows L w A := by
  constructor
  · intro h
    have transfer (x : I → K) (hx : x ∈ rows K u A) :
        ∃ y ∈ rows L w A, (∀ i, y (τ i) = φ (x i)) ∧
          (∀ j, j ∉ Set.range τ → y j = 0) := by
      unfold rows at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        exact ⟨w a,subset_span ⟨a,ha,rfl⟩,inside a,outside a⟩
      | zero => exact ⟨0,zero_mem _,by simp,by simp⟩
      | add x z _ _ ih ik =>
        obtain ⟨y,hy,iy,oy⟩ := ih
        obtain ⟨v,hv,iv,ov⟩ := ik
        exact ⟨y+v,add_mem hy hv,by simp [iy,iv],
          fun j hj => by simp [oy j hj,ov j hj]⟩
      | smul a x _ ih =>
        obtain ⟨y,hy,iy,oy⟩ := ih
        exact ⟨φ a • y,smul_mem _ _ hy,by simp [iy],
          fun j hj => by simp [oy j hj]⟩
    obtain ⟨y,hy,iy,oy⟩ := transfer (u e) h
    have eq : w e = y := by
      funext j
      by_cases hj : j ∈ Set.range τ
      · obtain ⟨i,rfl⟩ := hj
        exact (inside e i).trans (iy i).symm
      · exact (outside e j hj).trans (oy j hj).symm
    rw [eq]
    exact hy
  · intro h
    letI : Algebra K L := φ.toAlgebra
    obtain ⟨p,hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr φ.injective)
    have sectionP (a : K) : p (φ a) = a := LinearMap.congr_fun hp a
    have transfer (x : J → L) (hx : x ∈ rows L w A) :
        ∀ a : L, (fun i => p (a*x (τ i))) ∈ rows K u A := by
      unfold rows at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b,hb,rfl⟩ := hx
        intro a
        have eq : (fun i => p (a*w b (τ i))) = p a • u b := by
          funext i
          rw [inside,mul_comm]
          change p (u b i • a) = p a * u b i
          rw [map_smul, smul_eq_mul,mul_comm]
        rw [eq]
        exact smul_mem _ _ (subset_span ⟨b,hb,rfl⟩)
      | zero => simp; exact zero_mem _
      | add x y _ _ ih ik =>
        intro a
        simpa [Pi.add_def,mul_add] using add_mem (ih a) (ik a)
      | smul b x _ ih =>
        intro a
        simpa [mul_assoc] using ih (a*b)
    simpa [inside,sectionP] using transfer (w e) h 1

variable [Fintype I] [Fintype J] [Fintype E]

omit [Fintype E] in
theorem spans_iff (u : E → I → K) (A : Family E) (e : E) :
    (rowRank K u).spans A e ↔ u e ∈ rows K u A := by
  have sub : rows K u A ≤ rows K u (Spokes.add A e) :=
    rows_mono u (fun _ h => Or.inl h)
  constructor
  · intro h
    have eq := Submodule.eq_of_le_of_finrank_eq sub h.symm
    rw [eq]
    exact subset_span ⟨e,Or.inr rfl,rfl⟩
  · intro h
    have eq : rows K u (Spokes.add A e) = rows K u A := by
      refine le_antisymm (span_le.mpr ?_) sub
      rintro _ ⟨b,hb,rfl⟩
      rcases hb with ha|rfl
      · exact subset_span ⟨b,ha,rfl⟩
      · exact h
    change finrank K (rows K u (Spokes.add A e)) = finrank K (rows K u A)
    rw [eq]

theorem rank_from_closure (s t : Spokes.Rank E)
    (h : ∀ S e, s.spans S e ↔ t.spans S e) (A : Family E) : s A = t A := by
  classical
  have aux (B : Finset E) : s (fun e => e ∈ B) = t (fun e => e ∈ B) := by
    induction B using Finset.induction_on with
    | empty =>
      have eq : (fun e => e ∈ (∅ : Finset E)) = nullSet := by funext e; simp [nullSet]
      rw [eq,s.zero,t.zero]
    | @insert e B _ ih =>
      let S : Family E := fun f => f ∈ B
      have eq : (fun f => f ∈ insert e B) = Spokes.add S e := by
        funext f
        simp [Spokes.add,S,or_comm]
      rw [eq]
      change s S = t S at ih
      have hs := s.unit S e
      have ht := t.unit S e
      have h₁ := s.self_le S e
      have h₂ := t.self_le S e
      have p := h S e
      unfold Spokes.Rank.spans at p
      omega
  have eq : A = (fun e => e ∈ Finset.univ.filter A) := by funext e; simp
  rw [eq]
  exact aux _

theorem rank_transfer (φ : K →+* L) (τ : I → J)
    (u : E → I → K) (w : E → J → L)
    (inside : ∀ e i, w e (τ i) = φ (u e i))
    (outside : ∀ e j, j ∉ Set.range τ → w e j = 0)
    (A : Family E) : rowRank K u A = rowRank L w A := by
  apply rank_from_closure
  intro S e
  rw [spans_iff,spans_iff]
  exact span_transfer φ τ u w inside outside S e

end ScalarExtension

section Relabel

variable {n : ℕ} (v : Fin (n+1))

/-- The increasing injection skips the isolated label. -/
def keepSlot (j : Slot n) : Slot (n+1) := (v.succAbove j.1,j.2)

theorem slot_injective : Function.Injective (keepSlot v) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simpa [keepSlot, Fin.succAbove_right_injective.eq_iff] using h

def keepEdge (e : Graver.Edge n) : Graver.Edge (n+1) :=
  ⟨(v.succAbove e.val.1,v.succAbove e.val.2),
    Fin.succAbove_lt_succAbove_iff.mpr e.property⟩

theorem keep_covers {e : Graver.Edge (n+1)} (avoid : ¬ touches e v) :
    ∃ f, keepEdge v f = e := by
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq
    (show e.val.1 ≠ v from fun h => avoid (Or.inl h))
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq
    (show e.val.2 ≠ v from fun h => avoid (Or.inr h))
  have lt : i < j := (Fin.succAbove_lt_succAbove_iff (p := v) (i := i) (j := j)).mp
    (by rw [hi,hj]; exact e.property)
  exact ⟨⟨(i,j),lt⟩,Subtype.ext (Prod.ext hi hj)⟩

/-- Inject the smaller rational function field by renaming its
indeterminates. None of the three indeterminates at v is used. -/
def renameField : FieldAt n →+* FieldAt (n+1) :=
  IsFractionRing.map (j := (MvPolynomial.rename (keepSlot v) :
    Poly n →ₐ[ℚ] Poly (n+1)).toRingHom)
    (MvPolynomial.rename_injective _ (slot_injective v))

theorem rename_pos (a : Fin n) (i : Fin 3) :
    renameField v (pos a i) = pos (v.succAbove a) i := by
  unfold renameField pos IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [keepSlot]

theorem rename_diff (e : Graver.Edge n) (i : Fin 3) :
    renameField v (diff e i) = diff (keepEdge v e) i := by
  simp [diff,rename_pos,keepEdge]

theorem bar_inside (e : Graver.Edge n) (f : Fin 3 → FieldAt n)
    (g : Fin 3 → FieldAt (n+1)) (h : ∀ i, renameField v (f i) = g i) (j : Slot n) :
    bar (keepEdge v e) g (keepSlot v j) = renameField v (bar e f j) := by
  simp only [bar,keepEdge,keepSlot,Fin.succAbove_right_injective.eq_iff]
  split_ifs <;> simp [h]

theorem bar_outside (e : Graver.Edge n) (g : Fin 3 → FieldAt (n+1))
    (j : Slot (n+1)) (outside : j ∉ Set.range (keepSlot v)) :
    bar (keepEdge v e) g j = 0 := by
  have ne (a : Fin n) : j.1 ≠ v.succAbove a := fun h =>
    outside ⟨(a,j.2),Prod.ext h.symm rfl⟩
  simp [bar,keepEdge,ne]

/-- Reindex rows by smaller edges after an isolated label is dropped. -/
theorem reindex (A : Family (Graver.Edge (n+1))) (isolated : ∀ e, A e → ¬ touches e v)
    (f : Graver.Edge (n+1) → Slot (n+1) → FieldAt (n+1)) :
    rowRank (FieldAt (n+1)) f A =
      rowRank (FieldAt (n+1)) (f ∘ keepEdge v) (A ∘ keepEdge v) := by
  have eq : f '' {e | A e} = (f ∘ keepEdge v) '' {e | (A ∘ keepEdge v) e} := by
    ext z
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨a,rfl⟩ := keep_covers v (isolated e he)
      exact ⟨a,he,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨keepEdge v a,ha,rfl⟩
  simp only [rowRank,rows]
  rw [eq]

theorem spatial_delete (A : Family (Graver.Edge (n+1))) (isolated : ∀ e, A e → ¬ touches e v) :
    spatial (n+1) A = spatial n (A ∘ keepEdge v) := by
  unfold spatial
  rw [reindex v A isolated]
  symm
  apply rank_transfer (renameField v) (keepSlot v)
  · intro e j
    exact bar_inside v e _ _ (rename_diff v e) j
  · intro e j hj
    exact bar_outside v e _ j hj

private def dir (e : Graver.Edge n) (k : Fin 3) : FieldAt n :=
  if k = 0 then diff e 0 ^ 2 else if k = 1 then diff e 0 * diff e 1 else diff e 1 ^ 2

theorem cofactor_delete (A : Family (Graver.Edge (n+1))) (isolated : ∀ e, A e → ¬ touches e v) :
    cofactor (n+1) A = cofactor n (A ∘ keepEdge v) := by
  unfold cofactor
  rw [reindex v A isolated]
  symm
  apply rank_transfer (renameField v) (keepSlot v)
  · intro e j
    refine bar_inside v e (dir e) (dir (keepEdge v e)) ?_ j
    intro i
    unfold dir
    split_ifs <;> simp [rename_diff]
  · intro e j hj
    exact bar_outside v e (dir (keepEdge v e)) j hj

end Relabel
end Graver.Isolated

namespace Graver
open Spokes

variable {n : ℕ}

theorem FirstFailure.isolated (h : FirstFailure n) (A : Family (Edge n)) (v : Fin n)
    (free : ∀ e, A e → ¬ touches e v) : spatial n A = cofactor n A := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    rw [Isolated.spatial_delete v A free,Isolated.cofactor_delete v A free]
    exact h.2 n (Nat.lt_succ_self _) _

theorem FirstFailure.lowAgreement (h : FirstFailure n)
    (sr : LowRules (spatial n) touches (listing n))
    (cr : LowRules (cofactor n) touches (listing n)) :
    ∀ A v, valence A v ≤ 4 → spatial n A = cofactor n A :=
  lowDegreeAgreement sr cr (Finset.nodup_toList _) (by simp [listing]) h.isolated

theorem FirstFailure.obtainWitness (h : FirstFailure n)
    (weak : ∀ E, spatial n E ≤ cofactor n E)
    (sr : LowRules (spatial n) touches (listing n))
    (cr : LowRules (cofactor n) touches (listing n)) :
    ∃ B : Family (Edge n), Witness B :=
  witness h weak (h.lowAgreement sr cr)

end Graver

