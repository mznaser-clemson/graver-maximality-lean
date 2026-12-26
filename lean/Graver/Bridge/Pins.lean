import Graver.Bridge.Real

/-! Pin a clique and the unused labels. The pinned complete graph
has full row span by an explicit specialization on three pins. -/
noncomputable section
namespace Graver.Placement
open Spokes One Zero Module Submodule Finset Complete
open scoped Classical

variable {n : ℕ} {K : Type} [Field K] {U X : Finset (Fin n)}

def pins (K : Type) [Field K] (U X : Finset (Fin n)) : Submodule K (Slot n → K) :=
  span K ((fun j => Pi.single j 1) '' {j : Slot n | j.1 ∉ U ∨ j.1 ∈ X})

def dist (p : Slot n → K) (A : Family (Edge n)) := rows K (testRow false p) A

def pinnedRow {R : Type} [CommRing R] (p : Slot n → R) :
    Slot n ⊕ Edge n → Slot n → R :=
  Sum.elim (fun j => Pi.single j 1) (testRow false p)

def systemRows (U X : Finset (Fin n)) (A : Family (Edge n)) :
    Family (Slot n ⊕ Edge n) :=
  Sum.elim (fun j => j.1 ∉ U ∨ j.1 ∈ X) A

theorem row_span (p : Slot n → K) (A : Family (Edge n)) :
    rows K (pinnedRow p) (systemRows U X A) = pins K U X ⊔ dist p A := by
  unfold pins dist rows
  rw [← Submodule.span_union]
  congr 1
  ext y
  constructor
  · rintro ⟨j,h,rfl⟩
    cases j with
    | inl j => exact .inl ⟨j,h,rfl⟩
    | inr j => exact .inr ⟨j,h,rfl⟩
  · rintro (⟨j,h,rfl⟩|⟨j,h,rfl⟩)
    · exact ⟨.inl j,h,rfl⟩
    · exact ⟨.inr j,h,rfl⟩

theorem single_pin {v : Fin n} (hv : v ∉ U ∨ v ∈ X) (j : Fin 3) :
    Pi.single (v,j) (1 : K) ∈ pins K U X := subset_span ⟨(v,j),hv,rfl⟩

theorem pin_sample (sub : X ⊆ U) (big : 3 ≤ X.card) :
    ∃ p : Slot n → FieldAt n, pins (FieldAt n) U X ⊔ dist p (onSet U) = ⊤ := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card ↥X by simpa using big)
  let b : Fin 3 → Fin n := fun i => (a i).val
  have inj : Function.Injective b := fun _ _ h => a.injective (Subtype.ext h)
  have hx (i) : b i ∈ X := (a i).property
  let p : Slot n → FieldAt n := fun s => if s.1 = b s.2 then -1 else 0
  refine ⟨p,top_unique ?_⟩
  let L := pins (FieldAt n) U X ⊔ dist p (onSet U)
  have single (v : Fin n) (j : Fin 3) : Pi.single (v,j) (1 : FieldAt n) ∈ L := by
    by_cases hp : v ∉ U ∨ v ∈ X
    · exact mem_sup_left (single_pin hp j)
    push_neg at hp
    have ne (t) : v ≠ b t := fun eq => hp.2 (eq.symm ▸ hx t)
    have adj : adjacent touches (onSet U) v (b j) := by
      refine ⟨ne j,?_⟩
      rcases lt_or_gt_of_ne (ne j) with lt|gt
      · exact ⟨⟨(v,b j),lt⟩,⟨hp.1,sub (hx j)⟩,.inl rfl,.inr rfl⟩
      · exact ⟨⟨(b j,v),gt⟩,⟨sub (hx j),hp.1⟩,.inr rfl,.inl rfl⟩
    have h : direct v (b j) (spoke false p v (b j)) ∈ L :=
      mem_sup_right (incident false p adj)
    have eq : direct v (b j) (spoke false p v (b j)) =
        Pi.single (v,j) 1 - Pi.single (b j,j) 1 := by
      funext s
      obtain ⟨w,t⟩ := s
      simp only [direct,spoke,direction,p,ne,if_false,inj.eq_iff,Pi.sub_apply,
        Pi.single_apply,Prod.mk.injEq]
      have := ne j
      by_cases hj : j = t
      · subst t
        by_cases hw : w = v
        · subst w; simp [this]
        · by_cases hb : w = b j <;> simp [hw,hb,Ne.symm this]
      · simp [hj,Ne.symm hj]
    rw [eq] at h
    have a' : Pi.single (b j,j) (1 : FieldAt n) ∈ L := mem_sup_left (single_pin (.inr (hx j)) j)
    simpa using add_mem h a'
  intro y _
  have e : (∑ s : Slot n, y s • (Pi.single s 1 : Slot n → FieldAt n)) = y := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact Submodule.sum_mem L fun s _ => L.smul_mem _ (single _ _)


variable [Algebra ℚ K] {p : Slot n → K}

theorem pin_full (gen : AlgebraicIndependent ℚ p) (sub : X ⊆ U) (big : 3 ≤ X.card) :
    pins K U X ⊔ dist p (onSet U) = ⊤ := by
  obtain ⟨q,hq⟩ := pin_sample sub big
  let ψ := (MvPolynomial.aeval p : Poly n →ₐ[ℚ] K).toRingHom
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ (FieldAt n)) q
  let x : Slot n → Poly n := MvPolynomial.X
  have h := generic_bound (pinnedRow x) φ ψ (show Function.Injective ψ from gen)
    (systemRows U X (onSet U))
  have eval {L : Type} [Field L] (f : Poly n →+* L) :
      (fun e i => f (pinnedRow x e i)) = pinnedRow (f ∘ x) := by
    funext e i
    cases e with
    | inl j => simp [pinnedRow,Pi.single_apply]
    | inr e => exact eval_row f false x e i
  have idq : φ ∘ x = q := funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
  have idp : ψ ∘ x = p := by ext; simp [ψ,x]
  rw [eval,eval,idq,idp] at h
  change finrank (FieldAt n) (rows _ _ _) ≤ finrank K (rows _ _ _) at h
  rw [row_span,row_span,hq,finrank_top,finrank_pi] at h
  exact eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [finrank_pi]; exact h))

theorem pin_upper (K : Type) [Field K] (sub : X ⊆ U) :
    finrank K (pins K U X) ≤ 3 * (n - (U.card - X.card)) := by
  let T := ((U \ X)ᶜ ×ˢ (univ : Finset (Fin 3)))
  have h : pins K U X = span K (↑(T.image (fun j => (Pi.single j 1 : Slot n → K))) :
      Set (Slot n → K)) := by
    unfold pins
    rw [Finset.coe_image]
    congr 2
    ext j
    simp [T,imp_iff_not_or]
  rw [h]
  refine (finrank_span_le_card _).trans ?_
  simp only [Finset.toFinset_coe]
  apply card_image_le.trans
  unfold T
  rw [card_product,card_compl,card_sdiff sub,
    card_univ,Fintype.card_fin,Fintype.card_fin,mul_comm]

end Graver.Placement
