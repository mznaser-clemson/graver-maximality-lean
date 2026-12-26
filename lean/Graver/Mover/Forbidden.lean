import Graver.Mover.Patch
import Graver.Comparison.Fan
/-! # The forbidden pivot image with two spare vertices -/
noncomputable section
namespace Graver.Mover
open Matrix Spokes Isolated Bridge Finset Module Complete
open scoped Classical

variable {n : ℕ} {A : Family (Edge n)} {T S : Finset (Fin n)}
    {i k l v a b : Fin n} {s : FieldAt n} {w : Loads n} {e : Edge n}

def Image (A : Family (Edge n)) (T : Finset (Fin n)) (v l : Fin n)
    (s : FieldAt n) := ∀ x y : Vec (FieldAt n),
    (∃ w ∈ Full A T, vel w v = x ∧ vel w l = y) ↔
      x = s • y ∧ rel v l ⬝ᵥ y = 0

def Small (A : Family (Edge n)) (T : Finset (Fin n)) (v l : Fin n) :=
  ∃ s : FieldAt n, s ≠ 0 ∧ Image A T v l s

theorem missing (hw : w ∈ Full A T) (nz : loadRow e ⬝ᵥ w ≠ 0) :
    spatial n A < spatial n (Spokes.add A e) := by
  refine ((spatial n).self_le _ _).lt_of_ne ?_
  intro eq
  have mem : loadRow e ∈ bars A := (Isolated.spans_iff _ _ _).mp eq.symm
  exact nz ((Submodule.mem_dualAnnihilator _).mp (full_iff.mp hw).1 _ mem)

theorem mem_test (ne : v ≠ a) (h : v ∈ T) (ha : a ∈ T) :
    ∃ e, onSet T e ∧ touches e v ∧ touches e a := by
  obtain ⟨e,hv,ht⟩ := edge_pair ne
  exact ⟨e,endpoints (p:=fun i => i ∈ T) ne hv ht h ha,hv,ht⟩

theorem two_rates (vl : v ≠ l) (al : a ≠ l) (bl : b ≠ l)
    (av : a ≠ v) (bv : b ≠ v) (ab : a ≠ b) (r t : FieldAt n) :
    ∃ y, rel v l ⬝ᵥ y = 0 ∧ rel l a ⬝ᵥ y = r ∧ rel l b ⬝ᵥ y = t := by
  let q : Option (Fin 3) → Fin n := fun i => Option.elim i l ![v,a,b]
  have inj : Function.Injective q := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => simp
      | some j => fin_cases j <;> simp [q,vl.symm,al.symm,bl.symm]
    | some i =>
      cases j with
      | none => fin_cases i <;> simp [q,vl,al,bl]
      | some j =>
        fin_cases i <;> fin_cases j <;> simp [q,av,bv,ab,av.symm,bv.symm,ab.symm]
  have onto := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (difference_det q inj)))
  obtain ⟨y,hy⟩ := onto ![0,r,t]
  refine ⟨y,?_,congrFun hy 1,congrFun hy 2⟩
  have h : rel l v ⬝ᵥ y = 0 := congrFun hy 0
  rw [rel,← neg_sub,neg_dotProduct,neg_eq_zero] at h
  exact h

structure Smaller (A : Family (Edge n)) (T : Finset (Fin n)) (i k v l : Fin n) (s : FieldAt n) : Prop where
  spare : i ≠ k
  first : incl A (oldPairs i)
  second : incl A (oldPairs k)
  cl : incl (onSet T) A
  count : T.card = 3
  vl : v ≠ l
  inside : i ∉ insert v (insert l T)
  awayK : k ∉ insert v (insert l T)
  vt : v ∉ T
  lt : l ∉ T
  nz : s ≠ 0
  image : Image A T v l s

namespace Smaller
variable (P : Smaller A T i k v l s)
include P

theorem sample (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) (r t : FieldAt n) :
    ∃ w ∈ Full A T, test w l a = r ∧ test w l b = t ∧ test w v a = s*r := by
  obtain ⟨y,hy,h₁,h₂⟩ := two_rates P.vl (fun e => P.lt (e ▸ ha)) (fun e => P.lt (e ▸ hb))
    (fun e => P.vt (e ▸ ha)) (fun e => P.vt (e ▸ hb)) ne r t
  obtain ⟨w,hw,hv,hl⟩ := (P.image (s • y) y).mpr ⟨rfl,hy⟩
  have pin := (full_iff.mp hw).2
  refine ⟨w,hw,by rw [test,hl,pin a ha,sub_zero,h₁],by rw [test,hl,pin b hb,sub_zero,h₂],?_⟩
  rw [test,hv,pin a ha,sub_zero,dotProduct_smul,smul_eq_mul]
  rw [rel,sub_dotProduct] at h₁ hy ⊢
  rw [sub_eq_zero.mp hy,h₁]


theorem gain :
    spatial n A + 2 ≤ spatial n (join A (onSet (insert v (insert l T)))) := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < T.card by rw [P.count];decide)
  let U := insert v (insert l T)
  have ml : l ∈ U := by simp [U]
  have la : l ≠ a := fun e => P.lt (e.symm ▸ ha)
  have lb : l ≠ b := fun e => P.lt (e.symm ▸ hb)
  obtain ⟨e,he,h₁,h₂⟩ := mem_test la ml (by simp [U,ha])
  obtain ⟨f,hf,g₁,g₂⟩ := mem_test lb ml (by simp [U,hb])
  obtain ⟨u,hu,hp,_⟩ := P.sample ha hb ne 1 0
  obtain ⟨w,hw,heq,hq,_⟩ := P.sample ha hb ne 0 1
  rw [test_eval u la h₁ h₂] at hp
  rw [test_eval w la h₁ h₂] at heq
  rw [test_eval w lb g₁ g₂] at hq
  have wa : w ∈ Full (Spokes.add A e) T := by
    apply pinned_iff.mpr
    refine ⟨(pinned_iff.mp hw).1,?_⟩
    rintro r (m|rfl)
    · exact (pinned_iff.mp hw).2 _ m
    exact heq
  have lt := missing hu (e:=e) (by rw [hp];exact one_ne_zero)
  have gt := missing wa (e:=f) (by rw [hq];exact one_ne_zero)
  have le := (spatial n).mono (show incl (Spokes.add (Spokes.add A e) f) (join A (onSet U)) from by
    rintro r ((m|rfl)|rfl)
    · exact .inl m
    · exact .inr he
    exact .inr hf)
  exact le_trans (by omega) le

theorem quartet (sub : S ⊆ insert v (insert l T)) (four : S.card = 4) :
    ∃ e, onSet S e ∧ ¬ (spatial n).spans A e := by
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ S, a ∈ T := by
    by_contra! h
    have le := card_le_card (show S ⊆ ({v,l} : Finset (Fin n)) from by
      intro a ma
      have e := sub ma
      simp [h a ma] at e
      simpa using e)
    simp [four,P.vl] at le
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=T) (by rw [P.count];decide) a
  obtain ⟨u,hu,la,_,va⟩ := P.sample ha' hb ba.symm 1 0
  by_cases ml : l ∈ S
  · have ne : l ≠ a := fun e => P.lt (e.symm ▸ ha')
    obtain ⟨e,he,h₁,h₂⟩ := mem_test ne ml ha
    rw [test_eval u ne h₁ h₂] at la
    exact ⟨e,he,(missing hu (e:=e) (by rw [la];exact one_ne_zero)).ne.symm⟩
  have mv : v ∈ S := by
    by_contra h
    have le := card_le_card (show S ⊆ T from by
      intro a ma
      have e := sub ma
      have av : a ≠ v := fun r => h (r ▸ ma)
      have al : a ≠ l := fun r => ml (r ▸ ma)
      simpa [av,al] using e)
    rw [P.count,four] at le
    omega
  have ne : v ≠ a := fun e => P.vt (e.symm ▸ ha')
  obtain ⟨e,he,h₁,h₂⟩ := mem_test ne mv ha
  rw [test_eval u ne h₁ h₂,mul_one] at va
  exact ⟨e,he,(missing hu (e:=e) (by rw [va];exact P.nz)).ne.symm⟩


theorem four : spatial n (patch A k (insert v (insert l T))) ≤ spatial n A + 4 := by
  let E := patch A k (insert v (insert l T))
  let D := patch A k (insert l T)
  have kT : k ∉ T := fun m => P.awayK (by simp [m])
  have kl : k ≠ l := fun t => P.awayK (by simp [t])
  have kv : k ≠ v := fun t => P.awayK (by simp [t])
  have le : Full D T ≤ Full E T := by
    intro w hw
    obtain ⟨h,bar⟩ := patch_iff.mp hw
    let r := (equivFinOfCardEq P.count).symm
    let p : Option (Fin 3) → Fin n := fun q => Option.elim q k (fun j => (r j).val)
    have inj : Function.Injective p := by
      rintro (_|a) (_|b) eq
      · rfl
      · exact (kT ((show (r b).val = k from eq.symm) ▸ (r b).property)).elim
      · exact (kT ((show (r a).val = k from eq) ▸ (r a).property)).elim
      exact congrArg some (r.injective (Subtype.ext eq))
    have fix : vel w k = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (difference_det p inj)))
      rw [mulVec_zero]
      funext j
      have eq := bar (r j).val (mem_insert_of_mem (r j).property)
      rw [test,(full_iff.mp h).2 _ (r j).property,sub_zero] at eq
      exact eq
    apply patch_iff.mpr
    refine ⟨h,fun b mb => ?_⟩
    rcases mem_insert.mp mb with rfl|m
    · have q := bar l (mem_insert_self _ _)
      obtain ⟨z,y⟩ := (P.image _ _).mp ⟨w,h,rfl,rfl⟩
      rw [test,fix,zero_sub,dotProduct_neg,neg_eq_zero,rel,sub_dotProduct] at q
      rw [rel,sub_dotProduct] at y
      rw [test,fix,z,zero_sub,dotProduct_neg,dotProduct_smul,rel,sub_dotProduct,
        sub_eq_zero.mp q,sub_eq_zero.mp y,sub_self,smul_zero,neg_zero]
    exact bar _ m
  have val : valence D k = 4 := by
    rw [← card_neighbors,show D = patch A k (insert l T) from rfl,patch_neighbors P.second (by simp [kT,kl]),
      card_insert_of_not_mem P.lt,P.count]
  have old : without D k = A := patch_deletes P.second
  have m := extend_size (spatial n) (without D k) (B:=D) (fun _ h => h.1)
  have r := partition D k
  rw [old] at m r
  have size : 3 ≤ T.card := P.count.ge
  have a := pin_count (A:=D) size (fun e he => .inl (P.cl _ he))
  have b := pin_count (A:=E) size (fun e he => .inl (P.cl _ he))
  have d := Submodule.finrank_mono le
  change spatial n E ≤ _
  omega

theorem no_image (ext : Comparison.XandV) (h : FirstFailure n) : False := by
  let U := insert v (insert l T)
  let E := patch A k U
  have del : without E k = A := patch_deletes P.second
  have neigh : neighbors E k = U := patch_neighbors P.second P.awayK
  have count : valence E k = 5 := by
    rw [← card_neighbors,neigh]
    simp [U,P.vl,P.vt,P.lt,P.count]
  have iso := h.isolated A i (fun e he => away.mp (P.first e he))
  have agree := h.isolated E i (fun e he => away.mp
    (patch_old P.first P.spare.symm P.inside e he))
  have high := P.four
  change spatial n E ≤ _ at high
  have bound : cofactor n E = cofactor n A + 5 := by
    rw [← del]
    apply Comparison.five_gain ext count
    · rw [filled,neigh,del,← iso,← h.isolated _ i (by
        rintro e (he|he)
        · exact away.mp (P.first e he)
        exact fun m => P.inside (Complete.inside he m))]
      exact P.gain
    rw [neigh,del]
    intro S sub card
    obtain ⟨e,he,miss⟩ := P.quartet sub card
    refine ⟨e,he,?_⟩
    unfold Spokes.Rank.spans at miss ⊢
    rw [← iso,← h.isolated _ i (by
      rintro f (hf|rfl)
      · exact away.mp (P.first f hf)
      exact fun m => P.inside (sub (Complete.inside he m)))]
    exact miss
  omega

end Smaller
end Graver.Mover
