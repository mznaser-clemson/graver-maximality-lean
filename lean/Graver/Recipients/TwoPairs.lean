import Graver.Recipients.Constancy

/-! Two internal pairs together with eight diagonals are unisolvent
for symmetric four-by-four forms on the generic homogeneous columns. -/
noncomputable section
namespace Graver.Recipients
open Spokes Complete Generic Bridge Stack Module Submodule Finset Comparison Twin
open scoped Classical
set_option maxHeartbeats 550000
attribute [local instance] Graver.Midpoint.charZero

variable {n : ℕ} {U : Finset (Fin n)} {e f : Edge n}

theorem two_pairs (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (q : Form n) (sym : ∀ x y, q x y = q y x) (diag : ∀ i ∈ U, q (P i) (P i) = 0)
    (qe : q (P e.val.1) (P e.val.2) = 0) (qf : q (P f.val.1) (P f.val.2) = 0) :
    q = 0 := by
  let R : Finset (Fin n) := {e.val.1,e.val.2,f.val.1,f.val.2}
  have sub : R ⊆ U := insert_subset he.1
    (insert_subset he.2 (insert_subset hf.1 (singleton_subset_iff.mpr hf.2)))
  have small : R.card ≤ 4 := by
    have h := card_insert_le e.val.1 ({e.val.2,f.val.1,f.val.2} : Finset (Fin n))
    have h' := card_insert_le e.val.2 ({f.val.1,f.val.2} : Finset (Fin n))
    have h'' := card_insert_le f.val.1 ({f.val.2} : Finset (Fin n))
    rw [card_singleton] at h''
    unfold R
    omega
  obtain ⟨A,ra,au,four⟩ := exists_subsuperset_card_eq sub small (by omega)
  let g := A.orderIsoOfFin four
  let a : J → Fin n := fun k => (g k).val
  have inj : Function.Injective a := fun _ _ eq => g.injective (Subtype.ext eq)
  have idx (x : Edge n) (s : x.val.1 ∈ R) (t : x.val.2 ∈ R) :
      ∃ i j : J, i < j ∧ a i = x.val.1 ∧ a j = x.val.2 := by
    obtain ⟨i,hi⟩ := g.surjective ⟨_,ra s⟩
    obtain ⟨j,hj⟩ := g.surjective ⟨_,ra t⟩
    refine ⟨i,j,?_,congrArg Subtype.val hi,congrArg Subtype.val hj⟩
    rw [← g.lt_iff_lt,hi,hj]
    exact x.property
  obtain ⟨i,j,ij,ei,ej⟩ := idx e (by simp [R]) (by simp [R])
  obtain ⟨k,l,kl,fk,fl⟩ := idx f (by simp [R]) (by simp [R])
  have neq : (k,l) ≠ (i,j) := by
    intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ne (Subtype.ext (Prod.ext (ei.symm.trans fk) (ej.symm.trans fl)))
  let F := ((freePairs univ).erase (i,j)).erase (k,l)
  have cnt : F.card = 4 := by
    unfold F
    rw [card_erase_of_mem (mem_erase.mpr ⟨neq,by simp [freePairs,kl]⟩),
      card_erase_of_mem (by simp [freePairs,ij]),card_free]
    decide
  let h : ↥F ≃ ↥(U \ A) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,cnt,card_sdiff au,eight,four])
  let b := fun x => (h x).val
  have diff (r : J) (x : F) : a r ≠ b x := fun eq =>
    (mem_sdiff.mp (h x).property).2 (by rw [← show a r = (h x).val from eq]; exact (g r).property)
  have ib : Function.Injective b := fun _ _ eq => h.injective (Subtype.ext eq)
  apply squares_force_zero inj diff ib q sym (fun r => diag _ (au (g r).property))
    (fun x => diag _ (mem_sdiff.mp (h x).property).1)
  intro r u hru out
  by_cases e1 : (r,u) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
    rwa [ei,ej]
  have e2 : (r,u) = (k,l) := by
    by_contra bad
    exact out (mem_erase.mpr ⟨bad,mem_erase.mpr ⟨e1,by simp [freePairs,hru]⟩⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
  rwa [fk,fl]

abbrev TestRange (U : Finset (Fin n)) :=
  (U → FieldAt n) × FieldAt n × FieldAt n × (↥(freePairs univ) → FieldAt n)

def test (U : Finset (Fin n)) (e f : Edge n) (E : Basis J (FieldAt n) (Col n)) :
    Form n →ₗ[FieldAt n] TestRange U where
  toFun q := (fun i => q (P i.val) (P i.val),q (P e.val.1) (P e.val.2),
    q (P f.val.1) (P f.val.2),fun x =>
      q (E x.val.1) (E x.val.2) - q (E x.val.2) (E x.val.1))
  map_add' := by intro q r; ext <;> simp; ring
  map_smul' := by intro t q; ext <;> simp; ring

theorem sym_of_tests (E : Basis J (FieldAt n) (Col n)) (q : Form n)
    (zero : (test U e f E q).2.2.2 = 0) : ∀ u v, q u v = q v u := by
  have upper (i j : J) (lt : i < j) : q (E i) (E j) = q (E j) (E i) :=
    sub_eq_zero.mp (congrFun zero ⟨(i,j),by simp [freePairs,lt]⟩)
  have eq : q = q.flip := by
    apply E.ext
    intro i
    apply E.ext
    intro j
    rcases lt_trichotomy i j with h|rfl|h
    · exact upper _ _ h
    · rfl
    exact (upper _ _ h).symm
  exact fun u v => DFunLike.congr_fun (DFunLike.congr_fun eq u) v

theorem test_bijective (eight : U.card = 8) (he : onSet U e) (hf : onSet U f) (ne : e ≠ f)
    (E : Basis J (FieldAt n) (Col n)) : Function.Bijective (test U e f E) := by
  have inj : Function.Injective (test U e f E) := by
    intro q r eq
    apply sub_eq_zero.mp
    have zero : test U e f E (q-r) = 0 := by
      suffices h : test U e f E (q-r) + test U e f E r = 0 + test U e f E r from add_right_cancel h
      have st : q-r+r = q := by ext i j; simp
      rw [← map_add,st,zero_add,eq]
    apply two_pairs eight he hf ne (q-r)
      (sym_of_tests (U:=U) (e:=e) (f:=f) E (q-r) (congrArg (fun x => x.2.2.2) zero))
    · exact fun i m => congrFun (congrArg Prod.fst zero) ⟨i,m⟩
    · exact congrArg (fun x => x.2.1) zero
    exact congrArg (fun x => x.2.2.1) zero
  refine ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj inj]
  unfold TestRange Form
  rw [Module.finrank_linearMap,dual_dimension,Module.finrank_eq_card_basis E,
    Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,
    Module.finrank_pi,Module.finrank_self,Fintype.card_coe,Fintype.card_coe,eight,card_free]
  decide

end Graver.Recipients
