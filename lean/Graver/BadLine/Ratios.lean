import Graver.BadLine.Triangle
import Graver.BadLine.Determinants

noncomputable section
namespace Graver.BadLine
open Spokes Complete Finset Comparison Midpoint Zero One Submodule CofactorFan
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Family (Graver.Edge n)} {v i j l k c : Fin n} {e f : Graver.Edge n}
    {A : Extra v}

theorem leaf_mem (m : i ∈ leaves G v c) : i ∈ labels G v :=
  mem_insert_of_mem (mem_erase.mp m).2

theorem leaf_ne (m : i ∈ leaves G v c) : i ≠ v :=
  fun h => off_neighbors (h ▸ (mem_erase.mp m).2)

namespace Setup
variable (S : Setup G A c)
include S

theorem fourth (i j k : Fin n) : ∃ l ∈ leaves G v c, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  have num : (leaves G v c).card = 4 := by
    rw [leaves,card_erase_of_mem S.mem,← Fintype.card_coe,← Fintype.card_congr S.scene.fan.label.toEquiv]
    rfl
  by_contra! no
  have le : leaves G v c ⊆ ({i,j,k} : Finset _) := by
    intro l m
    simp only [mem_insert,mem_singleton]
    by_cases h : i = l
    · exact .inl h.symm
    by_cases t : j = l
    · exact .inr (.inl t.symm)
    exact .inr (.inr (no _ m h t).symm)
  have := (card_le_card le).trans card_le_three
  omega

theorem ratio (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (a : i ∈ leaves G v c) (b : j ∈ leaves G v c) (d : k ∈ leaves G v c)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    Related (labels G v) (Q (edge i j)) (Q (edge j k)) := by
  obtain ⟨l,m,il,jl,kl⟩ := S.fourth i j k
  have iv := leaf_ne a
  have jv := leaf_ne b
  have kv := leaf_ne d
  have vl := (leaf_ne m).symm
  have hv := S.triangle Q kill (.inl (rfl : v = v)) a b d ij jk ki iv jv kv
  have hl := S.triangle Q kill (.inr m) a b d ij jk ki il jl kl
  simp only [normRate,← mapH] at hv hl
  have ht (x y z) (mx : x ∈ leaves G v c) (my : y ∈ leaves G v c)
      (mz : z ∈ labels G v) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :=
    goodH (mem_insert_of_mem S.mem) (leaf_mem mx) (leaf_mem my) mz xy
      (mem_erase.mp mx).1 (mem_erase.mp my).1 xz yz
  have mv : v ∈ labels G v := mem_insert_self _ _
  have av := ht i j v a b mv ij iv jv
  have bv := ht j k v b d mv jk jv kv
  have cv := ht k i v d a mv ki kv iv
  have al := ht i j l a b (leaf_mem m) ij il jl
  have bl := ht j k l b d (leaf_mem m) jk jl kl
  have cl := ht k i l d a (leaf_mem m) ki kl il
  have left := goodD cv al cl av ki jk.symm ij vl iv.symm il.symm
  have right := goodD bv cl bl cv jk ij.symm ki vl kv.symm kl.symm
  refine ⟨_,_,(left.mul bv).mul bl,(right.mul av).mul al,?_⟩
  simp only [Δ,map_mul,map_sub]
  exact eliminate _ _ _ _ _ _ _ _ _ av.nz bv.nz cv.nz al.nz bl.nz cl.nz hv hl

theorem step (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (a : i ∈ leaves G v c) (b : j ∈ leaves G v c) (d : k ∈ leaves G v c)
    (ij : i ≠ j) (jk : j ≠ k) :
    Related (labels G v) (Q (edge i j)) (Q (edge j k)) := by
  by_cases ki : k = i
  · subst k
    rw [edge_rev i j,map_neg]
    exact Related.neg _ _
  exact S.ratio Q kill a b d ij jk ki

theorem all (Q : Dual n) (kill : ∀ x ∈ A.system G, Q x = 0)
    (a : onSet (leaves G v c) e) (b : onSet (leaves G v c) f) :
    Related (labels G v) (Q (row true e)) (Q (row true f)) := by
  rw [← edge_eq e,← edge_eq f]
  by_cases eq : e.val.2 = f.val.1
  · rw [eq]
    exact S.step Q kill a.1 b.1 b.2 (eq ▸ e.property.ne) f.property.ne
  exact (S.step Q kill a.1 a.2 b.1 e.property.ne eq).trans
    (S.step Q kill a.2 b.1 b.2 eq f.property.ne)

end Setup
end Graver.BadLine
