import Graver.Anchor.Lock
noncomputable section
namespace Graver.Anchor
open Spokes Complete Finset Module Bridge Mover Matrix Isolated Stack Twin Distribution
open scoped Classical
variable {n : ℕ} {B : Family (Edge n)} {S R T : Finset (Fin n)} {a b j k l z : Fin n}
  {s : FieldAt n}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

namespace Lock
variable (L : Lock B b k)
theorem trial (h : FirstFailure n) (w : Witness B) (lo : Lows B S) (mb : b ∈ S)
    (ap : Apart B S) {d : Row n} (zero : Kills (Full (W B b) L.tri) d) :
    ∃ u ∈ Full (pad B S L.tri) L.tri,
      leg b L.l.val u ≠ 0 ∧ omegaRow k L.l.val b L.s u = 0 ∧ d u = 0 := by
  have H := L.site
  obtain ⟨im,_⟩ := site_image h w (lo _ mb) L.pv H
  obtain ⟨xl,m⟩ := mem_erase.mp L.hx
  have bx : b ≠ L.x.val := fun eq => ap b mb b mb (by have t := L.x.property; rw [← eq] at t; exact t)
  obtain ⟨y,perp,r,_⟩ := two_rates H.lk.symm H.li.symm xl H.ki.symm
    (mem_erase.mp m).1 bx 1 0
  obtain ⟨u,hu,hk,hl⟩ := (im (L.s • y) y).mpr ⟨rfl,perp⟩
  have vel0 := (full_iff.mp hu).1
  rw [velocities,bars_W] at vel0
  have ok : u ∈ Full (pad B S L.tri) L.tri := full_iff.mpr
    ⟨by rw [padded w lo (L.disj mb ap) H.clique]; exact vel_anti (strip_sub mb) vel0,
      (full_iff.mp hu).2⟩
  refine ⟨u,ok,?_,?_,zero _ hu⟩
  · change rel b L.l.val ⬝ᵥ vel u L.l.val ≠ 0
    rw [hl,rel,← neg_sub,neg_dotProduct]
    exact neg_ne_zero.mpr (ne_of_eq_of_ne r one_ne_zero)
  change rel b k ⬝ᵥ vel u k - L.s * (rel b L.l.val ⬝ᵥ vel u L.l.val) = 0
  rw [hk,hl,dotProduct_smul,smul_eq_mul]
  rw [rel,sub_dotProduct] at perp
  rw [rel,rel,sub_dotProduct,sub_dotProduct,sub_eq_zero.mp perp,sub_self]

theorem cover (i) (m : i ∈ neighbors B b) : i ∈ L.tri ∨ i = k ∨ i = L.l.val := by
  by_cases e : i = k
  · exact .inr (.inl e)
  by_cases f : i = L.l.val
  · exact .inr (.inr f)
  exact .inl (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,m⟩⟩)
end Lock
end Graver.Anchor
