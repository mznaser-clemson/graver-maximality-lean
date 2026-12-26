import Graver.Mover.Force
import Graver.Distribution.Result
/-! # A single pivot forces degree seven at each mover -/
noncomputable section
namespace Graver.Mover
open Matrix Spokes Isolated Bridge Finset Module Complete
open scoped Classical

variable {n : ℕ} {A : Family (Edge n)} {T : Finset (Fin n)}
    {i k l : Fin n} {s : FieldAt n}

theorem swap_image (im : Image A T k l s) (ns : s ≠ 0) : Image A T l k s⁻¹ := by
  intro x y
  constructor
  · rintro ⟨w,hw,hl,hk⟩
    obtain ⟨rfl,hy⟩ := (im _ _).mp ⟨w,hw,hk,hl⟩
    refine ⟨(inv_smul_smul₀ ns _).symm,?_⟩
    rw [rel,← neg_sub,neg_dotProduct,dotProduct_smul]
    rw [rel] at hy
    rw [hy,smul_zero,neg_zero]
  rintro ⟨rfl,hy⟩
  have hz : rel k l ⬝ᵥ (s⁻¹ • y) = 0 := by
    rw [rel,← neg_sub,neg_dotProduct,dotProduct_smul]
    rw [rel] at hy
    rw [hy,smul_zero,neg_zero]
  obtain ⟨w,hw,hk,hl⟩ := (im y _).mpr ⟨(smul_inv_smul₀ ns _).symm,hz⟩
  exact ⟨w,hw,hl,hk⟩

theorem swap_site (H : Site A T i k l s) (im : Image A T k l s) (ns : s ≠ 0) :
    Site A T i l k s⁻¹ := by
  refine ⟨H.li,H.ki,H.lk.symm,H.old,H.clique,?_,H.size,H.two,?_⟩
  · intro b hb
    exact (Stack.rest_iff _).mpr ⟨((Stack.rest_iff _).mp (H.inside hb)).1,
      fun t => (im.unpinned H.lk.symm ns).2 (t ▸ hb)⟩
  intro y hy
  obtain ⟨w,hw,hl,hk⟩ := (swap_image im ns _ _).mpr ⟨rfl,hy⟩
  obtain ⟨h,pin⟩ := full_iff.mp hw
  exact ⟨_,h,fun v hv => (vel_eq _ _).trans (pin _ hv),(vel_eq _ _).trans hl,(vel_eq _ _).trans hk⟩

theorem pivot_image (h : FirstFailure n) (w : Witness A) (low : valence A i = 5)
    {q : Chart A i} {k l : Label A i} (pv : PivotData q k l) :
    ∃ s, s ≠ 0 ∧ Site (W A i) (anchors k l) i k.val l.val s ∧
      Image (W A i) (anchors k l) k.val l.val s ∧ (anchors k l).card = 3 := by
  obtain ⟨s,ns,H,rep⟩ := site_of_pivot h w low pv
  refine ⟨s,ns,H,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨u,hu,hk,hl⟩
      obtain ⟨valid,pin⟩ := full_iff.mp hu
      unfold velocities at valid
      rw [bars_W] at valid
      apply (rep _ _).mp
      refine ⟨_,valid,?_,(vel_eq _ _).trans hk,(vel_eq _ _).trans hl⟩
      intro a ak al
      have mem : a.val ∈ anchors k l := mem_erase.mpr
        ⟨fun t => al (Subtype.ext t),mem_erase.mpr ⟨fun t => ak (Subtype.ext t),a.property⟩⟩
      have eq := (vel_eq u a.val).trans (pin _ mem)
      funext j
      cases j with
      | none =>
        change -(∑ m, pos a.val m * component (functional n u) a.val m) = 0
        simp [eq]
      | some j => exact congrFun eq j
    rintro ⟨rfl,hy⟩
    obtain ⟨u,hu,pin,hk,hl⟩ := H.covers y hy
    exact ⟨(functional n).symm u,full_iff.mpr ⟨by simp [hu],pin⟩,hk,hl⟩
  have mem := mem_erase.mpr ⟨H.lk,l.property⟩
  rw [anchors,card_erase_of_mem mem,card_erase_of_mem k.property,card_neighbors,low]

theorem both (ext : Comparison.XandV) (h : FirstFailure n) (w : Witness A) (low : valence A i = 5)
    {q : Chart A i} {k l : Label A i} (pv : PivotData q k l) :
    ∀ v ∈ ({k.val,l.val} : Finset (Fin n)),
      spatial n (without (W A i) v) + 6 ≤ spatial n (W A i) ∧ 7 ≤ valence A v := by
  obtain ⟨s,ns,H,im,size⟩ := pivot_image h w low pv
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · have b := loss_six ext h H size im ns
    have cap := loss_le_degree k
    exact ⟨b,by omega⟩
  have b := loss_six ext h (swap_site H im ns) size (swap_image im ns) (inv_ne_zero ns)
  have cap := loss_le_degree l
  exact ⟨b,by omega⟩

theorem selected_single (ext : Comparison.XandV) : Distribution.Single := by
  intro n h A best M choose i v mem
  obtain ⟨low,pv⟩ := Distribution.pivot_at (choose i) mem
  have s := choose i
  rw [Distribution.Selected,if_pos ⟨low,pv⟩] at s
  obtain ⟨q,k,l,p,_,e⟩ := s
  rw [e] at mem
  exact (both ext h best.1 low p v mem).2

end Graver.Mover
