import Graver.PairBase.Rates
/-! # Upgrading coverage to the forbidden image on a pinned two-space -/
noncomputable section
namespace Graver.PairBase
open Spokes Complete Finset Module Bridge Mover Isolated Stack Several Sharing
open Twin (edge_rate vel_anti vel_iff)
open scoped Classical

variable {n : ℕ} {B D : Family (Edge n)} {i b v m : Fin n}
    {q : Chart B i} {k l : Label B i} {s : FieldAt n}
    {T : Finset (Fin n)} {u : Loads n}
set_option maxHeartbeats 700000


theorem plane_coordinates (ne : v ≠ m) (a : Fin 2 → FieldAt n) :
    ∃ y, rel v m ⬝ᵥ y = 0 ∧ y 0 = a 0 ∧ y 1 = a 1 := by
  let x := rel v m
  have nz : x 2 ≠ 0 := sub_ne_zero.mpr (pos_ne ne 2)
  refine ⟨![a 0,a 1,-(x 0 * a 0 + x 1 * a 1) / x 2],?_,rfl,rfl⟩
  change x ⬝ᵥ _ = 0
  simp [dotProduct,Fin.sum_univ_three,mul_div_cancel₀ _ nz]
  ring

theorem cut_two (edge : incl D (completeRest i b))
    (dim : finrank (FieldAt n) ↥(pinsAt (remain i b) T D) ≤ 2)
    (vm : v ≠ m) (hv : v ∈ remain i b) (hm : m ∈ remain i b)
    (onPlane : ∀ y, rel v m ⬝ᵥ y = 0 →
      ∃ u ∈ Full D T, vel u v = s • y ∧ vel u m = y) :
    Image D T v m s := by
  let V := pinsAt (remain i b) T D
  have small {w : Loads n} (hw : w ∈ Full D T) :
      ∃ u : V, vel u.val v = vel w v ∧ vel u.val m = vel w m := by
    have old : incl D (oldPairs i) := fun e he => away.mpr (fun t =>
      ((rest_iff _).mp (inside (edge e he) t)).1 rfl)
    have strip : without D b = D := by
      funext e
      exact propext ⟨And.left,fun he => ⟨he,away.mp (restOld _ (edge e he))⟩⟩
    obtain ⟨d,hd,g⟩ := trim (k:=b) (i:=i) (T:=T) old (full_iff.mp hw).1
      (fun z mem => (vel_eq _ _).trans ((full_iff.mp hw).2 _ mem))
    rw [kept,strip] at hd
    exact ⟨⟨d,hd⟩,(funext (g v hv)).trans (vel_eq _ _),(funext (g m hm)).trans (vel_eq _ _)⟩
  let p : V →ₗ[FieldAt n] (Fin 2 → FieldAt n) :=
    LinearMap.pi fun j => (LinearMap.proj (m,j.castSucc)).comp V.subtype
  have proj (w : V) (a : Fin 2 → FieldAt n) (t₀ : vel w.val m 0 = a 0)
      (t₁ : vel w.val m 1 = a 1) : p w = a := by
    funext j
    fin_cases j
    · exact t₀
    exact t₁
  have onto : Function.Surjective p := by
    intro a
    obtain ⟨y,hy,ha,hb⟩ := plane_coordinates vm a
    obtain ⟨u,hu,_,um⟩ := onPlane y hy
    obtain ⟨w,_,wm⟩ := small hu
    refine ⟨w,proj _ _ ?_ ?_⟩ <;> rw [wm,um] <;> assumption
  have rank := LinearMap.finrank_range_le p
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,Fintype.card_fin] at rank
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=p) (by rw [finrank_pi,Fintype.card_fin]; exact le_antisymm dim rank)).mpr onto
  intro x z
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨d,dv,dm⟩ := small hw
    obtain ⟨y,hy,ha,hb⟩ := plane_coordinates vm (p d)
    obtain ⟨u,hu,uv,um⟩ := onPlane y hy
    obtain ⟨r,rv,rm⟩ := small hu
    have eq : r = d := inj (proj _ _ (by rw [rm,um,ha]) (by rw [rm,um,hb]))
    rw [← dv,← dm,← eq,rv,rm,uv,um]
    exact ⟨rfl,hy⟩
  rintro ⟨rfl,h⟩
  exact onPlane _ h

theorem reverse_pair (B : Family (Edge n)) (i b : Fin n) :
    doubleDelete B i b = doubleDelete B b i := by
  funext e
  simp only [doubleDelete,without,removeVertex]
  apply propext
  tauto

theorem cut_dimension (h : FirstFailure n) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    (sub : T ⊆ remain i b) (size : T.card = 3)
    (clique : incl (onSet T) (W B i)) (cl : incl (onSet T) D) (edge : incl D (completeRest i b))
    (gain : spatial n (doubleDelete B i b) + 2 ≤ spatial n D) :
    finrank (FieldAt n) ↥(pinsAt (remain i b) T D) ≤ 2 := by
  have old : incl (without (W B i) b) (completeRest i b) := by
    intro e he
    have a := away.mp he.1.1
    exact ⟨(rest_iff _).mpr ⟨fun h => a (.inl h),fun h => he.2 (.inl h)⟩,
      (rest_iff _).mpr ⟨fun h => a (.inr h),fun h => he.2 (.inr h)⟩⟩
  have oldcl : incl (onSet T) (without (W B i) b) :=
    fun _ g => ⟨clique _ g,fun t => ((rest_iff _).mp (sub (inside g t))).2 rfl⟩
  have eq := four_dim h w li lb ne off sub size.ge clique
  rw [kept,pinned_dimension sub size.ge oldcl old] at eq
  have d := dimension old
  have f := dimension edge
  rw [delete_eq w li lb] at d
  rw [pinned_dimension sub size.ge cl edge]
  unfold completeRest at d f
  omega

end Graver.PairBase
