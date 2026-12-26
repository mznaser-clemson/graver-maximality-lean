import Graver.PairBase.Image
/-! # A failed anchor identity gives a two-bar cut -/
noncomputable section
namespace Graver.PairBase
open Spokes Complete Finset Module Bridge Mover Isolated Stack Several Sharing
open Twin (edge_rate vel_anti vel_iff)
open scoped Classical

variable {n : ℕ} {B D : Family (Edge n)} {i b v m : Fin n}
    {q : Chart B i} {k l : Label B i} {s : FieldAt n}
    {T : Finset (Fin n)} {u : Loads n}
set_option maxHeartbeats 700000


def Agrees (B : Family (Edge n)) (i b : Fin n) (k l : Label B i) (s : FieldAt n)
    (x : Fin n) := ∀ u ∈ velocities (doubleDelete B i b), pairRate k.val x u = s * pairRate l.val x u

def cut (B : Family (Edge n)) (i b : Fin n) (k l : Label B i) (x : Fin n)
    (T : Finset (Fin n)) :=
  patch (join (doubleDelete B i b) (onSet T)) x {k.val,l.val}

theorem sample (pv : PivotData q k l) {x : Fin n} (hx : x ∈ anchors k l)
    (size : (anchors k l).card = 3) :
    ∃ z ∈ velocities (without B i), pairRate k.val x z = 1 := by
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (s:=anchors k l) (by rw [size];decide) x
  let a : Label B i := ⟨x,(anchor_info hx).2.2⟩
  let c : Label B i := ⟨y,(anchor_info hy).2.2⟩
  obtain ⟨z,hz,h,_⟩ := Star.onto pv (x:=a) (y:=c)
    (fun e => ne (congrArg Subtype.val e.symm)) hx hy 1 0
  exact ⟨z,hz,h⟩

theorem pair_missing {A : Family (Edge n)} {z : Velocity n} {e : Edge n}
    (hz : z ∈ velocities A) (ne : z (loadRow e) ≠ 0) :
    spatial n A < spatial n (add A e) := by
  refine ((spatial n).self_le _ _).lt_of_ne (fun eq => ne ?_)
  exact (Submodule.mem_dualAnnihilator _).mp hz _
    ((Isolated.spans_iff (Zero.row false) _ _).mp eq.symm)

theorem cut_gain (pv : PivotData q k l) (im : Image (W B i) (anchors k l) k.val l.val s)
    (size : (anchors k l).card = 3) {x : Fin n} (hx : x ∈ anchors k l)
    (bad : ¬ Agrees B i b k l s x) :
    spatial n (doubleDelete B i b) + 2 ≤ spatial n (cut B i b k l x T) := by
  obtain ⟨xl,xk,_⟩ := anchor_info hx
  obtain ⟨e,he,hx₁⟩ := edge_pair xk.symm
  obtain ⟨f,hf,hx₂⟩ := edge_pair xl.symm
  obtain ⟨z,hz,zk⟩ := sample pv hx size
  have right := one pv im hx z hz
  unfold Agrees at bad
  push_neg at bad
  obtain ⟨p,hp,shock⟩ := bad
  rw [edge_rate xk.symm he hx₁] at zk
  rw [edge_rate xk.symm he hx₁,edge_rate xl.symm hf hx₂] at right shock
  have zd : z ∈ velocities (doubleDelete B i b) := vel_anti (fun _ g => g.1) hz
  have lt := pair_missing zd (e:=e) (by rw [zk];exact one_ne_zero)
  let d := p - p (loadRow e) • z
  have dd : d ∈ velocities (add (doubleDelete B i b) e) := by
    rw [vel_iff]
    rintro g (hg|rfl)
    · simp [d,killEdge hp hg,killEdge zd hg]
    simp [d,zk]
  have nz : d (loadRow f) ≠ 0 := by
    intro zero
    simp only [d,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at zero
    apply shock
    rw [sub_eq_zero.mp zero,mul_left_comm,← right,zk,mul_one]
  have gt := pair_missing dd nz
  have le := (spatial n).mono (show incl (add (add (doubleDelete B i b) e) f) (cut B i b k l x T) from by
    rintro r ((g|rfl)|rfl)
    · exact .inl (.inl g)
    · exact .inr ⟨hx₁,k.val,by simp,xk,he⟩
    exact .inr ⟨hx₂,l.val,by simp,xl,hf⟩)
  exact le_trans (by omega) le

theorem restricted (off : b ∉ neighbors B i) {x : Fin n} (hx : x ∈ neighbors B i) :
    x ∈ remain i b := (rest_iff _).mpr
      ⟨fun e => off_neighbors (e ▸ hx),fun e => off (e ▸ hx)⟩

theorem cut_edge (off : b ∉ neighbors B i) (sub : T ⊆ remain i b)
    {x : Fin n} (hx : x ∈ anchors k l) :
    incl (cut B i b k l x T) (completeRest i b) := by
  rintro e ((old|cl)|⟨he,a,ha,ne,ta⟩)
  · exact subRest _ old
  · exact ⟨sub cl.1,sub cl.2⟩
  apply endpoints (p:=fun v => v ∈ remain i b) ne he ta (restricted off (anchor_info hx).2.2)
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact restricted off k.property
  exact restricted off l.property

theorem patch_full {x : Fin n} :
    u ∈ Full (cut B i b k l x T) T ↔ u ∈ Full (doubleDelete B i b) T ∧
      test u k.val x = 0 ∧ test u l.val x = 0 := by
  rw [cut,patch_iff]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨pinned_iff.mpr ⟨(pinned_iff.mp h).1,fun e he => (pinned_iff.mp h).2 e (.inl he)⟩,
      (test_sym _ _ _).trans (g _ (by simp)),(test_sym _ _ _).trans (g _ (by simp))⟩
  rintro ⟨h,r,t⟩
  refine ⟨pinned_iff.mpr ⟨(pinned_iff.mp h).1,?_⟩,?_⟩
  · rintro e (he|he)
    · exact (pinned_iff.mp h).2 e he
    have pin := (full_iff.mp h).2
    rw [← test_eval u (ne_of_lt e.property) (.inl rfl) (.inr rfl),Mover.test,pin _ he.1,pin _ he.2]
    simp
  intro a ha
  rw [test_sym]
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact r
  exact t

end Graver.PairBase
