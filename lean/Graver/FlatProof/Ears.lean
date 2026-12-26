import Graver.FlatProof.Score
import Graver.FlatProof.Separated

noncomputable section
namespace Graver.FlatProof
open Spokes Complete Finset Comparison Deletion Deletion.Cone Divisor
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {F G : Family (Graver.Edge n)} {v : Fin n}
    {b U : Finset (Fin n)} {e : Graver.Edge n}

theorem erase_eq (he : F e) : add (Spokes.erase F e) e = F := by
  funext f
  exact propext ⟨fun m => m.elim And.left (fun h => h ▸ he),incl_erase_add _ _ _⟩

theorem erase_size (he : F e) : size (Spokes.erase F e) + 1 = size F := by
  have h := grows (B:=Spokes.erase F e) (e:=e) (fun h => h.2 rfl)
  rwa [erase_eq he,eq_comm] at h

theorem dependent_cyclic (small : cofactor n F < size F)
    (proper : ∀ G, incl G F → size G < size F → cofactor n G = size G) :
    Cyclic F ∧ cofactor n F + 1 = size F := by
  have eq (e) (he : F e) : cofactor n F = cofactor n (Spokes.erase F e) ∧
      cofactor n F + 1 = size F := by
    have sz := erase_size he
    have le : incl (Spokes.erase F e) F := fun _ m => m.1
    have h := proper _ le (by omega)
    have g := (cofactor n).mono le
    omega
  have ne : ∃ e, F e := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter F).card from Nat.zero_lt_of_lt small)
    exact ⟨e,(mem_filter.mp he).2⟩
  obtain ⟨e,he⟩ := ne
  refine ⟨fun f hf => ?_,(eq _ he).2⟩
  rw [Spokes.Rank.spans,erase_eq hf]
  exact (eq _ hf).1

theorem first_piece (cyc : Cyclic F) (ne : ∃ e, F e) :
    ∃ G, incl G F ∧ (∃ e, G e) ∧ Tight G := by
  have any : ∃ d, ∃ G, incl G F ∧ size G = d ∧ cofactor n G < d := by
    obtain ⟨e,he⟩ := ne
    have le := (cofactor n).mono (incl_erase_add F e)
    rw [cyc _ he] at le
    have b := rank_bound (cofactor n) (Spokes.erase F e)
    have m := erase_size he
    exact ⟨_,F,fun _ h => h,rfl,by omega⟩
  obtain ⟨G,sub,sizeG,small⟩ := Nat.find_spec any
  have small' : cofactor n G < size G := by omega
  have proper (A) (inc : incl A G) (lt : size A < size G) : cofactor n A = size A := by
    apply le_antisymm (rank_bound _ _)
    by_contra! miss
    have min := Nat.find_min' any (m:=size A) ⟨A,fun _ h => sub _ (inc _ h),rfl,miss⟩
    omega
  obtain ⟨cyclic,rank⟩ := dependent_cyclic small' proper
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter G).card from Nat.zero_lt_of_lt small')
  refine ⟨G,sub,⟨e,(mem_filter.mp he).2⟩,?_⟩
  have step (i : Fin n) : cost G i + (if i ∈ active G then 1 else 0) ≤ valence G i := by
    by_cases m : i ∈ active G
    · rw [if_pos m]; exact strict_cost cyclic m
    simp [m,zero_cost m]
  have le := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_add_distrib,handshake,← sum_filter] at le
  simp only [sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] at le
  unfold Tight
  omega

theorem joined_sub (ind : cofactor n (join F G) = cofactor n F + size G)
    {A D : Family (Graver.Edge n)} (le : incl A F) (sub : incl D G) :
    cofactor n (join A D) = cofactor n A + size D := by
  have joinLe := union_bound F G
  have cap := rank_bound (cofactor n) G
  have eq : cofactor n (join F G) = cofactor n F + cofactor n G := by omega
  have first := split_sub eq le
  rw [flip,add_comm] at first
  have next := split_sub first sub
  rw [flip,add_comm] at next
  have low := extend_size (cofactor n) _ sub
  have hi := rank_bound (cofactor n) D
  omega

theorem next_piece (link : cofactor n (join F G) < cofactor n F + cofactor n G) :
    ∃ Z, incl Z G ∧ (∃ e, Z e) ∧ 2 ≤ (active F ∩ active Z).card ∧
      cofactor n (join F Z) + 1 = cofactor n F + size Z ∧
      ∀ e, Z e → cofactor n (join F (Spokes.erase Z e)) =
        cofactor n F + size (Spokes.erase Z e) := by
  have any : ∃ d, ∃ A, incl A G ∧ size A = d ∧
      cofactor n (join F A) < cofactor n F + cofactor n A :=
    ⟨_,G,fun _ h => h,rfl,link⟩
  obtain ⟨Z,sub,sZ,lt⟩ := Nat.find_spec any
  have two : 2 ≤ (active F ∩ active Z).card := by
    by_contra! few
    exact (not_le_of_gt lt) (separated (by omega))
  have ne : ∃ e, Z e := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (active F ∩ active Z).card by omega)
    obtain ⟨e,he,_⟩ := has.mp (mem_inter.mp hv).2
    exact ⟨e,he⟩
  have proper (A : Family (Graver.Edge n)) (le : incl A Z) (sm : size A < size Z) :
      cofactor n F + cofactor n A ≤ cofactor n (join F A) := by
    apply le_of_not_gt
    intro bad
    have min := Nat.find_min' any (m:=size A) ⟨A,fun _ h => sub _ (le _ h),rfl,bad⟩
    omega
  have basis : cofactor n Z = size Z := by
    obtain ⟨C,inc,rank,card,_⟩ := Graver.extend (cofactor n) (cofactor n) Z nullSet
      (fun _ h => False.elim h) (cofactor n Z) (by omega)
    rw [(cofactor n).zero,show size (nullSet : Family (Graver.Edge n)) = 0 from by
      rw [size,show univ.filter (nullSet : Family (Graver.Edge n)) = ∅ from by ext; simp [nullSet],card_empty]] at card
    apply le_antisymm (rank_bound _ _)
    apply le_of_not_gt
    intro miss
    have low := proper C inc (show size C < size Z by omega)
    have high := (cofactor n).mono (show incl (join F C) (join F Z)
      from fun _ m => m.imp id (inc _))
    omega
  have all (e) (he : Z e) :
      cofactor n (join F (Spokes.erase Z e)) = cofactor n F + size (Spokes.erase Z e) := by
    have sz := erase_size he
    have le : incl (Spokes.erase Z e) Z := fun _ m => m.1
    have p := proper _ le (by omega)
    have m := extend_size (cofactor n) _ le
    have c := rank_bound (cofactor n) (Spokes.erase Z e)
    have u := union_bound F (Spokes.erase Z e)
    omega
  refine ⟨Z,sub,ne,two,?_,all⟩
  obtain ⟨e,he⟩ := ne
  have sz := erase_size he
  have low := (cofactor n).mono (show incl (join F (Spokes.erase Z e)) (join F Z)
    from fun _ m => m.imp id And.left)
  rw [all _ he] at low
  omega

end Graver.FlatProof
