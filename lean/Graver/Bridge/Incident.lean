import Graver.Bridge.Cone
import Graver.Divisor.Incident
import Graver.Frame.Splitting

noncomputable section
namespace Graver.Deletion.Cone
open Spokes Complete Finset Divisor Divisor.Variation
open scoped Classical
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

variable {n : ℕ} {U W X b c : Finset (Fin n)} {F B : Family (Edge n)}
  {v x i : Fin n} {S : Finset (Finset (Fin n))}

theorem strict (flat : FlatAt B x F X v) (sub : S ⊆ bodies F (univ.erase x))
    (hs : 2 ≤ S.card) :
    spatial n (induced F (Variation.covered S)) + 7 ≤ 3 * (Variation.covered S).card := by
  let U := Variation.covered S
  have all (b) (hb : b ∈ S) : b ⊆ U := fun _ h => covered_iff.mpr ⟨b,hb,h⟩
  have cap : U ⊆ univ.erase x := by
    intro t ht
    obtain ⟨b,hb,bt⟩ := covered_iff.mp ht
    exact (mem.mp (sub hb)).2.1 bt
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp hs
  have u : 5 ≤ U.card := (mem.mp (sub hb)).1.trans (card_le_card (all _ hb))
  by_contra! weak
  have ge : spatial n (onSet U) ≤ spatial n (induced F U) := by
    rw [Complete.formula (spatial_rules n),if_neg (by omega)]
    change 3 * U.card < spatial n (induced F U) + 7 at weak
    omega
  have cl := full_clique flat cap (A:=induced F U) (fun _ e => e.1) (fun _ e => e.2) ge
  have eq (a) (ha : a ∈ S) : U = a :=
    (mem.mp (sub ha)).2.2.2 U (all _ ha) cap cl
  exact ne ((eq b hb).symm.trans (eq c hc))

theorem edge_bound (F : Family (Edge n)) (U : Finset (Fin n)) :
    ((bodies F U).biUnion (Variation.edges (endpoints F))).card ≤ size (induced F U) := by
  apply Finset.card_le_card_of_injOn (fun a => a.val)
  · intro a ha
    obtain ⟨b,hb,he⟩ := mem_biUnion.mp ha
    have cap := (mem.mp hb).2.1
    have h := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, a.property, cap h.1,cap h.2⟩
  · exact Subtype.val_injective.injOn

theorem incident_bound (flat : FlatAt B x F X v)
    (rank : ∀ U ⊆ univ.erase x, Formula F U)
    (sub : S ⊆ bodies F (univ.erase x)) (hi : i ∈ shared S) :
    2 * incidentExcess (endpoints F) S i + 4 ≤ 3 * Variation.degree S i := by
  let R := S.filter (i ∈ ·)
  have hs : 2 ≤ R.card := (mem_filter.mp hi).2
  have hn : R.Nonempty := card_pos.mp (by omega)
  have h := (show R ⊆ S from filter_subset _ _).trans sub
  obtain ⟨cap,inc,same,all⟩ := through h hn (i:=i) (fun _ hb => (mem_filter.mp hb).2)
  rw [← BodyGraph.filter_incident F S i]
  apply BodyGraph.incident inc hn same all (fun _ hb => le_trans (by decide : 3 ≤ 5) (mem.mp hb).1)
    (fun _ hb => (mem.mp hb).2.2.1) (repeat_edge flat cap all)
  rw [← same]
  have bound := strict flat h hs
  have count := edge_bound F (Variation.covered R)
  have eq := rank _ cap
  unfold Formula at eq
  dsimp only at eq
  omega

end Graver.Deletion.Cone
