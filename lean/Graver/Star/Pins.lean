import Graver.Star.Conditional

/-! # From two surviving anchor identities to common pins -/
noncomputable section
namespace Graver.Star
open Spokes Complete Finset Bridge Distribution Comparison Twin
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {B H : Family (Graver.Edge n)} {k x y a l : Fin n} {S : Finset (Fin n)}

theorem cancel_pair (s : FieldAt n) (u w : Velocity n) (ij : x ≠ y) :
    pairRate x y (u - s • w) = pairRate x y u - s * pairRate x y w := by
  obtain ⟨r,hx,hy⟩ := get_edge ij
  simp only [edge_rate ij hx hy,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]

theorem two_common {L R : Finset (Fin n)} (left : L ⊆ S) (right : R ⊆ S)
    (big : 3 ≤ L.card) (large : 3 ≤ R.card) (small : S.card ≤ 4) :
    ∃ p ∈ L ∩ R, ∃ q ∈ L ∩ R, p ≠ q := by
  have h := card_union_add_card_inter L R
  have u := card_le_card (union_subset left right)
  have meet : 1 < (L ∩ R).card := by omega
  exact one_lt_card.mp meet

theorem pin_pair (ext : XandV) (h : FirstFailure n)
    (inc : incl H (without B a)) (ak : a ≠ k) (al : a ≠ l) (ax : a ≠ x) (ay : a ≠ y)
    (kl : k ≠ l) (kx : k ≠ x) (ky : k ≠ y) (lx : l ≠ x) (ly : l ≠ y) (xy : x ≠ y)
    (small : valence H k ≤ 4) (free : spatial n H = spatial n (without H k) + valence H k)
    {s : FieldAt n} (ns : s ≠ 0)
    (test : ∀ u ∈ velocities H, ∀ z ∈ ({x,y} : Finset _), pairRate k z u = s * pairRate l z u)
    (fixed : ∀ u ∈ velocities (without B a), pairRate x y u = 0)
    (onto : ∀ s t, ∃ u ∈ velocities (without B a), pairRate k x u = s ∧ pairRate k y u = t) :
    Pins B a k x y := by
  have off : incl H (oldPairs a) := fun _ m => away.mpr (inc _ m).2
  obtain ⟨w,hw,wx,wy⟩ := onto 1 0
  obtain ⟨t,ht,_,ty⟩ := onto 0 1
  obtain ⟨outx,L,subL,big,left⟩ := conditional_clique ext h off ak al ax kl kx lx small free ns
    (fun u hu => test u hu x (by simp)) ⟨w,vel_anti inc hw,wx⟩
  obtain ⟨outy,R,subR,large,right⟩ := conditional_clique ext h off ak al ay kl ky ly small free ns
    (fun u hu => test u hu y (by simp)) ⟨t,vel_anti inc ht,ty⟩
  obtain ⟨p,hp,q,hq,pq⟩ := two_common subL subR big large (by rwa [card_neighbors])
  obtain ⟨pl,pr⟩ := mem_inter.mp hp
  obtain ⟨ql,qr⟩ := mem_inter.mp hq
  have diff {i j : Fin n} (hm : j ∈ neighbors H k) (out : i ∉ neighbors H k) :
      i ≠ j := fun e => out (e ▸ hm)
  have kp := diff (subL pl) off_neighbors
  have kq := diff (subL ql) off_neighbors
  have xp := diff (subL pl) outx
  have xq := diff (subL ql) outx
  have yp := diff (subL pl) outy
  have yq := diff (subL ql) outy
  have ap := diff (subL pl) (off_neighbor off)
  have aq := diff (subL ql) (off_neighbor off)
  refine ⟨p,q,pq,kp,kq,xy,by simp [Ne.symm kx,xp,xq],by simp [Ne.symm ky,yp,yq],
    by simp [ak,ap,aq,ax,ay],?_⟩
  intro u hu
  have rest := vel_anti inc hu
  refine ⟨fixed _ hu,spoke_rate (subL pl) rest,spoke_rate (subL ql) rest,?_,?_⟩
  · have z := right w (vel_anti inc hw) wy p (mem_insert_of_mem pr) q (mem_insert_of_mem qr)
    let c := pairRate k x u
    have keep := (velocities H).sub_mem rest ((velocities H).smul_mem c (vel_anti inc hw))
    have kill : pairRate k x (u - c • w) = 0 := by rw [cancel_pair _ _ _ kx,wx,mul_one];exact sub_self _
    have eq := left _ keep kill p (mem_insert_of_mem pl) q (mem_insert_of_mem ql)
    rwa [cancel_pair _ _ _ pq,z,mul_zero,sub_zero] at eq
  intro z hz zero
  rcases mem_insert.mp hz with rfl|eq
  · exact ⟨left u rest zero p (mem_insert_of_mem pl) _ (mem_insert_self _ _),
      left u rest zero q (mem_insert_of_mem ql) _ (mem_insert_self _ _)⟩
  rw [mem_singleton] at eq
  subst z
  exact ⟨right u rest zero p (mem_insert_of_mem pr) _ (mem_insert_self _ _),
    right u rest zero q (mem_insert_of_mem qr) _ (mem_insert_self _ _)⟩

/-- The original surviving spokes are already independent, since the
deletion is a subgraph of the chosen witness and a low is isolated.
Thus they themselves are the common pool for both anchors. -/
theorem pins (ext : XandV) (h : FirstFailure n) (w : Witness B)
    (sites : ∀ i ∈ S, valence B i = 5 ∧ k ∈ neighbors B i)
    (few : valence B k ≤ S.card + 4) (data : Input B k S) :
    ∃ a ∈ S, ∃ x y : Fin n, Pins B a k x y ∧
      (∀ s t, ∃ u ∈ velocities (without B a), pairRate k x u = s ∧ pairRate k y u = t) := by
  obtain ⟨a,ha,q,l,hk,x,y,s,pv,ne,hx,hy,ns,test,onto⟩ := data
  let H := meet B (retained touches (fun j => j ∈ S))
  have inc : incl H (without B a) := fun _ m => ⟨m.1,m.2 a ha⟩
  have toB : incl H B := fun _ m => m.1
  have sub : S ⊆ neighbors B k := fun i hi => Distribution.flip (sites _ hi).2
  have small : valence H k ≤ 4 := by
    have sub' : neighbors H k ⊆ neighbors B k \ S := by
      intro j hj
      refine mem_sdiff.mpr ⟨restrict_neighbors toB k hj,?_⟩
      obtain ⟨_,e,he,_,tj⟩ := (One.graph_adj _ _ _).mp hj
      exact fun m => he.2 j m tj
    have num := card_le_card sub'
    rw [card_sdiff sub,card_neighbors,card_neighbors] at num
    omega
  have free : spatial n H = spatial n (without H k) + valence H k := by
    rw [h.isolated H a (fun _ m => (inc _ m).2),w.hereditary toB,
      h.isolated (without H k) a (fun _ m => (inc _ m.1).2),
      w.hereditary (show incl (without H k) B from fun _ m => m.1.1)]
    have fact := Graver.partition H k
    omega
  obtain ⟨_,_,site,_⟩ := Mover.site_of_pivot h w (sites _ ha).1 pv
  have xy : x.val ≠ y.val := fun e => ne (Subtype.ext e)
  have ax : a ≠ x.val := ((One.graph_adj _ _ _).mp x.property).1
  have ay : a ≠ y.val := ((One.graph_adj _ _ _).mp y.property).1
  have fixed (u : Velocity n) (hu : u ∈ velocities (without B a)) : pairRate x.val y.val u = 0 := by
    obtain ⟨e,ex,ey⟩ := get_edge xy
    have mem : onSet (Mover.anchors ⟨k,hk⟩ l) e := by
      rcases ex with r|r <;> rcases ey with t|t
      · exact (xy (r.symm.trans t)).elim
      · exact ⟨r.symm ▸ hx,t.symm ▸ hy⟩
      · exact ⟨t.symm ▸ hy,r.symm ▸ hx⟩
      exact (xy (r.symm.trans t)).elim
    have keep : u ∈ velocities (Mover.W B a) := by rw [velocities,Mover.bars_W];exact hu
    exact (edge_rate xy ex ey u).trans ((vel_iff _ _).mp keep e (site.clique _ mem))
  refine ⟨a,ha,x.val,y.val,?_,onto⟩
  exact pin_pair ext h inc site.ki.symm site.li.symm ax ay site.lk.symm
    (mem_erase.mp (mem_erase.mp hx).2).1.symm (mem_erase.mp (mem_erase.mp hy).2).1.symm
    (mem_erase.mp hx).1.symm (mem_erase.mp hy).1.symm xy small free ns test fixed onto

end Graver.Star
