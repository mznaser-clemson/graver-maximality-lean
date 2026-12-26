import Graver.Several.Pin
noncomputable section
namespace Graver.Several
open Spokes Complete Finset Module Bridge Mover Twin Isolated Stack Generic
open scoped Classical
variable {n : ℕ} {B : Family (Edge (n+1))} {i b : Fin (n+1)}
set_option maxHeartbeats 800000

def press (f : FieldAt n → FieldAt n) (u : Velocity n) : Velocity n :=
  functional n fun t => f (component u t.1 t.2)

theorem press_comp (f : FieldAt n → FieldAt n) (u : Velocity n) (a j) :
    component (press f u) a j = f (component u a j) := comp_func _ _ _

def LinearOver (b : Fin (n+1)) (f : FieldAt (n+1) →+ FieldAt (n+1)) :=
  ∀ a x, f (renameField b a * x) = renameField b a * f x

variable {f : FieldAt (n+1) →+ FieldAt (n+1)}

theorem press_dot (lin : LinearOver b f) {k l : Fin (n+1)} (kb : k ≠ b) (lb : l ≠ b)
    (y : Fin 3 → FieldAt (n+1)) :
    f (∑ j, (pos k j - pos l j)*y j) = ∑ j, (pos k j - pos l j)*f (y j) := by
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  obtain ⟨a,ha⟩ := retained_pos b k kb j
  obtain ⟨d,hd⟩ := retained_pos b l lb j
  rw [← ha,← hd,← map_sub,lin]

theorem press_rate (lin : LinearOver b f) (u : Velocity (n+1))
    {e : Edge (n+1)} (off : oldPairs b e) :
    press f u (loadRow e) = f (u (loadRow e)) := by
  rw [← pair_value,← pair_value,pairRate,pairRate,press_dot lin
    (fun eq => away.mp off (.inl eq)) (fun eq => away.mp off (.inr eq))]
  simp only [press_comp,map_sub]

theorem transport (h : FirstFailure (n+1)) (w : Witness B)
    (li : valence B i = 5) (lb : valence B b = 5) (ne : i ≠ b) (off : b ∉ neighbors B i)
    {q : Chart B i} {k l : Label B i} (pv : PivotData q k l)
    (lin : LinearOver b f) (u : Velocity (n+1)) (hu : u ∈ velocities B)
    (pin : pinnedAt u k l) :
    ∃ z ∈ velocities B, ∀ e, onSet (neighbors B i) e → z (loadRow e) = f (u (loadRow e)) := by
  obtain ⟨s,_,site,rep⟩ := site_of_pivot h w li pv
  obtain ⟨r,hr⟩ := fixed_ratio h w li lb ne off site
  have nb (x) (m : x ∈ neighbors B i) : x ≠ b := fun e => off (e ▸ m)
  have hu' : u ∈ velocities (without B i) := vel_anti (fun _ a => a.1) hu
  obtain ⟨eq,perp⟩ := (rep _ _).mp ⟨u,hu',pin,rfl,rfl⟩
  let z := press f u
  have eq' : component z k.val = s • component z l.val := by
    funext j
    simp only [z,press_comp,eq,Pi.smul_apply,smul_eq_mul,← hr]
    exact lin r _
  have perp' : (∑ j, (pos k.val j - pos l.val j)*component z l.val j) = 0 := by
    simp only [z,press_comp]
    rw [← press_dot lin (nb _ k.property) (nb _ l.property),perp,map_zero]
  obtain ⟨v,hv,vpin,vk,vl⟩ := (rep _ _).mpr ⟨eq',perp'⟩
  have same (x) (m : x ∈ neighbors B i) : component v x = component z x := by
    let a : Label B i := ⟨x,m⟩
    by_cases ak : a = k
    · exact (congrArg (fun j => component v j.val) ak).trans
        (vk.trans (congrArg (fun j => component z j.val) ak.symm))
    by_cases al : a = l
    · exact (congrArg (fun j => component v j.val) al).trans
        (vl.trans (congrArg (fun j => component z j.val) al.symm))
    funext j
    have pvj : component v x j = 0 := congrFun (vpin a ak al) (some j)
    have puj : component u x j = 0 := congrFun (pin a ak al) (some j)
    rw [pvj,show z = press f u from rfl,press_comp,puj,map_zero]
  have kill (x) (m : x ∈ neighbors B i) : pairRate i x z = 0 := by
    have t := congrArg f (star_zero m hu)
    rw [pairRate,press_dot lin ne (nb _ m),map_zero] at t
    simpa only [z,pairRate,press_comp,map_sub] using t
  obtain ⟨y,hy,yz⟩ := join_star v z hv same kill
  refine ⟨y,hy,fun e he => ?_⟩
  have ob : oldPairs b e := away.mpr (fun t => off (inside he t))
  rw [← press_rate lin u ob,← pair_value,← pair_value]
  unfold pairRate
  rw [yz _ he.1,yz _ he.2]

end Graver.Several
