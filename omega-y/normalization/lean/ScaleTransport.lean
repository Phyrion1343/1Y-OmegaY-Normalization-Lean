import ScalePacket

/-!
Every source event is present at its mapped address. In a nested
address the induction follows the next actual edge at the port and
then moves to its earlier component root.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
open OneY.Normalization (push)
variable {front : List Nat} {last : Nat} {p : Preparation front last} {B : Mountain}
namespace Motion
variable {w : Packet p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}
  {j i q m k : Nat} {a b : Row} {g h : Addr}
local notation "y₀" => p.root.column
local notation "μ" => push p.root.column w.off
local notation "ξ" => p.root.column + w.off
local notation "X" => ofBuild p.reduced_build
local notation "Y" => out w

theorem tag {x : Fin (F).width} (t : Tag F x a h) (c : u.1 = x)
    (bu : Below F a u) (um : w.Maps u z) :
    Tag G z.1 (Row.bump ((G).height z) h.deg) (h.map (μ)) := by
  have n := Cut.l p
  induction t generalizing u z with
  | @top v r e d =>
    have bv := slot_below (d:=d) r rfl (by simp [e])
    have eq := bv.unique bu n.toOrdered c
    subst u
    rw [Addr.map_tip,← um.address]
    exact .top (um.real r) (um.terminal r e) d
  | @gap v y i P d r o b t f ih =>
    have bv := slot_below (d:=d) r rfl (by simpa [o] using b)
    have eq := bv.unique bu n.toOrdered c
    subst u
    obtain ⟨q,hp,e,_⟩ := n.upper_step v y r o
    obtain ⟨l,upper,high⟩ := um.above w.paths hp
    obtain ⟨s,cs,bs,k,hk⟩ := (f.ready n).1
    obtain ⟨m,sm⟩ := w.total bs.real
    have u' := ih cs bs sm
    rw [t.degree hk] at u'
    have hkv : k = Row.jump ((F).height v) ((F).height q) := bump_degree (hk.symm.trans e)
    subst k
    rw [e,Row.B] at f bs
    have bv' := (parent_below n hp ((aboveHeight_of_upper o).trans e)).1
    obtain ⟨eq',p'⟩ := sm.path um w.paths f cs rfl bs bv'
    have h' := (eq'.trans high.symm)
    rw [h'] at u' p'
    rw [Addr.map_tip,Addr.deg_tip,← um.address]
    apply Tag.gap (um.real r) upper _ u' p'
    rw [high]
    exact (Row.bump_strictMono_exponent _)
      ((Row.bump_strictMono_exponent _).lt_iff_lt.mp (b.trans_eq e))

theorem solid {x : Fin (F).width} (s : Solid F x a h) (c : u.1 = x)
    (bu : Below F a u) (um : w.Maps u z) :
    Solid G z.1 (Row.bump ((G).height z) h.deg) (h.map (μ)) := by
  obtain ⟨i,t,p'⟩ := s
  obtain ⟨v,rfl,bv,d,rfl⟩ := (t.port (Cut.l p)).1
  obtain ⟨r,vm⟩ := w.total bv.real
  have d' := t.degree (show _ = Row.bump ((F).height v) d from rfl)
  obtain ⟨e,g⟩ := vm.path um w.paths p' rfl c bv bu
  rw [d',← e]
  have z' := tag t rfl bv vm
  rw [d'] at z'
  exact ⟨_,z',g⟩

theorem event {x : Fin (F).width} (s : Event F x a h) (c : u.1 = x)
    (bu : Below F a u) (um : w.Maps u z) :
    Event G z.1 (Row.bump ((G).height z) h.deg) (h.map (μ)) :=
  s.imp (fun y => tag y c bu um) (fun y => solid y c bu um)

theorem carry (w : Packet p B) (s : (X) h i j) :
    (out w) (h.map (push p.root.column w.off)) (push p.root.column w.off i)
      (push p.root.column w.off j) := by
  obtain ⟨x,y,a,rfl,rfl,t,p'⟩ := (show Marked (F) h i j from s)
  obtain ⟨v,rfl,bv,d,rfl⟩ := t.ready (Cut.l p)
  obtain ⟨r,vm⟩ := w.total bv.real
  obtain ⟨u,z,um,c,_,_,g⟩ := vm.relay w.paths bv p'
  have z' := event t rfl bv vm
  rw [t.degree (show _ = Row.bump ((F).height v) d from rfl)] at z'
  exact ⟨_,_,_,vm.address,by rw [um.address,c],z',g⟩

end Motion

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Motion.carry
