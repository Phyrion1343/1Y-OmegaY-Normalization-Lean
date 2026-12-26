import ScaleRoundCut

/-!
One virtual step turns an outer root into an inner one, with no new position at the relevant address.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem Virtual.under_slide {p : Peak A x K y} (v : Virtual p V)
    (t : Slide V Y a d V.n) (l : y ≤ a) (b : a < x) :
    ∃ L, ∃ q : Peak Y (x+(x-y)+d) L (x+d),
      Slide v.peak.down q.down a d V.n := by
  let f := push y (x-y)
  let g := push a d
  have fy : f y = x := v.first
  have fx : f x = x+(x-y) := push_right p.left.le
  have ax : a < f x := b.trans v.old_end
  have end' : g (f x) = x+(x-y)+d := (push_right ax.le).trans (congrArg (· + d) fx)
  have root' : g (f y) = x+d := by rw [fy]; exact push_right b.le
  have old : Slide V Y a d (f x+1) := by rw [← v.last]; exact t
  have pk := old.peak (.push ax d) v.peak
  have ra : (K.map f).q ≠ a := by
    rw [Addr.q_map (pos p.bit)]
    rcases p.root_le.eq_or_lt with eq|r
    · rw [eq,fy]; exact b.ne'
    exact ne_of_lt ((push_left (d:=x-y) r).trans_lt (r.trans_le l))
  have out : Slide v.peak.down pk.down a d V.n := by
    rw [v.last]
    exact old.down (.push ax d) v.peak pk
      (Slide.stop_of_ne _ _ (fy.trans_ne b.ne'))
      (old.open_of_ne (Nat.lt_succ_of_lt v.peak.left) (valid v.peak.bit) ra)
  let L := (K.map f).map g
  refine ⟨L,?_⟩
  rw [← end',← root']
  exact ⟨pk,out⟩

theorem slide_early (h : Slide A B y e (x+1)) (b : Slide B Y a d (x+e+1))
    (l : y ≤ a) (t : a ≤ y+e) : Slide A Y y (e+d) (x+1) := by
  have r := h.join b (by intro i j;unfold push;split <;> omega)
  rwa [shift_pair l t] at r

theorem slide_earlier (h : Slide A B y (x-y) (x+1))
    (b : Slide B Y a d (x+(x-y)+1)) (l : y ≤ a) (t : a < x) :
    Slide A Y y (x+d-y) (x+1) := by
  rw [show x+d-y = x-y+d by omega]
  exact slide_early h b l (by omega)

theorem place_virtual (p : Peak A x K y) (u : Peak X (x+d) L y)
    (v : Virtual p V) (b : a < x) (h : Slide p.down u.down a d (x+1)) :
    ∃ Y, Same Y u.down (x+d+1) ∧ Slide V Y a d V.n ∧ Y.n = V.n+d := by
  have xw := v.width
  have t := p.left
  have q : μ (x+1) = x+d+1 := by rw [push_right (Nat.le_succ_of_le b.le)];omega
  obtain ⟨Y,w,z,g,_⟩ := Rebase.build_aux (by rw [q,u.down_n]) (h.source v.start)
    ((linear_shift _ _).sub (Nat.le_succ_of_le b.le)) (by omega : x+1 ≤ V.n)
  rw [q] at z
  exact ⟨Y,z,g,w.trans (push_right (by omega))⟩

theorem placed_peak {p : Peak A x K y} (v : Virtual p V) (s : Slide V Y a d V.n)
    (l : y ≤ a) (b : a < x) :
    ∃ M, ∃ q : Peak Y (x+(x+d-y)) M (x+d),
      Slide v.peak.down q.down a d V.n ∧ Slide p.down q.down y (x+d-y) (x+1) := by
  have h := v.under_slide s l b
  rw [show x+(x-y)+d = x+(x+d-y) by omega] at h
  obtain ⟨M,q,t⟩ := h
  exact ⟨M,q,t,slide_earlier v.lowered (by rw [← v.width]; exact t) l b⟩

end Table

end OmegaY.Normalization.Scale
