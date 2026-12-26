import ScaleSplice

/-!
The address of the old saturated row is below its shifted copy. The split table retains it as the proxy for the isolated maximum.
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
variable {p : Peak A x K a}
local notation "ν" => push (f a) d

namespace Saturated

theorem replace (t : Saturated p X d) :
    ∃ Z, Z.n = x+d+1 ∧ Same Z X (x+d) ∧ Slide p.down Z a d (x+1) := by
  have u := t.slide.source p.down_same
  have w : μ x = x+d := push_right p.left.le
  exact ⟨u.add,by rw [u.add_n,w],by rw [← w];exact u.add_same,
    u.add_span (fun l => Span.push_range p.left l)⟩

theorem keep_right (t : Saturated p X d) (u : Same Z X (x+d))
    (v : Slide p.down Z a d (x+1)) (l : a+d ≤ i)
    (w : X g i (x+d)) (lo : g < K) : Z g i (x+d) := by
  have b := loc w
  rw [← Nat.sub_add_cancel (show d ≤ i by omega)] at w
  obtain ⟨k,s,c⟩ := t.tail (by omega : a ≤ i-d) w lo
  have z := v.carry (Nat.lt_succ_self _) s
  rw [push_right (by omega : a ≤ i-d),push_right p.left.le,Nat.sub_add_cancel (by omega : d ≤ i)] at z
  exact lower z ((u.loc (by have := lt w;omega)).mpr b) c

theorem hit {v : Peak A x L a} (s : Slide v.down Z a d (x+1))
    (link : A K K.q L.q) (k : K < L) : Z K (a+d) (x+d) := by
  have early := (lt link).trans_le v.root_le
  have b : Loc A a K := by
    rcases v.root_le.eq_or_lt with rfl|u
    · exact dest link
    exact dest (trans link ((loc v.bit).source u) k.le)
  have h := s.carry (Nat.lt_succ_self _) (v.edge_iff.mpr ⟨b,k⟩)
  rw [push_at,push_right v.left.le,map_left (valid link) ((size link).trans early)] at h
  exact h

local notation "σ" => push K.q 1

theorem proxy {b : Rebase A B (σ) (a+1)}
    (t : Saturated p X d) (c : Rebase X Y (σ) (a+1))
    (lin : Linear (σ) a)
    (l : B K K.q (σ K.q))
    (s : Saturated (b.peak p.left p) Y d)
    (u : Same Z Y (σ x+d))
    (v : Slide (b.peak p.left p).down Z (σ a) d (σ x+1)) :
    Proxy t.active Z (σ) K := by
  have ax := p.left
  have ea := lin.add (Nat.le_refl _) d
  have ex := lin.add ax.le d
  constructor
  · rw [ea,ex]
    apply hit v
    · rw [Addr.q_map (pos p.bit)];exact l
    exact (map_up b.mono _).lt_of_ne fun e => (lt l).ne
      ((congrArg Addr.q e).trans (Addr.q_map (pos p.bit)))
  intro k i h z
  obtain ⟨w,lo⟩ := (t.active.right_iff h).mp z
  constructor
  · have a' := c.injects.apply w
    rw [ex] at a' ⊢
    exact s.keep_right u v (by rw [← ea];exact b.mono.monotone h) a' (Addr.strict c.mono lo)
  · have y := Addr.old_below (d:=1) (valid p.bit) (valid w) le_rfl (pos p.bit) lo
    rcases Addr.lip_cases (h:=K) (a:=K.q) with z|⟨_,_,z,_⟩
    · rwa [z] at y
    have j := t.degree
    rw [z,Addr.deg_tip] at j
    omega

end Saturated

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Saturated.proxy
