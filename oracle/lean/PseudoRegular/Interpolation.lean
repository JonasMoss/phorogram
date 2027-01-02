module

public import PseudoRegular.Regions
import Mathlib.Tactic

/-! Extend a displacement of breakpoints by linear interpolation inside each run. -/

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {x d : ℝ}

def blend (g : ℝ → ℝ) (x d : ℝ) (m n : ℕ) : ℝ :=
  (n * g (x - m*d) + m * g (x + n*d)) / (m + n)

open Classical in
def warp (B : Bins) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : Interior B x then
    blend g x h.choose (countToEnd B x (-h.choose)) (countToEnd B x h.choose)
  else g x

theorem warp_link (hb : FreePartition B) (h : Linked B x d) (g : ℝ → ℝ) :
    warp B g x = blend g x d (countToEnd B x (-d)) (countToEnd B x d) := by
  have hi : Interior B x := ⟨d,h⟩
  rw [warp, dite_eq_left hi, Linked.unique hi.choose_spec hb h]

theorem warp_boundary (h : ¬ Interior B x) (g : ℝ → ℝ) : warp B g x = g x := by
  rw [warp, dite_eq_right h]

theorem warp_pair (hb : FreePartition B) (h : Linked B x d) (g : ℝ → ℝ) :
    2 * warp B g x - warp B g (x+d) = warp B g (x-d) := by
  have hd := (h.bounds hb).2.2.ne'
  have hi : Interior B x := ⟨d,h⟩
  let m := countToEnd B (x-d) (-d)
  let n := countToEnd B (x+d) d
  have hm : countToEnd B x (-d) = m+1 := by
    simpa only [sub_eq_add_neg,m] using count_step hb hi (neg_ne_zero.mpr hd)
  have hn : countToEnd B x d = n+1 := count_step hb hi hd
  have hl : warp B g (x-d) = blend g (x-d) d m (n+1+1) := by
    by_cases a : Interior B (x-d)
    · rw [warp_link hb (h.left hb a), count_step hb a hd, sub_add_cancel, hn]
    · have em : m = 0 := count_zero a _
      rw [warp_boundary a, em, blend]
      push_cast
      field_simp
      ring_nf
  have hr : warp B g (x+d) = blend g (x+d) d (m+1+1) n := by
    by_cases a : Interior B (x+d)
    · rw [warp_link hb (h.right hb a), count_step hb a (neg_ne_zero.mpr hd),
        ← sub_eq_add_neg, add_sub_cancel_right, hm]
    · have en : n = 0 := count_zero a _
      rw [warp_boundary a, en, blend]
      push_cast
      field_simp
      ring_nf
  rw [hl, hr, warp_link hb h, hm, hn]
  unfold blend
  push_cast
  ring_nf

theorem runs_warp_le (hb : FreePartition B) (g : ℝ → ℝ) :
    runs (B.image fun e => (warp B g e.1, warp B g e.2)) ≤ runs B := by
  apply runs_image_le
  rintro ⟨a,b⟩ he hp
  have h : Linked B a (b-a) := by
    unfold Linked
    rw [show a-(b-a) = 2*a-b by ring, add_sub_cancel]
    exact ⟨hp,he⟩
  have hw := warp_pair hb h g
  rw [add_sub_cancel, show a-(b-a) = 2*a-b by ring] at hw
  exact Prod.ext hw rfl

end OracleCount.PseudoRegular
