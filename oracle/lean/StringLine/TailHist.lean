module

public import StringLine.Tail

/-! # The histogram in a tail of the density

The histogram differs from the slope by kε/|I| on a bin I, with k = 0 on a bin where the string
turns the same way at both ends. In a tail the other bins are short only if the noise is large
(`hist_excess`). The one exception is the last bin when it starts at a lower vertex. The
square of its excess is paid for by the noise, up to 2εK (`last_bin`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {m : ℕ} {ε h l u x y z p c d K : ℝ} {L U S s H F f R Q : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w : ℕ → ℝ} {A : Set ℝ}

namespace Drawn

/-- A run of smaller slopes that ends at an upper vertex p to the right of c. -/
theorem flank_left (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) {i : ℕ} (hi : i+1 < m) (hc : c < t (i+1))
    (hS : S (t (i+1)) = U (t (i+1)) + ε) : ∃ y ∈ Ico c (t (i+1)),
      (f (t (i+1)) - w i)*(t (i+1) - y) ≤ E y (t (i+1)) - if y = c then 0 else 2*ε := by
  have hlt := hD.taut.lt i (by omega)
  let x := max ((c+t (i+1))/2) (t i)
  have hx1 : c < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx2 : x < t (i+1) := max_lt (by linarith) hlt
  obtain ⟨y, r, hy, -, -, hr, hch, h1, -⟩ := hD.run_down hl (i := i) (x := x) (by omega)
    ⟨le_max_right _ _, hx2⟩ hx1
  have hyp : y < t (i+1) := hy.2.trans_lt hx2
  have g1 := hch y (t (i+1)) le_rfl hyp.le hr
  have g2 := hE.below y hy.1 (t (i+1)) hc.le hyp.le
  have g3 := hf.lo y (t (i+1)) hy.1 hyp.le
  have hε := hE.pos
  refine ⟨y, ⟨hy.1, hyp⟩, ?_⟩
  split_ifs with h2
  · have h3 := hE.order y
    rcases h1 with h1 | ⟨-, h1⟩ <;> linarith
  · rcases h1 with h1 | ⟨h1, -⟩
    · linarith
    · exact (h2 h1).elim

/-- A run of larger slopes that starts at an upper vertex r to the right of c. -/
theorem flank_right (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) {i : ℕ} (hi : i+1 < m) (hc : c < t (i+1))
    (hS : S (t (i+1)) = U (t (i+1)) + ε) : ∃ z > t (i+1),
      (w (i+1) - f (t (i+1)))*(z - t (i+1)) ≤ E (t (i+1)) z - ε := by
  obtain ⟨y, z, hy, hz, -, -, hch, -, -, h2⟩ := hD.run_up hl hi
    ⟨le_rfl, hD.taut.lt (i+1) hi⟩ hc
  have g1 := hch (t (i+1)) z hy.2 hz.le le_rfl
  have g2 := hE.above (t (i+1)) hc.le z (hc.trans hz).le hz.le
  have g3 := hf.hi (t (i+1)) z hc.le hz.le
  refine ⟨z, hz, ?_⟩
  have hε := hE.pos
  rcases h2 with ⟨-, h2⟩ | h2 <;> linarith

/-- From an error on a flank to the length of the bin: a bin of length a next to a flank of
length b, with e the error there. -/
theorem flank_len {a b e ε k r : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hk : 0 < k)
    (h : k*ε*b < e*a) (he : k*ε ≤ e) (hr : e ≤ r*(a+b)) : k*ε/a ≤ 2*r := by
  have h1 : 0 < e := lt_of_lt_of_le (by positivity) he
  have h2 : k*ε*(a+b) ≤ 2*e*a := by nlinarith
  have h3 : k*ε*(a+b) ≤ 2*r*a*(a+b) := by nlinarith
  rw [div_le_iff₀ ha]
  exact le_of_mul_le_mul_right h3 (by linarith)

/-- A bin that starts at an upper vertex and does not end at one is short only if the noise is
large. -/
theorem peak_bin (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) {j : ℕ} (hi : j+1 < m) (hx : x ∈ Ico (t (j+1)) (t (j+1+1)))
    (hc : c < t (j+1)) (hA : x ∈ A) (h1 : w j < w (j+1)) (h2 : S (t (j+1)) = U (t (j+1)) + ε)
    (h3 : S (t (j+1+1)) ≤ L (t (j+1+1))) :
    ε/(t (j+1+1) - t (j+1)) ≤ 4*R x + 4*ε/(x-c) := by
  have hε := hE.pos
  have hR := hE.R0 x
  have ha := hD.len_pos hi
  have hlt := (hD.taut.lt _ hi).le
  have hxc : 0 < x-c := by linarith [hx.1]
  have hq' : 0 ≤ 4*ε/(x-c) := by positivity
  have hrise := hD.rise hi
  have hab := hE.above (t (j+1)) hc.le (t (j+1+1)) (hc.le.trans hlt) hlt
  have hfhi := hf.hi (t (j+1)) (t (j+1+1)) hc.le hlt
  have hE2 := hE.near (t (j+1)) hc.le (t (j+1+1)) (hD.taut.lt _ hi) _ ⟨le_rfl, hlt⟩ _ ⟨hlt, le_rfl⟩ x
    ⟨hx.1, hx.2.le⟩ hA
  obtain ⟨y, hy, h5⟩ := hD.flank_left hE hf hl hi hc h2
  have hnear := hE.near y hy.1 (t (j+1+1)) (by linarith [hy.2]) y ⟨le_rfl, by linarith [hy.2]⟩ (t (j+1))
        ⟨hy.2.le, by linarith⟩ x ⟨hy.2.le.trans hx.1, hx.2.le⟩ hA
  have hab' : t (j+1+1) - y = (t (j+1+1) - t (j+1)) + (t (j+1) - y) := by ring
  rw [hab'] at hnear
  have hxa : x - c ≤ (t (j+1+1) - t (j+1)) + (t (j+1) - c) := by linarith [hx.2]
  have hb : 0 < t (j+1) - y := by linarith [hy.2]
  have hy1 := hy.1
  generalize t (j+1+1) - t (j+1) = a at *
  generalize hbe : t (j+1) - y = b at *
  generalize E (t (j+1)) (t (j+1+1)) = e at *
  generalize E y (t (j+1)) = e' at *
  generalize f (t (j+1)) = g at *
  rcases le_or_gt (ε/2) e with h4 | h4
  · have h6 := hE2 h4
    have h7 : ε/a ≤ 2*R x := by rw [div_le_iff₀ ha]; linarith
    linarith
  have h6 : (w (j+1) - g)*a ≤ -(ε/2) := by linarith
  have h7 : (g - w j)*b ≤ e' := by
    refine h5.trans ?_
    split_ifs <;> linarith
  have h8 : 1/2*ε*b < e'*a := by
    have g1 : (g - w (j+1))*b*a < (g - w j)*b*a := by gcongr
    have g2 : (g - w j)*b*a ≤ e'*a := by gcongr
    have g3 : (w (j+1) - g)*a*b ≤ -(ε/2)*b := by gcongr
    linarith
  rcases le_or_gt (1/2*ε) e' with h9 | h9
  · have g2 := flank_len ha hb hε (by norm_num : (0:ℝ) < 1/2) h8 h9 (hnear (by linarith))
    have g3 : 1/2*ε/a = ε/a/2 := by ring
    linarith
  · -- the flank starts at c
    have hgw : 0 < g - w j := by
      have : w (j+1) - g < 0 := by
        by_contra! g2
        have := mul_nonneg g2 ha.le
        linarith
      linarith
    have g1 : y = c := by
      by_contra g1
      rw [ite_eq_right g1] at h5
      have := mul_pos hgw hb
      linarith
    have g2 : b < a := by
      have g3 : e'*a < 1/2*ε*a := by gcongr
      have g4 : 1/2*ε*b < 1/2*ε*a := h8.trans g3
      exact lt_of_mul_lt_mul_left g4 (by positivity)
    have g4 : ε/a ≤ 4*ε/(x-c) := by
      rw [div_le_div_iff₀ ha hxc]
      have : x - c ≤ 4*a := by rw [← g1, hbe] at hxa; linarith
      calc ε*(x-c) ≤ ε*(4*a) := by gcongr
        _ = _ := by ring
    linarith

/-- A bin that starts at a lower vertex and ends at an upper one is short only if the noise is
large. -/
theorem dip_bin (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) {i : ℕ} (hi : i+1 < m) (hx : x ∈ Ico (t i) (t (i+1)))
    (hc : c < t i) (hA : x ∈ A) (h1 : w i < w (i+1)) (h2 : S (t i) = L (t i) - ε)
    (h3 : S (t (i+1)) = U (t (i+1)) + ε) : ε/(t (i+1) - t i) ≤ 2*R x := by
  have hi' : i < m := by omega
  have hε := hE.pos
  have ha := hD.len_pos hi'
  have hlt := (hD.taut.lt i hi').le
  have hrise := hD.rise hi'
  have hbe := hE.below (t i) hc.le (t (i+1)) (hc.le.trans hlt) hlt
  have hflo := hf.lo (t i) (t (i+1)) hc.le hlt
  have hE2 := hE.near (t i) hc.le (t (i+1)) (hD.taut.lt i hi') _ ⟨le_rfl, hlt⟩ _ ⟨hlt, le_rfl⟩ x
    ⟨hx.1, hx.2.le⟩ hA
  obtain ⟨z, hz, h5⟩ := hD.flank_right hE hf hl hi (hc.trans_le hlt) h3
  have hnear := hE.near (t i) hc.le z (by linarith) (t (i+1)) ⟨hlt, hz.le⟩ z ⟨by linarith, le_rfl⟩ x
      ⟨hx.1, by linarith [hx.2]⟩ hA
  rw [show z - t i = (t (i+1) - t i) + (z - t (i+1)) by ring] at hnear
  have hb : 0 < z - t (i+1) := by linarith
  generalize t (i+1) - t i = a at *
  generalize z - t (i+1) = b at *
  generalize E (t i) (t (i+1)) = e at *
  generalize E (t (i+1)) z = e' at *
  generalize f (t (i+1)) = g at *
  rcases le_or_gt ε e with h4 | h4
  · have h6 := hE2 (by linarith)
    have h7 : ε/a ≤ R x := by rw [div_le_iff₀ ha]; linarith
    linarith [hE.R0 x]
  have h6 : ε < (w i - g)*a := by linarith
  have hgw : 0 < w i - g := pos_of_mul_pos_left (hε.trans h6) ha.le
  have h8 : 1*ε*b < e'*a := by
    have g1 : (w i - g)*b*a < (w (i+1) - g)*b*a := by gcongr
    have g2 : (w (i+1) - g)*b*a ≤ (e' - ε)*a := by gcongr
    have g3 : ε*b < (w i - g)*a*b := by gcongr
    have g4 := mul_pos hε ha
    linarith
  have h9 : 1*ε ≤ e' := by
    have := mul_pos (hgw.trans (by linarith : w i - g < w (i+1) - g)) hb
    linarith
  have g2 := flank_len ha hb hε one_pos h8 h9 (hnear (by linarith))
  rwa [one_mul] at g2

/-- **The excess of a bin in the tail.** -/
theorem hist_excess (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) {i : ℕ} (hi : i < m) (hx : x ∈ Ico (t i) (t (i+1))) (hc : c < x)
    (hA : x ∈ A) : |excess ε m t w i| ≤ 8*R x + 8*ε/(x-c) ∨
      (i+1 = m ∧ c < t i ∧ S (t i) = L (t i) - ε ∧ |excess ε m t w i| = ε/(t (i+1) - t i)) := by
  have hT := hD.taut
  have hε := hE.pos
  have hR := hE.R0 x
  have ha := hD.len_pos hi
  have hxc : 0 < x-c := by linarith
  have hq : 0 ≤ 8*ε/(x-c) := by positivity
  have hq' : 0 ≤ 4*ε/(x-c) := by positivity
  have habs : |excess ε m t w i| = |topR w m i + topL w i| * (ε/(t (i+1) - t i)) := by
    rw [excess, mul_div_assoc, abs_mul, abs_of_pos (div_pos hε ha)]
  have hk2 : |topR w m i + topL w i| ≤ 2 := by
    rcases hD.right_cases hi with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;>
    rcases hD.left_cases hi with ⟨_, h4, _⟩ | ⟨_, h4, _⟩ | ⟨_, h4, _⟩ <;> rw [h2, h4] <;> norm_num
  -- it is enough to bound ε over the length
  have enough (h1 : ε/(t (i+1) - t i) ≤ 4*R x + 4*ε/(x-c)) :
      |excess ε m t w i| ≤ 8*R x + 8*ε/(x-c) := by
    rw [habs]
    have h2 : 0 ≤ ε/(t (i+1) - t i) := by positivity
    calc _ ≤ 2*(ε/(t (i+1) - t i)) := by gcongr
      _ ≤ 2*(4*R x + 4*ε/(x-c)) := by gcongr
      _ = _ := by ring
  rcases le_or_gt (t i) c with h0 | h0
  · left; refine enough ?_
    have : ε/(t (i+1) - t i) ≤ 4*ε/(x-c) := by
      gcongr
      · linarith
      · linarith [hx.2]
    linarith
  -- the bin starts to the right of c
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by
    have : i ≠ 0 := fun h1 => by rw [h1, hT.zero] at h0; linarith
    omega⟩
  have zero (h1 : topR w m (j+1) + topL w (j+1) = 0) :
      |excess ε m t w (j+1)| ≤ 8*R x + 8*ε/(x-c) := by
    rw [habs, h1, abs_zero, zero_mul]; positivity
  rcases hD.right_cases hi with ⟨e1, e2, e3⟩ | ⟨e1, e2, e4, e3⟩ | ⟨e1, e2, e4, e3⟩ <;>
  rcases hD.left_cases hi with ⟨g1, -, -⟩ | ⟨-, g2, g4, g3⟩ | ⟨-, g2, g4, g3⟩
  · omega
  · exact .inl (enough (hD.peak_bin hE hf hl hi hx h0 hA g4 g3 e3.le))
  · right
    refine ⟨e1, h0, g3, ?_⟩
    rw [habs, e2, g2]; norm_num
  · omega
  · exact .inl (enough (hD.peak_bin hE hf hl hi hx h0 hA g4 g3 (by linarith)))
  · exact .inl (zero (by rw [e2, g2]; norm_num))
  · omega
  · exact .inl (zero (by rw [e2, g2]; norm_num))
  · left; refine enough ?_
    linarith [hD.dip_bin hE hf hl e1 hx h0 hA e4 g3 e3]

/-- **The last bin, when it starts at a lower vertex.** The square of its excess g = ε/|I| is at most
4(R+Q)² on I, or its integral is at most 2εK. -/
theorem last_bin (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) (hh : 0 < h) (hZ : ZoneAt f F ε h c d u K A R Q) {i : ℕ}
    (hi : i+1 = m) (hc : c < t i) (hS : S (t i) = L (t i) - ε) :
    (ε/(t (i+1) - t i))^2*(t (i+1) - t i) ≤ 2*(ε*K) ∨
      ∀ x ∈ Ico (t i) (t (i+1)), x ∈ A → (ε/(t (i+1) - t i))^2 ≤ 4*(R x + Q x)^2 := by
  have hT := hD.taut
  have hi' : i < m := by omega
  have hε := hE.pos
  have ha := hD.len_pos hi'
  have hu : t (i+1) = u := by rw [hi, hT.one]
  set a := t (i+1) - t i with haa
  have hg : ε/a ≤ w i := by
    rw [div_le_iff₀ ha, hD.rise hi', hu, hD.right, hS]
    have := hE.monoL (hu ▸ (hT.lt i hi').le : t i ≤ u)
    linarith
  have hg0 : 0 < ε/a := by positivity
  rcases le_or_gt (w i) (2*K) with h1 | h1
  · left
    calc (ε/a)^2*a = ε*(ε/a) := by field_simp
      _ ≤ ε*(2*K) := by gcongr; linarith
      _ = _ := by ring
  right
  intro x hx hA
  have hw : w i ≤ K + R x + Q x := by
    rcases le_or_gt (d-h) (t i) with h2 | h2
    · rw [← hD.slope i hi' x hx]
      exact hD.late hE hf hl hh hZ (h2.trans hx.1) (hu ▸ hx.2) hA
    · -- the bin covers [d-h,d] before u
      have hr := hZ.room
      have key : w i ≤ K := by
        rcases lt_or_ge d u with h3 | h3
        · refine hZ.avg _ fun y hy hyA => ?_
          have hyI : y ∈ Ico (t i) (t (i+1)) := ⟨h2.le.trans hy.1, by rw [hu]; linarith [hy.2]⟩
          rw [← hD.slope i hi' y hyI]
          have h4 := hD.early hE hf hl hh hZ (x := y) (by linarith [hy.1]) hy.2 (by linarith [hy.2]) hyA
          have h5 : f (y-h) ≤ f (d-2*h) := hf.anti hr (hr.trans (by linarith [hy.1])) (by linarith [hy.1])
          linarith
        · -- d is before u
          exfalso
          have h4 := hZ.drop (max c (min d u)) ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
          rw [min_eq_right h3, max_eq_right (by linarith [hu ▸ hT.lt i hi'])] at h4
          linarith
      linarith [hE.R0 x, hE.Q0 x]
  have h2 : ε/a ≤ 2*(R x + Q x) := by linarith
  calc (ε/a)^2 ≤ (2*(R x + Q x))^2 := by gcongr
    _ = _ := by ring

end Drawn
end OracleCount.StringLine
