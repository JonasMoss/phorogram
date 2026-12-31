import MenuOrder.Slopes

/-! # Moving the knot in the bump

Either one knot x of an optimal histogram near 0 is almost the lowest place nearby, or some knots can be
replaced by one new knot that lowers the cost by a multiple of h (`Fit.gain`). -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

variable {b E : ℝ → ℝ → ℝ} {G W : ℝ → ℝ} {R ζ μ ε : ℝ} {K T : Set ℝ}

/-- When the noise has fallen below a barrier, there is a first place where it did, with an
overshoot of at most h plus o to the right and h plus o' to the left. -/
structure Cross (W : ℝ → ℝ) (h o o' : ℝ) : Prop where
  right : ∀ g e, |g| ≤ 1 → |e| ≤ 1 → g < e → h + 10^7*(e-g) ≤ W g - W e →
    ∃ x, g < x ∧ x ≤ e ∧ h + 10^7*(x-g) ≤ W g - W x ∧ W g - W x ≤ 2*h + o + 10^7*(x-g)
  left : ∀ g e, |g| ≤ 1 → |e| ≤ 1 → e < g → h + 10^7*(g-e) ≤ W g - W e →
    ∃ x, x < g ∧ e ≤ x ∧ h + 10^7*(g-x) ≤ W g - W x ∧ W g - W x ≤ 2*h + o' + 10^7*(g-x)

theorem Cross.flip {h o o' : ℝ} (H : Cross W h o o') : Cross (fun s => W (-s)) h o' o where
  right g e hg he h1 h2 := by
    obtain ⟨x, x1, x2, x3, x4⟩ := H.left (-g) (-e) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by linarith) (by rwa [neg_sub_neg])
    refine ⟨-x, by linarith, by linarith, ?_, ?_⟩ <;> rw [neg_neg] <;> linarith
  left g e hg he h1 h2 := by
    obtain ⟨x, x1, x2, x3, x4⟩ := H.right (-g) (-e) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by linarith) (by rwa [neg_sub_neg])
    refine ⟨-x, by linarith, by linarith, ?_, ?_⟩ <;> rw [neg_neg] <;> linarith

/-- The noise term when the inner end of a long bin moves by at most d. -/
theorem far_noise {l l' d w v x : ℝ} (hl : 9/10 ≤ l) (hl2 : l ≤ 8/5) (hl' : 7/10 ≤ l')
    (hd : |l'-l| ≤ d) (hw : w ≤ v) (hv : v ≤ 2) (hx : x ≤ 1/2000) (hx0 : -(1/10^10) ≤ x)
    (hw0 : 1/1000-1/10^10 ≤ w) :
    (w-x)^2/l' + (v-w)/1700 ≤ (v-x)^2/l + 7*d := by
  have h0 : 0 < l := by linarith
  have h0' : 0 < l' := by linarith
  have e1 : (w-x)^2 ≤ 41/10 := by nlinarith
  have e2 : (w-x)^2/l' - (w-x)^2/l = (w-x)^2*(l-l')/(l*l') := by field_simp
  have e3 : (w-x)^2*(l-l')/(l*l') ≤ 7*d := by
    have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
    have h1 : l-l' ≤ d := by linarith [(abs_le.1 hd).1]
    have h2 : 63/100 ≤ l*l' := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (w-x)^2*d := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 41/10*d := mul_le_mul_of_nonneg_right e1 hd0
      _ ≤ 7*d*(63/100) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have e4 : (v-w)/1700 ≤ ((v-x)^2 - (w-x)^2)/l := by
    rw [le_div_iff₀ h0]
    have h1 : (v-w)*(98/10^5) ≤ (v-w)*(v+w-2*x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (v-w)/1700*l ≤ (v-w)/1700*(8/5) :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    have h3 : (v-x)^2 - (w-x)^2 = (v-w)*(v+w-2*x) := by ring
    rw [h3]; linarith
  rw [sub_div ((v-x)^2)] at e4
  linarith

/-- The noise term of the next bin inside the bump. -/
theorem near_noise {q p a y d : ℝ} (hy : 0 < y) (hq : 10^6*y ≤ q) (hd : 10^7*d ≤ y) (hd0 : 0 ≤ d)
    (hp : |p-q| ≤ d) (ha : a ≤ 1/10^6*q) (ha' : |a| ≤ 8*q) :
    (a+y)^2/p ≤ a^2/q + y/10^4 := by
  have q0 : 0 < q := by linarith
  have hp' := abs_le.1 hp
  have p1 : q/2 ≤ p := by linarith
  have p0 : 0 < p := by linarith
  have e0 : (a+y)^2 ≤ 81*q^2 := by
    have : |a+y| ≤ 9*q := by
      have := abs_add_le a y
      rw [abs_of_pos hy] at this; linarith
    calc _ = |a+y|^2 := (sq_abs _).symm
      _ ≤ (9*q)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  have e1 : (a+y)^2/p - (a+y)^2/q = (a+y)^2*(q-p)/(q*p) := by field_simp
  have e2 : (a+y)^2*(q-p)/(q*p) ≤ 162*d := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (a+y)^2*d := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 81*q^2*d := mul_le_mul_of_nonneg_right e0 hd0
      _ = 162*d*(q*(q/2)) := by ring
      _ ≤ _ := by gcongr
  have e3 : (a+y)^2/q ≤ a^2/q + 3/10^6*y := by
    rw [div_add' _ _ _ q0.ne', div_le_div_iff_of_pos_right q0]
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- One side of the argument: the noise hardly rises from g to the other knots of the bump. -/
theorem Fit.move (H : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) {A g g' A' : ℝ} (ha : Around K W A g g' A')
    (hl : ∀ q ∈ K, g ≤ q → q ≤ g' → W q - W g ≤ 1/10^6*(q-g)) {h o e d : ℝ} (hh : 0 < h)
    (ho : 0 ≤ o) (hd : d = |e-g|) (hd4 : d ≤ 1/4)
    (hc : ∃ x δ, δ = |x-g| ∧ δ ≤ d ∧ h + 10^7*δ ≤ W g - W x ∧ W g - W x ≤ 2*h + o + 10^7*δ)
    (hv : 10^12*(h+o) + 10^19*d ≤ W g - W e) :
    ∃ Q ∈ K, ∃ x, A < x ∧ x < Q ∧ cost b W A x + cost b W x Q + h/10^4 ≤ E A Q := by
  have st := H.steep hb hW hs ha
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs
  obtain ⟨hA, hg, hg', hA', hle, A1, A2, g1, g2, gapA, gapA', lenA, lenA', wA, wA', wg, wg'⟩ := ha
  obtain ⟨mA, -⟩ := H.mem hA
  obtain ⟨-, mA'⟩ := H.mem hA'
  have wA0 := hW.floor A (abs_le.2 ⟨mA, by linarith⟩)
  have wA0' := hW.floor A' (abs_le.2 ⟨by linarith, mA'⟩)
  -- the left bin, for a new knot x at distance δ
  have left {x δ : ℝ} (h1 : δ = |x-g|) (h2 : δ ≤ 1/4) (h3 : W x ≤ W g) :
      cost b W A x + (W g - W x)/1700 ≤ E A g + 11*δ := by
    have hx := abs_le.1 (h1 ▸ le_rfl : |x-g| ≤ δ)
    have δ0 : 0 ≤ δ := h1 ▸ abs_nonneg _
    have wx := hW.high x (abs_le.2 ⟨by linarith, by linarith⟩)
    have e1 := far_noise (l := g-A) (l' := x-A) (d := δ) (w := W x) (v := W g) (x := W A)
      (by linarith) (by linarith) (by linarith) (by rw [sub_sub_sub_cancel_right]; exact h1.ge) h3 wg
      wA (by linarith) (by linarith)
    have e2 := H.low A hA g hg (by linarith) A g le_rfl (by linarith) le_rfl gapA
    have e3 : b A x ≤ b A g + 4*δ := by
      rcases le_total x g with h4 | h4
      · have := hb.mono A A x g mA le_rfl (by linarith) h4 (by linarith)
        linarith
      · have := hb.right A g x mA (by linarith) h4 (by linarith)
        have h5 : (x-A+ε)^2 ≤ 4 := by nlinarith
        have h6 : (x-g)*(x-A+ε)^2 ≤ (x-g)*4 := mul_le_mul_of_nonneg_left h5 (by linarith)
        linarith
    unfold cost
    linarith
  have d0 : 0 ≤ d := hd ▸ abs_nonneg _
  have y0 : 0 < W g - W e := by linarith
  have he := abs_le.1 (hd ▸ le_rfl : |e-g| ≤ d)
  rcases le_or_gt (10^5*(g'-g)) (W g - W e) with hw | hw
  · -- all knots of the bump are replaced by e
    refine ⟨A', hA', e, by linarith, by linarith, ?_⟩
    have we := hW.high e (abs_le.2 ⟨by linarith, by linarith⟩)
    have e1 := left hd hd4 (by linarith)
    have e2 := far_noise (l := A'-g) (l' := A'-e) (d := d) (w := W e) (v := W g) (x := W A')
      (by linarith) (by linarith) (by linarith)
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hd.ge) (by linarith) wg wA'
      (by linarith) (by linarith)
    have e3 := H.low g hg A' hA' (by linarith) g' A' hle (by linarith) le_rfl fun k hk h1 => by
      by_contra hc'
      linarith [gapA' k hk (lt_of_not_ge hc')]
    have e4 : b e A' ≤ b g' A' + 4*(d+(g'-g)) := by
      rcases le_total g' e with h4 | h4
      · have := hb.mono g' e A' A' (by linarith) h4 (by linarith) le_rfl mA'
        linarith
      · have := hb.left e g' A' (by linarith) h4 (by linarith) mA'
        have h5 : (A'-e+ε)^2 ≤ 4 := by nlinarith
        have h6 : (g'-e)*(A'-e+ε)^2 ≤ (g'-e)*4 := mul_le_mul_of_nonneg_left h5 (by linarith)
        linarith
    have e5 := H.add A hA g hg A' hA' (by linarith) (by linarith)
    have s1 : (W A' - W e)^2 = (W e - W A')^2 := by ring
    have s2 : (W A' - W g)^2 = (W g - W A')^2 := by ring
    rw [s2] at e3
    unfold cost at e1 ⊢
    rw [s1]
    linarith
  · -- the new knot is the first place below a barrier
    obtain ⟨x, δ, hδ, hδd, x1, x2⟩ := hc
    have δ0 : 0 ≤ δ := hδ ▸ abs_nonneg _
    have hx := abs_le.1 (hδ ▸ le_rfl : |x-g| ≤ δ)
    obtain ⟨y, hy⟩ : ∃ y, y = W g - W x := ⟨_, rfl⟩
    rw [← hy] at x1 x2
    have hyw : 10^6*y < g'-g := by linarith
    have y1 : 0 < y := by linarith
    obtain ⟨Q, hQ, Q1, Q2, Q3⟩ := H.first_gt (x := g+10^6*y) hg' (by linarith)
    obtain ⟨P, P1, hP⟩ := pred_exists H.fin hg (show g < Q by linarith) hQ
    have hPQ := hP.lt
    have P2 : P ≤ g+10^6*y := by
      by_contra hc'
      linarith [Q3 P hP.l (lt_of_not_ge hc')]
    refine ⟨Q, hQ, x, by linarith, by linarith, ?_⟩
    have e1 := left hδ (by linarith) (by linarith)
    have e2 := H.low g hg Q hQ (by linarith) P Q P1 hPQ.le le_rfl hP.no
    have e3 := near_noise (q := Q-g) (p := Q-x) (a := W Q - W g) (y := y) (d := δ) y1
      (by linarith) (by linarith) δ0
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hδ.ge)
      (hl Q hQ (by linarith) Q1) (st Q hQ (by linarith) Q1)
    have e4 : b x Q ≤ b P Q + y/10^6 := by
      rcases le_total P x with h4 | h4
      · have := hb.mono P x Q Q (by linarith) h4 (by linarith) le_rfl (by linarith)
        linarith
      · have := hb.left x P Q (by linarith) h4 hPQ.le (by linarith)
        have h5 : (Q-x+ε)^2 ≤ 1/10^14 := by
          have : (Q-x+ε)^2 ≤ (1/10^7)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          norm_num at this ⊢; exact this
        have h6 : (P-x)*(Q-x+ε)^2 ≤ (2*10^6*y)*(1/10^14) :=
          mul_le_mul (by linarith) h5 (sq_nonneg _) (by linarith)
        linarith
    have e5 := H.add A hA g hg Q hQ (by linarith) (by linarith)
    have s1 : W Q - W x = W Q - W g + y := by rw [hy]; ring
    unfold cost at e1 ⊢
    rw [s1]
    rw [← hy] at e1
    linarith

set_option maxHeartbeats 800000 in
/-- **One block.** Either the cost can be lowered by h/10⁴, or a knot near 0 is almost the lowest
place nearby. -/
theorem Fit.gain (H : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) {h o o' : ℝ} (hh : 0 < h) (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (hC : Cross W h o o') :
    (∃ u ∈ K, ∃ v ∈ K, ∃ x, u < x ∧ x < v ∧ cost b W u x + cost b W x v + h/10^4 ≤ E u v) ∨
    ∃ g ∈ K, |g| ≤ 1/10^8 ∧
      (∀ s ∈ Icc (0:ℝ) (1/4), W g - (10^12*(h+o)) - 10^19*s ≤ W (g+s)) ∧
      ∀ s ∈ Icc (0:ℝ) (1/4), W g - (10^12*(h+o')) - 10^19*s ≤ W (g-s) := by
  obtain ⟨A, g, g', A', ha⟩ := H.around hb hW hs
  have main {b E : ℝ → ℝ → ℝ} {G W : ℝ → ℝ} {K T : Set ℝ} {A g g' A' o o' : ℝ}
      (H : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ) (ho : 0 ≤ o) (ho' : 0 ≤ o')
      (hC : Cross W h o o') (ha : Around K W A g g' A')
      (hl : ∀ q ∈ K, g ≤ q → q ≤ g' → W q - W g ≤ 1/10^6*(q-g)) :
      (∃ u ∈ K, ∃ v ∈ K, ∃ x, u < x ∧ x < v ∧ cost b W u x + cost b W x v + h/10^4 ≤ E u v) ∨
      ∃ g ∈ K, |g| ≤ 1/10^8 ∧
        (∀ s ∈ Icc (0:ℝ) (1/4), W g - (10^12*(h+o)) - 10^19*s ≤ W (g+s)) ∧
        ∀ s ∈ Icc (0:ℝ) (1/4), W g - (10^12*(h+o')) - 10^19*s ≤ W (g-s) := by
    by_contra hc
    rw [not_or] at hc
    have ag : |g| ≤ 1/10^8 := abs_le.2 ⟨ha.g1, ha.le.trans ha.g2⟩
    have ag' := abs_le.1 ag
    refine hc.2 ⟨g, ha.hg, ag, fun s hs' => ?_, fun s hs' => ?_⟩
    · by_contra hv
      have s0 : 0 < s := by
        rcases hs'.1.eq_or_lt with h0 | h0
        · rw [← h0, add_zero] at hv; linarith
        · exact h0
      obtain ⟨x, x1, x2, x3, x4⟩ := hC.right g (g+s) (ag.trans (by norm_num))
        (abs_le.2 ⟨by linarith, by linarith [hs'.2]⟩) (by linarith)
        (by rw [add_sub_cancel_left]; linarith)
      obtain ⟨Q, hQ, r⟩ := H.move hb hW hs ha hl hh ho (e := g+s) (d := s)
        (by rw [add_sub_cancel_left, abs_of_pos s0]) hs'.2
        ⟨x, x-g, (abs_of_pos (by linarith)).symm, by linarith, x3, x4⟩ (by linarith)
      exact hc.1 ⟨A, ha.hA, Q, hQ, r⟩
    · by_contra hv
      have s0 : 0 < s := by
        rcases hs'.1.eq_or_lt with h0 | h0
        · rw [← h0, sub_zero] at hv; linarith
        · exact h0
      obtain ⟨x, x1, x2, x3, x4⟩ := hC.left g (g-s) (ag.trans (by norm_num))
        (abs_le.2 ⟨by linarith [hs'.2], by linarith⟩) (by linarith)
        (by rw [sub_sub_cancel]; linarith)
      obtain ⟨Q, hQ, r⟩ := H.move hb hW hs ha hl hh ho' (e := g-s) (d := s)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos s0]) hs'.2
        ⟨x, g-x, by rw [abs_sub_comm, abs_of_pos (by linarith)], by linarith, x3, x4⟩
        (by linarith)
      exact hc.1 ⟨A, ha.hA, Q, hQ, r⟩
  rcases H.level hb hs ha with hl | hl
  · exact main H hb hW ho ho' hC ha hl
  · rcases main H.flip hb.flip hW.flip ho' ho hC.flip ha.flip fun q hq h1 h2 => by
        have := hl (-q) hq (by linarith) (by linarith)
        rw [neg_neg]; linarith with h1 | h1
    · obtain ⟨u, hu, v, hv, x, h1, h2, h3⟩ := h1
      rw [cost_flip, cost_flip] at h3
      exact .inl ⟨-v, hv, -u, hu, -x, by linarith, by linarith, by linarith⟩
    · obtain ⟨g, hg, h1, h2, h3⟩ := h1
      refine .inr ⟨-g, hg, by rwa [abs_neg], fun s hs' => ?_, fun s hs' => ?_⟩
      · have := h3 s hs'
        rw [show -(g-s) = -g+s by ring] at this; exact this
      · have := h2 s hs'
        rw [show -(g+s) = -g-s by ring] at this; exact this

end OracleCount.MenuOrder
