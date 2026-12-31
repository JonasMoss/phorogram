import MenuOrder.Shape

/-! # Slopes between the knots in the bump

At a knot of an optimal histogram the slope of the noise changes by at most the variation of the
density over the two bins. The bump is very short, so all slopes inside it are nearly equal. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

variable {b E : ℝ → ℝ → ℝ} {G W : ℝ → ℝ} {R ζ μ ε : ℝ} {K T : Set ℝ}

/-- Neighbouring knots. -/
structure Next (K : Set ℝ) (u v : ℝ) : Prop where
  l : u ∈ K
  r : v ∈ K
  lt : u < v
  no : ∀ k ∈ K, u < k → v ≤ k

theorem pred_exists (hK : K.Finite) {a p : ℝ} (ha : a ∈ K) (h : a < p) (hp : p ∈ K) :
    ∃ k, a ≤ k ∧ Next K k p := by
  obtain ⟨k, ⟨hk, hkx⟩, hm⟩ := (hK.subset (inter_subset_left (t := Iio p))).exists_maximal
    ⟨a, ha, h⟩
  refine ⟨k, ?_, hk, hp, hkx, fun j hj hkj => ?_⟩
  · by_contra hc
    exact hc (hm ⟨ha, h⟩ (le_of_not_ge hc))
  · by_contra hc
    exact (hm ⟨hj, lt_of_not_ge hc⟩ hkj.le).not_gt hkj

/-- Induction along the knots after a. -/
theorem knot_induction (hK : K.Finite) {a : ℝ} (ha : a ∈ K) {P : ℝ → Prop} (h0 : P a)
    (h1 : ∀ p q, a ≤ p → Next K p q → P p → P q) : ∀ q ∈ K, a ≤ q → P q := by
  have key : ∀ N : ℕ, ∀ q ∈ K, a ≤ q → (K ∩ Iio q).ncard = N → P q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro q hq haq hN
      rcases haq.eq_or_lt with rfl | haq
      · exact h0
      · obtain ⟨p, hp, hn⟩ := pred_exists hK ha haq hq
        refine h1 p q hp hn (ih _ ?_ p hn.l hp rfl)
        rw [← hN]
        refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, lt_trans hx.2 hn.lt⟩, fun hc => ?_⟩
          (hK.subset inter_subset_left)
        exact lt_irrefl p (hc ⟨hn.l, hn.lt⟩).2
  exact fun q hq h => key _ q hq h rfl

/-- A bound for the slopes of all bins bounds the slope of a chord. -/
theorem chord_le (hK : K.Finite) {a V : ℝ} (ha : a ∈ K) {w : ℝ → ℝ} {B : ℝ}
    (h : ∀ p q, a ≤ p → q ≤ B → Next K p q → w q - w p ≤ V*(q-p)) :
    ∀ q ∈ K, a ≤ q → q ≤ B → w q - w a ≤ V*(q-a) := by
  refine knot_induction hK ha (fun _ => by simp) fun p q hp hn ih hq => ?_
  have h1 := h p q hp hq hn
  have h2 := ih (hn.lt.le.trans hq)
  linarith

theorem Fit.kink (h : Fit b W K T E R μ) (hb : Bias b G R ε) {u v w : ℝ} (h1 : Next K u v)
    (h2 : Next K v w) : |(W w - W v)/(w-v) - (W v - W u)/(v-u)| ≤ G w - G u := by
  have huv := h1.lt
  have hvw := h2.lt
  have mu := (h.mem h1.l).1
  have mw := (h.mem h2.r).2
  have e1 := h.low u h1.l v h1.r huv u v le_rfl huv.le le_rfl h1.no
  have e2 := h.low v h2.l w h2.r hvw v w le_rfl hvw.le le_rfl h2.no
  have e3 := h.add u h1.l v h1.r w h2.r huv hvw
  have e4 := h.opt u h1.l w h2.r _ (huv.trans hvw)
    (.bin (h.sub h1.l) (h.sub h2.r) (huv.trans hvw))
  have e5 := hb.merge u v w mu huv hvw mw
  have e6 := (hb.incr u w mu (huv.trans hvw).le mw).1
  have x0 : 0 < v-u := by linarith
  have y0 : 0 < w-v := by linarith
  have z0 : 0 < w-u := by linarith
  have e7 : (W v - W u)^2/(v-u) + (W w - W v)^2/(w-v) - (W w - W u)^2/(w-u) =
      (v-u)*(w-v)/(w-u)*((W w - W v)/(w-v) - (W v - W u)/(v-u))^2 := by
    field_simp
    ring
  have e8 : (v-u)*(w-v)/(w-u)*((W w - W v)/(w-v) - (W v - W u)/(v-u))^2 ≤
      (v-u)*(w-v)/(w-u)*(G w - G u)^2 := by
    unfold cost at e4; linarith
  have e9 := le_of_mul_le_mul_left e8 (by positivity)
  exact abs_le_of_sq_le_sq e9 e6

/-- The slopes of two bins differ by at most twice the variation between them. -/
theorem Fit.slopes (h : Fit b W K T E R μ) (hb : Bias b G R ε) {u v : ℝ} (h1 : Next K u v) :
    ∀ p q, v ≤ p → Next K p q →
      |(W q - W p)/(q-p) - (W v - W u)/(v-u)| ≤ (G q - G u) + (G p - G v) := by
  suffices ∀ p ∈ K, v ≤ p → ∀ q, Next K p q →
      |(W q - W p)/(q-p) - (W v - W u)/(v-u)| ≤ (G q - G u) + (G p - G v) from
    fun p q hp hn => this p hn.l hp q hn
  refine knot_induction h.fin h1.r (fun q hn => ?_) fun p q hp hn ih r hr => ?_
  · have := h.kink hb h1 hn
    linarith
  · have e1 := ih q hn
    have e2 := h.kink hb hn hr
    have := abs_sub_le ((W r - W q)/(r-q)) ((W q - W p)/(q-p)) ((W v - W u)/(v-u))
    linarith

theorem Around.flip {A g g' A' : ℝ} (h : Around K W A g g' A') :
    Around {t | -t ∈ K} (fun s => W (-s)) (-A') (-g') (-g) (-A) where
  hA := by simpa using h.hA'
  hg := by simpa using h.hg'
  hg' := by simpa using h.hg
  hA' := by simpa using h.hA
  le := by linarith [h.le]
  A1 := by linarith [h.A2]
  A2 := by linarith [h.A1]
  g1 := by linarith [h.g2]
  g2 := by linarith [h.g1]
  gapA k hk h1 := by linarith [h.gapA' (-k) hk (by linarith)]
  gapA' k hk h1 := by linarith [h.gapA (-k) hk (by linarith)]
  lenA := by linarith [h.lenA']
  lenA' := by linarith [h.lenA]
  wA := by simpa using h.wA'
  wA' := by simpa using h.wA
  wg := by simpa using h.wg'
  wg' := by simpa using h.wg

theorem Around.next {A g g' A' : ℝ} (ha : Around K W A g g' A') :
    Next K A g := ⟨ha.hA, ha.hg, by linarith [ha.A1, ha.g1], ha.gapA⟩

/-- Slopes from the first knot of the bump. -/
theorem Fit.steep (h : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) {A g g' A' : ℝ} (ha : Around K W A g g' A') :
    ∀ q ∈ K, g ≤ q → q ≤ g' → |W q - W g| ≤ 8*(q-g) := by
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs
  have n0 := ha.next
  obtain ⟨mA, -⟩ := h.mem ha.hA
  obtain ⟨-, mg⟩ := h.mem ha.hg'
  have hA := ha.A1
  have hg := ha.g1
  have hgg := ha.le
  have hg2 := ha.g2
  have hlen := ha.lenA
  have wA := hW.floor A (abs_le.2 ⟨mA, by linarith⟩)
  have wg := hW.high g (abs_le.2 ⟨by linarith, by linarith⟩)
  have wA1 := ha.wA
  have wg1 := ha.wg
  have hl : 0 < g-A := by linarith
  have s1 : (W g - W A)/(g-A) ≤ 3 := by rw [div_le_iff₀ hl]; linarith
  have s0 : 0 ≤ (W g - W A)/(g-A) := div_nonneg (by linarith) hl.le
  have key : ∀ p q, g ≤ p → q ≤ g' → Next K p q → |(W q - W p)/(q-p)| ≤ 8 := by
    intro p q hp hq hn
    have e1 := abs_le.1 (h.slopes hb n0 p q hp hn)
    have hpq := hn.lt
    have e2 := (hb.incr A q mA (by linarith) (by linarith)).2
    have e3 := (hb.incr g p (by linarith) hp (by linarith)).2
    exact abs_le.2 ⟨by linarith [e1.1], by linarith [e1.2]⟩
  intro q hq h1 h2
  have up := chord_le h.fin ha.hg (w := W) (V := 8) (B := g') (fun p q hp hq hn => by
    have := (abs_le.1 (key p q hp hq hn)).2
    rwa [div_le_iff₀ (sub_pos.2 hn.lt)] at this) q hq h1 h2
  have dn := chord_le h.fin ha.hg (w := fun s => -W s) (V := 8) (B := g') (fun p q hp hq hn => by
    have := (abs_le.1 (key p q hp hq hn)).1
    rw [le_div_iff₀ (sub_pos.2 hn.lt)] at this
    linarith) q hq h1 h2
  exact abs_le.2 ⟨by linarith, up⟩

/-- Seen from the first or from the last knot of the bump, the noise hardly rises. -/
theorem Fit.level (h : Fit b W K T E R μ) (hb : Bias b G R ε)
    (hs : Sizes R ζ μ ε) {A g g' A' : ℝ} (ha : Around K W A g g' A') :
    (∀ q ∈ K, g ≤ q → q ≤ g' → W q - W g ≤ 1/10^6*(q-g)) ∨
      ∀ q ∈ K, g ≤ q → q ≤ g' → W q - W g' ≤ 1/10^6*(g'-q) := by
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs
  have hg := ha.g1
  have hg2 := ha.g2
  rcases ha.le.eq_or_lt with e | hlt
  · left
    intro q _ h1 h2
    have : q = g := le_antisymm (by linarith) h1
    simp [this]
  obtain ⟨v, hv, v1, v2, v3⟩ := h.first_gt ha.hg' hlt
  have n0 : Next K g v := ⟨ha.hg, hv, v2, v3⟩
  have key : ∀ p q, g ≤ p → q ≤ g' → Next K p q →
      |(W q - W p)/(q-p) - (W v - W g)/(v-g)| ≤ 1/10^6 := by
    intro p q hp hq hn
    have hpq := hn.lt
    rcases hp.eq_or_lt with rfl | hp
    · have : q = v := le_antisymm (hn.no v hv v2) (v3 q hn.r hpq)
      rw [this, sub_self, abs_zero]; positivity
    · have h1 := v3 p hn.l hp
      have e1 := h.slopes hb n0 p q h1 hn
      have e2 := (hb.incr g q (by linarith) (by linarith) (by linarith)).2
      have e3 := (hb.incr v p (by linarith) h1 (by linarith)).2
      linarith
  rcases le_total ((W v - W g)/(v-g)) 0 with h0 | h0
  · left
    refine chord_le h.fin ha.hg fun p q hp hq hn => ?_
    have := (abs_le.1 (key p q hp hq hn)).2
    rw [← div_le_iff₀ (sub_pos.2 hn.lt)]; linarith
  · right
    intro q hq h1 h2
    have := chord_le h.fin hq (w := fun s => -W s) (V := 1/10^6) (B := g')
      (fun p r hp hr hn => by
        have := (abs_le.1 (key p r (h1.trans hp) hr hn)).1
        have h3 : -(1/10^6) ≤ (W r - W p)/(r-p) := by linarith
        rw [le_div_iff₀ (sub_pos.2 hn.lt)] at h3
        linarith) g' ha.hg' h2 le_rfl
    linarith

end OracleCount.MenuOrder
