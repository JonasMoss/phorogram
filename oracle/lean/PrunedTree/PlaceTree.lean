import PrunedTree.PlaceCut

/-! # The tree of a tame density

Let f have special places E in the sense of `TameRate.Places`. Let g be f without the zone near the poles, where f² is
the smaller term in Mₙ. The tree of g costs at most a multiple of t^(2/3) + M_m, if log n / n ≤ t ≤ 1/m. There is no
factor log n for the number of levels. The bound at each point is `place_cut`. -/

open MeasureTheory Finset
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)
open TameRate (Scaled)

variable {f : ℝ → ℝ} {E : Finset ℝ} {n m j k : ℕ} {r K t x p Y : ℝ}

/-- f without the zone. -/
def kept (f : ℝ → ℝ) (E : Finset ℝ) (r K t : ℝ) : ℝ → ℝ := ((TameRate.zone f E r K t ∪ E)ᶜ).indicator f

theorem kept_eq (h1 : x ∉ TameRate.zone f E r K t) (h2 : x ∉ E) : kept f E r K t x = f x :=
  Set.indicator_of_mem (by simpa using ⟨h1, h2⟩) _

theorem kept_zero (h : x ∈ TameRate.zone f E r K t ∨ x ∈ E) : kept f E r K t x = 0 :=
  Set.indicator_of_notMem (by simpa [or_iff_not_imp_left] using h) _

theorem kept_part (h : L2Dens f) : Part f (kept f E r K t) where
  meas := h.meas.indicator ((TameRate.zone_meas h.meas).union E.measurableSet).compl
  nonneg _ _ := Set.indicator_nonneg (fun _ _ => h.nonneg _) _
  le _ _ := Set.indicator_le_self' (fun _ _ => h.nonneg _) _

/-- The two terms of the bound that belong to p. -/
def bump (t Y p x : ℝ) : ℝ := t^2/(max |x-p| Y)^2
def thin (t p x : ℝ) : ℝ := t^(2/3:ℝ)*|x-p|^(-(14/15):ℝ)

theorem bump_nonneg : 0 ≤ bump t Y p x := by unfold bump; positivity
theorem thin_nonneg (ht : 0 ≤ t) : 0 ≤ thin t p x := by unfold thin; positivity

/-- **A cut near p.** -/
theorem place_cut (h : L2Dens f) (hE : Scaled f E r K) (hp : p ∈ E) (hn : 2 ≤ n) (hst : Real.log n / n ≤ t)
    (hm : 0 < m) (htm : t ≤ 1/(m:ℝ)) (hY : 0 < Y)
    (near : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < |x-p| → |x-p| < r → x ∉ TameRate.zone f E r K t →
      f x ^ 2 ≤ t^2/Y^2 + K^2*|x-p|^(-(2/5):ℝ))
    (bad : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < |x-p| → |x-p| < r/2 → x ∈ TameRate.zone f E r K t → ∃ Y', |x-p| ≤ Y' ∧ Y ≤ Y' ∧
      ∀ z, |z-x| ≤ |x-p|/2 → z ∉ TameRate.zone f E r K t → f z ≤ t/Y')
    (hk : k < 2^j) (hq : 8/r ≤ 2^j)
    (hc : price (kept f E r K t) n (j,k) < rest (kept f E r K t) (j,k))
    (hx : x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) (hxE : x ∉ E) (hxr : |x-p| < r/2) :
    Real.log n / n * kept f E r K t x * 2^j + (Real.log n / n * 2^j)^2 ≤
      512*K^2*(TameRate.low f m x + bump t Y p x + thin t p x) := by
  obtain ⟨-, hs, -⟩ := rate_facts hn
  have ht : 0 < t := hs.trans_le hst
  have hP : Part f (kept f E r K t) := kept_part h
  have i1 := hP.int_one h
  have i2 := hP.int_two h
  have g0 := hP.nonneg
  have hr := hE.pos
  have hK := hE.one_le
  have hKK : K ≤ K^2 := by nlinarith
  have hq0 : (0:ℝ) < 2^j := by positivity
  have h1q : 1/2^j ≤ r/8 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; rw [div_le_iff₀ hr] at hq; linarith
  have unit {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : z ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨(in_unit hk hz).1, hz.2.trans_le ?_⟩
    rw [div_le_one hq0]; exact_mod_cast hk
  have hxu := unit hx
  have hy : 0 < |x-p| := abs_pos.mpr (sub_ne_zero.mpr fun e => hxE (e ▸ hp))
  have hl : 0 ≤ TameRate.low f m x := TameRate.low_nonneg h.nonneg m x
  have hb : 0 ≤ bump t Y p x := bump_nonneg
  have hw : 0 ≤ thin t p x := thin_nonneg ht.le
  have dist {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : |z-p| < r := by
    have := abs_sub_le z x p
    linarith [near_cell hx hz]
  have gsq {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) :
      kept f E r K t z ^ 2 ≤ t^2/Y^2 + K^2*|z-p|^(-(2/5):ℝ) := by
    have hnn : 0 ≤ t^2/Y^2 + K^2*|z-p|^(-(2/5):ℝ) := by positivity
    by_cases hz2 : z ∈ TameRate.zone f E r K t ∨ z ∈ E
    · rw [kept_zero hz2]; simpa using hnn
    · push Not at hz2
      rw [kept_eq hz2.1 hz2.2]
      exact near z (unit hz) (abs_pos.mpr (sub_ne_zero.mpr fun e => hz2.2 (e ▸ hp))) (dist hz) hz2.1
  -- a short interval has no point of E
  have short (h2 : 2 ≤ 2^j*|x-p|) {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) :
      |z-x| ≤ |x-p|/2 ∧ z ∉ E := by
    have a1 : 1/2^j ≤ |x-p|/2 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
    have a2 := (near_cell hx hz).trans a1
    refine ⟨a2, fun hzE => ?_⟩
    have a3 : |x-p| ≤ |z-x| + |z-p| := by rw [abs_sub_comm z x]; exact abs_sub_le _ _ _
    have hne : p ≠ z := by rintro rfl; rw [sub_self, abs_zero] at a3; linarith
    have := hE.sep p hp z hzE hne
    rw [abs_sub_comm] at this
    linarith [dist hz]
  have wide (h2 : 2^j*|x-p| ≤ 2) : (Real.log n / n * 2^j)^2 ≤ 8*bump t Y p x + 40*K^2*thin t p x :=
    cut_wide i2 g0 hn hst hk hc hy h2 hY hK fun z hz => gsq hz
  have c1 : bump t Y p x ≤ K^2*bump t Y p x := le_mul_of_one_le_left hb (by nlinarith)
  have c2 : K*TameRate.low f m x ≤ K^2*TameRate.low f m x := mul_le_mul_of_nonneg_right hKK hl
  have c3 : 0 ≤ K^2*thin t p x := by positivity
  have c4 : 0 ≤ K^2*TameRate.low f m x := by positivity
  have c5 : 0 ≤ K^2*bump t Y p x := by positivity
  by_cases hxz : x ∈ TameRate.zone f E r K t
  · rw [kept_zero (Or.inl hxz), mul_zero, zero_mul, zero_add]
    rcases le_total 2 (2^j*|x-p|) with h2 | h2
    · obtain ⟨Y', y1, y2, y3⟩ := bad x hxu hy hxr hxz
      have hY' : 0 < Y' := hY.trans_le y2
      have b1 : (Real.log n / n * 2^j)^2 ≤ (t/Y')^2 := by
        refine cut_length g0 hn hk hc (rest_le_sq i2 hk _ fun z hz => ?_)
        by_cases hz2 : z ∈ TameRate.zone f E r K t
        · rw [kept_zero (Or.inl hz2), zero_pow two_ne_zero]; exact sq_nonneg _
        · obtain ⟨d1, d2⟩ := short h2 hz
          rw [kept_eq hz2 d2]
          have := h.nonneg z
          gcongr; exact y3 z d1 hz2
      have b2 : (t/Y')^2 ≤ bump t Y p x := by
        rw [div_pow, bump]
        have : 0 < max |x-p| Y := lt_max_of_lt_right hY
        gcongr; exact max_le y1 y2
      linarith
    · linarith [wide h2]
  · obtain ⟨F, hF, e1, e2, e3⟩ := hE.env ht.le hm htm h.nonneg hp hxu hy hxr hxz
    have e3 : (t*(F^2/|x-p|))^(2/3:ℝ) ≤ 16*K*TameRate.low f m x + 16*K^2*thin t p x := e3
    rcases le_total 2 (2^j*|x-p|) with h2 | h2
    · have b1 := cut_smooth i1 i2 g0 hn hst hk hc hx hy h2 hF (fun z hz => ?_) ?_
      · linarith
      · exact (hP.le z (in_unit hk hz)).trans (e1 z (short h2 hz).1).2.1
      · by_cases hz : ∃ z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), z ∈ TameRate.zone f E r K t
        · obtain ⟨z, hz, hz2⟩ := hz
          exact Or.inr (e2 ⟨z, (short h2 hz).1, hz2⟩)
        · push Not at hz
          refine Or.inl fun z hz2 => ?_
          have he : kept f E r K t =ᶠ[𝓝 z] f := by
            filter_upwards [isOpen_Ioo.mem_nhds hz2] with w hw using kept_eq (hz w hw) (short h2 hw).2
          obtain ⟨a1, -, a3⟩ := e1 z (short h2 hz2).1
          exact ⟨a1.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact a3⟩
    · have b1 := wide_num hs hst (g0 x (in_unit hk hx)) hq0 hy
        ((hP.le x (in_unit hk hx)).trans (e1 x (by rw [sub_self, abs_zero]; positivity)).2.1) h2
      linarith [wide h2]

/-- **A cut away from E.** -/
theorem mid_cut (h : L2Dens f) (hE : Scaled f E r K) (hn : 2 ≤ n) (hst : Real.log n / n ≤ t)
    (close : ∀ x ∈ TameRate.zone f E r K t, ∃ p ∈ E, |x-p| < r/4) (hk : k < 2^j) (hq : 8/r ≤ 2^j)
    (hc : price (kept f E r K t) n (j,k) < rest (kept f E r K t) (j,k))
    (hx : x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) (hxr : ∀ p ∈ E, r/2 ≤ |x-p|) :
    Real.log n / n * kept f E r K t x * 2^j + (Real.log n / n * 2^j)^2 ≤ 32*K^2/r*t^(2/3:ℝ) := by
  obtain ⟨-, hs, -⟩ := rate_facts hn
  have ht : 0 < t := hs.trans_le hst
  have hP : Part f (kept f E r K t) := kept_part h
  have hr := hE.pos
  have hr1 := hE.le_one
  have hK := hE.one_le
  have hq0 : (0:ℝ) < 2^j := by positivity
  have h1q : 1/2^j ≤ r/8 := by rw [div_le_div_iff₀ hq0 (by norm_num)]; rw [div_le_iff₀ hr] at hq; linarith
  have unit {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : z ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨(in_unit hk hz).1, hz.2.trans_le ?_⟩
    rw [div_le_one hq0]; exact_mod_cast hk
  have away {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) (p) (hp : p ∈ E) : r/4 < |z-p| := by
    have a1 := abs_sub_le x z p
    rw [abs_sub_comm x z] at a1
    linarith [near_cell hx hz, hxr p hp]
  have out {z} (hz : z ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : kept f E r K t z = f z := by
    refine kept_eq (fun hz2 => ?_) fun hz2 => ?_
    · obtain ⟨p, hp, h3⟩ := close z hz2; linarith [away hz p hp]
    · have := away hz z hz2; rw [sub_self, abs_zero] at this; linarith
  have b1 := cut_smooth (y := r) (F := K) (hP.int_one h) (hP.int_two h) hP.nonneg hn hst hk hc hx hr
    (by rw [div_le_iff₀ hr] at hq; linarith) (by linarith)
    (fun z hz => by rw [out hz]; exact (hE.mid z (unit hz) fun p hp => (away hz p hp).le).2.2)
    (Or.inl fun z hz => by
      have he : kept f E r K t =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using out hw
      obtain ⟨a1, a2, -⟩ := hE.mid z (unit hz) fun p hp => (away hz p hp).le
      refine ⟨a1.congr_of_eventuallyEq he, ?_⟩
      rw [he.deriv_eq]
      calc r*|deriv f z| ≤ 1*K := mul_le_mul hr1 a2 (abs_nonneg _) zero_le_one
        _ = K := one_mul K)
  have b2 : (K^2/r)^(2/3:ℝ) ≤ K^2/r := by
    have : 1 ≤ K^2/r := by rw [le_div_iff₀ hr]; nlinarith
    calc _ ≤ (K^2/r)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le this (by norm_num)
      _ = _ := Real.rpow_one _
  rw [Real.mul_rpow ht.le (by positivity)] at b1
  have : 0 ≤ t^(2/3:ℝ) := by positivity
  calc _ ≤ _ := b1
    _ ≤ 32*(t^(2/3:ℝ)*(K^2/r)) := by gcongr
    _ = _ := by ring

end OracleCount.PrunedTree.Good
