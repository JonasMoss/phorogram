module
public import RegularSecond.Counter.Sep
public import RegularSecond.Counter.Random
public import RegularSecond.Counter.Noise

/-! # Failure of the plain spline selector just below (S) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values
variable {g h : ℝ → ℝ} {N m n : ℕ}

open Formula
variable {c M ε : ℝ}

/-- Allow any minimizer of the spline criterion to get within M
hindsight scales of the minimum, even with favourable tie breaking. -/
def success (f v : ℝ → ℝ) (c M : ℝ) (n : ℕ) : ENNReal :=
  sampleLaw f n {X | ∃ m ∈ menu n,
    (∀ k ∈ menu n, splineCrit (Spline.cells c n) m X ≤ splineCrit (Spline.cells c n) k X) ∧
      lossAt f m X ≤ leastLoss f X + M * unitScale f v n}

/-- The deterministic best count is unique. -/
def Best (f : ℝ → ℝ) (n N : ℕ) : Prop :=
  0 < N ∧ ∀ m : ℕ, 0 < m → m ≠ N → riskAt f n N < riskAt f n m

/-- Probability that some other count at least ties N in realized loss. -/
def rival (f : ℝ → ℝ) (n N : ℕ) : ENNReal :=
  sampleLaw f n {X | ∃ m : ℕ, 0 < m ∧ m ≠ N ∧ lossAt f m X ≤ lossAt f N X}

/-- A sufficiently deep isolated dip leaves just one possible count
in every relevant near-optimal level set. -/
private theorem isolated (H : Adm h) :
    ∀ᶠ n : ℕ in atTop, ∀ {c R : ℝ} {T N : ℕ}, StageAt h c R T n N → 2 < R →
      Best (dens h) n N ∧ formulaValue (dens h) h n = 0 := by
  have hf := H.unitH1
  filter_upwards [level_window hf (T := 20) (by norm_num), level_le hf one_pos,
    unitScale_pos hf, eventually_gt_atTop 0, value_facts hf one_pos]
    with n hw hl hγ hn hv
  intro c R T N st hR
  have only (m : ℕ) (hm : 0 < m)
      (hb : riskAt (dens h) n m ≤ unitRisk (dens h) n + 2 * unitScale (dens h) h n) : m = N := by
    by_contra hne
    have hnear := (mem_win (by norm_num) (bestCount_pos H.energy hn)).mp (hw m hm hb)
    linarith [st.gap m hnear hne,unitRisk_le (dens h) n st.pos,mul_lt_mul_of_pos_right hR hγ]
  refine ⟨⟨st.pos,fun m hm hne => lt_of_not_ge (fun hh => hne (only m hm
    (by linarith [st.top])))⟩, le_antisymm ?_ hv.2.2.1⟩
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0,le_rfl⟩⟩
  refine ciSup_le fun ⟨t,ht⟩ => ?_
  change lev (bestCount h n) (levelCount (dens h) h n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · linarith [(hl t ht).2 h2]
  obtain ⟨U,hu,he⟩ := level_set hf hn t
  have hs : U ⊆ {N} := by
    intro m hm
    obtain ⟨hm0,hb⟩ := (hu m).mp hm
    exact Finset.mem_singleton.mpr (only m hm0
      (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2.le hγ.le))))
  have hc := Finset.card_le_card hs
  rw [he, Finset.card_singleton] at hc
  have hz : log (levelCount (dens h) h n t : ℝ) = 0 := by
    interval_cases levelCount (dens h) h n t <;> simp
  rw [lev,hz]; simp [ht]

theorem small_success (H : Adm h) (hv : AlmostHalf h) (hc : 0 < c) (S : Dips c h)
    (hM : 0 ≤ M) (he : 0 < ε) (he' : ε ≤ 1/200) :
    ∃ᶠ n in atTop, ∃ N, Best (dens h) n N ∧ formulaValue (dens h) h n = 0 ∧
      rival (dens h) n N ≤ ENNReal.ofReal (5*ε) ∧
      success (dens h) h c M n ≤ ENNReal.ofReal (5*ε) := by
  have hf := H.unitH1
  have ha := H.energy
  obtain ⟨K, hK, hhold⟩ := hv.2.1 (1/3) (by norm_num) (by norm_num)
  obtain ⟨T,hT,D,hD,hr⟩ := random hf he (by linarith)
  obtain ⟨b,hb,C,hC,hfar⟩ := loss_gap hf (1/20) (by norm_num)
  have htrend := trend_likely hf hK.le (fun x _ y _ => hhold x y) hc he
  let R := M + 2 * D + 2
  have hR : 0 < R := by unfold R; positivity
  have ha' := Formula.scale_small hf (show 0 < b / R by positivity)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const he
  have hu := (near_menu ha).and (menu_pos.and ((unitScale_pos hf).and (eventually_gt_atTop 0)))
  refine (((stages H S hT hR).and_eventually
    (hr.and (htrend.and (hfar.and (ha'.and (ht.and hu)))))).and_eventually (isolated H)).mono ?_
  rintro n ⟨⟨⟨N,st⟩,hr,htrend,hfar,hs,ht,hm,hp,hγ,hn⟩,hi⟩
  obtain ⟨best,zero⟩ := hi st (by unfold R; linarith)
  obtain ⟨W,hN,hw,hcard,hprob⟩ := hr N st.near
  have hnoise := htrend W (fun m hm => (hw m hm).2.2) hcard
  have union {α : Type} [MeasurableSpace α] {μ : Measure α} {U V Y Z : Set α}
      (u : μ U ≤ ENNReal.ofReal (3*ε)) (v : μ V ≤ ENNReal.ofReal ε)
      (y : μ Y ≤ ENNReal.ofReal (C/n))
      (sub : ∀ x ∈ Z, x ∉ U → x ∉ V → x ∉ Y → False) :
      μ Z ≤ ENNReal.ofReal (5*ε) := by
    have hsub : Z ⊆ U ∪ V ∪ Y := by
      intro x hx
      by_contra h
      simp only [mem_union,not_or] at h
      exact sub x hx h.1.1 h.1.2 h.2
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add u v)) y).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) he.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let bad := {X : Fin n → ℝ | (∃ m : ℕ, 0 < m ∧ m ≠ N ∧ lossAt (dens h) m X ≤
    lossAt (dens h) N X + M * unitScale (dens h) h n) ∨
    ∀ k ∈ menu n, splineCrit (Spline.cells c n) N X ≤ splineCrit (Spline.cells c n) k X}
  have hbad : sampleLaw (dens h) n bad ≤ ENNReal.ofReal (5*ε) := by
    refine union hprob hnoise hfar ?_
    rintro X hX h₁ h₂ h₃
    simp only [mem_ofPred_eq, not_not] at h₁ h₂ h₃
    obtain ⟨hin,⟨k,hk,hbeat⟩,hbd⟩ := h₁
    have hNloss := lossAt_eq_noise hf st.pos hn hin
    rcases hX with ⟨m,hm0,miss,hgood⟩ | hmin
    · have hupper := (abs_le.mp (hbd N st.near20)).2
      by_cases hnear : Near h 20 n m
      · have gap := st.gap m hnear miss
        unfold R at gap
        linarith only [gap,hγ,hupper,hNloss,(abs_le.mp (hbd m hnear)).1,
          lossAt_eq_noise hf hm0 hn hin,hgood]
      · have hfar' := h₃.2 m hm0 (by
          unfold Near at hnear; push_cast at hnear; linarith)
        have high : R * unitScale (dens h) h n ≤ b * ((m + bestCount h n) / n) := by
          calc
            _ ≤ R * (b / R * (bestCount h n / n)) := by gcongr
            _ = b * (bestCount h n / n) := by field_simp
            _ ≤ _ := by gcongr; simp
        unfold R at high
        linarith only [st.top,hγ,hupper,hNloss,hfar',high,hgood,mul_pos hD hγ]
    · obtain ⟨hk1,hk2,hk3⟩ := hw k hk
      have hkpos := st.pos.trans_le hk1
      have hkmin := hmin k (hm _ hk3)
      have hkloss := lossAt_eq_noise hf hkpos hn hin
      have ht1 := (abs_le.mp (le_of_not_gt fun h => h₂ ⟨N,hN,h⟩)).1
      have ht2 := (abs_le.mp (le_of_not_gt fun h => h₂ ⟨k,hk,h⟩)).2
      have er1 := (abs_le.mp (st.err N le_rfl (by simp))).1
      have er2 := (abs_le.mp (st.err k hk1 hk2)).2
      unfold rough at er1 er2
      linarith only [hbeat,hNloss,hkloss,hkmin,ht1,ht2,er1,er2,hγ,
        (abs_le.mp (st.flat k hk1 hk2)).2, mul_le_mul_of_nonneg_right he' hγ.le]
  refine ⟨N,best,zero,le_trans (measure_mono ?_) hbad,le_trans (measure_mono ?_) hbad⟩
  · rintro X ⟨m,hm,hne,hle⟩
    exact .inl ⟨m,hm,hne,hle.trans (le_add_of_nonneg_right (by positivity))⟩
  · rintro X ⟨m,hm,hmin,hgood⟩
    by_cases heq : m = N
    · subst m; exact .inr hmin
    exact .inl ⟨m,hp m hm,heq,hgood.trans (add_le_add (least_le _ st.pos X) le_rfl)⟩

/-- Theorem E, coupled to the sharpness example for the gain. For any
fixed spline multiplier, one density meets all subcritical slope conditions.
Along the same subsequence, the expected gain is o(γ), hindsight agrees
with the unique deterministic optimum with probability tending to one,
and the spline's normalized regret diverges in probability for every tie rule. -/
theorem spline_sharp (hc : 0 < c) :
    ∃ f v : ℝ → ℝ, UnitH1 f v ∧ (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ AlmostHalf v ∧
      ¬ UnitDensity f v ∧ ∃ u k : ℕ → ℕ, StrictMono u ∧ (∀ j, Best f (u j) (k j)) ∧
        Tendsto (fun j => unitGain f (u j) / unitScale f v (u j)) atTop (𝓝 0) ∧
        Tendsto (fun j => rival f (u j) (k j)) atTop (𝓝 0) ∧
        ∀ M : ℝ, Tendsto (fun j => success f v c M (u j)) atTop (𝓝 0) := by
  obtain ⟨v,H,hv,S⟩ := exists_dips hc
  let e (i : ℕ) := 1/((i:ℝ)+200)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i : ℕ => (show (i:ℝ) ≤ (i:ℝ)+200 by linarith)) tendsto_natCast_atTop_atTop)
  have chooseN (i : ℕ) : ∃ n N : ℕ, i ≤ n ∧ 0 < unitScale (dens v) v n ∧
      Best (dens v) n N ∧ formulaValue (dens v) v n = 0 ∧
      rival (dens v) n N ≤ ENNReal.ofReal (5 * e i) ∧
      success (dens v) v c i n ≤ ENNReal.ofReal (5 * e i) := by
    have hi : e i ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) (by simp)
    obtain ⟨n,⟨N,h1⟩,h2,h3⟩ := ((small_success H hv hc S (Nat.cast_nonneg (α := ℝ) i)
      (show 0 < e i by unfold e; positivity) hi).and_eventually
        ((eventually_ge_atTop i).and (unitScale_pos H.unitH1))).exists
    exact ⟨n,N,h2,h3,h1⟩
  choose u k hu hu' hbest hz hr hb using chooseN
  obtain ⟨φ,hφ,hs⟩ := strictMono_subseq_of_id_le hu
  have hlim : Tendsto (fun i => ENNReal.ofReal (5 * e i)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (he.const_mul 5)
  have hg : Tendsto (fun j => unitGain (dens v) ((u ∘ φ) j) /
      unitScale (dens v) v ((u ∘ φ) j)) atTop (𝓝 0) := by
    refine ((gain_tendsto H.unitH1).comp hs.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply,hz,sub_zero]
  refine ⟨_,_,H.unitH1,H.half_le,hv,?_,u ∘ φ,k ∘ φ,hs,fun j => hbest (φ j),hg,?_,fun M => ?_⟩
  · exact fun hd => zero_ne_one
      (tendsto_nhds_unique hg ((hindsight_unit _ _ hd).2.comp hs.tendsto_atTop))
  · have ht : Tendsto (fun i => rival (dens v) (u i) (k i)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hr
    exact ht.comp hφ.tendsto_atTop
  suffices ht : Tendsto (fun i => success (dens v) v c M (u i)) atTop (𝓝 0) from ht.comp hφ.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with i hi
  refine le_trans ?_ (hb i)
  unfold success
  exact measure_mono fun X ⟨m,hm,hk,hl⟩ => ⟨m,hm,hk,hl.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hi (hu' i).le))⟩

end OracleCount.RegularSecond.Counter
