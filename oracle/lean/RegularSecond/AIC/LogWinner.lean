module
public import RegularSecond.AIC.LogLocalize

/-! # Sharp bounds at full-menu winners
See oracle/notes/regular-ranking.md sections 13.2 and 15.14. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

def menuWin (n : ℕ) (S : ℕ → ℝ) (m : ℕ) :=
  m ∈ menu n ∧ ∀ i ∈ menu n, S m ≤ S i

theorem likely_local (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {η : ℝ} (hη : 0 < η) :
    Likely f fun n X => localized (optimum f f') η n (scores f r X) ∧
      localized (optimum f f') η n (losses f X) := by
  obtain ⟨B,hB,h⟩ := menu_localization hf hc hb hη r
  refine tendsto_zero_of_le (C := B) ?_
  filter_upwards [h,eventually_ge_atTop 1] with n u hn
  refine u.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_left hB.le (by positivity)
    (le_self_pow₀ (by exact_mod_cast hn) (by norm_num))

theorem band_lower (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ∈ band (optimum f f') p n,
      floorValue (optimum f f') n - curve f n m ≤ ε * gainScale (optimum f f') n := by
  have h := fisher_pos hf.toUnitH1 hc hb
  have ha := optimum_top h
  obtain ⟨D,_,u⟩ := near_remainder hf hc hb
  filter_upwards [u,(band_local ha hp hp1).close 2,small_price ha D he,
    ha.eventually_gt_atTop 0,eventually_gt_atTop 0] with n b v w ap hn m hm
  have a : 2 * |(m:ℝ)-optimum f f' n| ≤ optimum f f' n := by simpa using (v m hm).2
  have l : optimum f f' n ≤ 2*m := by linarith [neg_le_abs ((m:ℝ)-optimum f f' n)]
  have mp : (0:ℝ) < m := by linarith
  have q := (abs_le.mp ((b m l).trans w)).1
  rw [← neg_sub,curve_eq h hn (by exact_mod_cast mp)]
  have g : 0 ≤ ((m:ℝ) - optimum f f' n)^2 * (2*m + optimum f f' n) /
      (4*(m:ℝ)^2*n) := by positivity
  linarith only [q,g]

theorem outer_power (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ 3/4 + η < 1 ∧
      √(4*residual t*(3/4+η)) ≤ profile t + ε := by
  have dp := residual_pos t
  set η := min (1/8) (ε^2/(4*residual t))
  have ep : 0 < η := by unfold η; positivity
  refine ⟨η,ep,by have h : η ≤ 1/8 := min_le_left _ _; linarith,?_⟩
  have h : η * (4*residual t) ≤ ε^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have e : profile t ^ 2 = 3*residual t := by
    rw [profile, sq_sqrt (by nlinarith [sq_nonneg (1+t)])]
    unfold residual
    ring
  have pp : 0 ≤ profile t := sqrt_nonneg _
  exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg pp he.le]⟩

theorem winner_bound (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {s : ℝ} (hs : s^2 = 1) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m,
      menuWin n (scores f r X) m ∨ menuWin n (losses f X) m →
      s * (tilted (scores f r X) (losses f X) (k n) t m +
        (1-t)*(curve f n m - curve f n (k n))) ≤
        (profile t + ε) * gainScale (optimum f f') n ∧
      curve f n (k n) - curve f n m ≤ ε * gainScale (optimum f f') n := by
  have h := fisher_pos hf.toUnitH1 hc hb
  have ha := optimum_top h
  obtain ⟨η,hη,hp1,level⟩ := outer_power t (half_pos he)
  have hp : 0 < 3/4+η := by positivity
  have ref : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4+η) n := by
    filter_upwards [hk,ha.eventually_ge_atTop 1] with n u v
    have w := rpow_le_rpow_of_exponent_le v (show (3/4:ℝ) ≤ 3/4+η by linarith)
    obtain ⟨a,b⟩ := mem_Icc.mp u
    exact mem_Icc.mpr ⟨(Nat.ceil_le_ceil (sub_le_sub_left w _)).trans a,
      b.trans (Nat.floor_mono (by gcongr))⟩
  have peak := sample_peak hf.toUnitH1 hc hb r hp hp1 (show (-s)^2 = 1 by rwa [neg_sq])
    t ref (half_pos he)
  refine ((likely_local hf hc hb r hη).and peak).imp ?_
  filter_upwards [critical_flat hf hc hb (half_pos he),band_lower hf hc hb hp hp1 (half_pos he),
    hk,gain_pos ha] with n flat low mem gp X u m win
  have hm : m ∈ band (optimum f f') (3/4+η) n := by
    rcases win with a|a
    · exact u.1.1 m a.1 a.2
    · exact u.1.2 m a.1 a.2
  constructor
  · have b := u.2.1 m hm
    unfold height at b
    refine le_trans (le_of_eq ?_) (b.trans ?_)
    · unfold tilted scores losses observed drift curve
      ring
    · linarith only [mul_le_mul_of_nonneg_right level gp.le]
  · linarith only [(abs_le.mp (flat _ mem)).2,low m hm]

theorem winning_secant (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {t : ℝ} (ht : |t| ≤ 1) (ht0 : t ≠ 0) :
    Likely f fun n X => ∀ m, menuWin n (scores f r X) m →
      t * (kl f m X - kl f (k n) X - gainScale (optimum f f') n / 2) ≤
        t^2/2 * gainScale (optimum f f') n := by
  have ep : 0 < t^2/16 := by positivity
  have z := tilted_peak hf hc hb r hk 0 ep
  have u := winner_bound hf hc hb r hk (s := 1) (by norm_num) t ep
  have h := fisher_pos hf.toUnitH1 hc hb
  refine (z.and u).imp ?_
  filter_upwards [band_menu h (p := 3/4) (by norm_num) (by norm_num),
    gain_pos (optimum_top h)] with n sub gp X w m win
  obtain ⟨i,hi,b⟩ := w.1.2
  obtain ⟨v,d⟩ := w.2 m (.inl win)
  have l := win.2 i (sub i hi)
  rw [profile_zero] at b
  have y := mul_le_mul_of_nonneg_left d (show 0 ≤ 1-t by linarith [(abs_le.mp ht).2])
  have x := mul_le_mul_of_nonneg_right (show 1-t ≤ 2 by linarith [(abs_le.mp ht).1])
    (mul_nonneg ep.le gp.le)
  unfold tilted losses at v b
  linarith only [b,l,v,y,x,mul_le_mul_of_nonneg_right (profile_bound t) gp.le]

theorem menu_cost (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m, menuWin n (scores f r X) m →
      |kl f m X - kl f (k n) X - gainScale (optimum f f') n / 2| ≤
        ε * gainScale (optimum f f') n := by
  set t := min 1 ε
  have ht : 0 < t := by unfold t; positivity
  have h1 : |t| ≤ 1 := by rw [abs_of_pos ht]; exact min_le_left _ _
  refine ((winning_secant hf hc hb r hk h1 ht.ne').and
    (winning_secant hf hc hb r hk (t := -t) (by rwa [abs_neg]) (neg_ne_zero.mpr ht.ne'))).imp ?_
  filter_upwards [gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n gp X w m hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show t ≤ ε from min_le_right _ _) gp.le)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;>
    linarith only [w.1 m hm,w.2 m hm,mul_pos (sq_pos_of_pos ht) gp]

theorem menu_gain (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ i, menuWin n (losses f X) i →
      |kl f (k n) X - kl f i X - gainScale (optimum f f') n| ≤
        ε * gainScale (optimum f f') n := by
  set T := 12/ε
  have tp : 0 < T := by unfold T; positivity
  set d := min 1 (ε/2)
  have dp : 0 < d := by unfold d; positivity
  have u := winner_bound hf hc hb none hk (s := -1) (by norm_num) 0 dp
  have v := winner_bound hf hc hb none hk (s := 1) (by norm_num) (-T) dp
  have h := fisher_pos hf.toUnitH1 hc hb
  refine (((critical_gain hf hc hb hk he).and u).and v).imp ?_
  filter_upwards [band_menu h (p := 3/4) (by norm_num) (by norm_num),
    gain_pos (optimum_top h)] with n sub gp X w i hi
  rw [abs_le]
  constructor
  · obtain ⟨j,hj,b⟩ := w.1.1.2
    have a : kl f i X ≤ kl f j X := hi.2 j (sub j hj)
    linarith only [a,b]
  · have b := (w.1.2 i (.inr hi)).1
    obtain ⟨c1,c2⟩ := w.2 i (.inr hi)
    rw [profile_zero] at b
    unfold tilted losses at b c1
    set g := gainScale (optimum f f') n
    have e : T*ε = 12 := by unfold T; field_simp
    have q : T*(d*g) ≤ 6*g := by
      calc
        _ ≤ T*(ε/2*g) := by gcongr; exact min_le_right _ _
        _ = 6*g := by linear_combination g/2 * e
    have a : d*g ≤ g := mul_le_of_le_one_left gp.le (min_le_left _ _)
    apply le_of_mul_le_mul_left _ tp
    linarith only [b,c1,mul_le_mul_of_nonneg_left c2 tp.le,
      mul_le_mul_of_nonneg_right (profile_far tp).2 gp.le,q,a,
      congrArg (fun x => x*g) e]

theorem menu_share (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m i,
      menuWin n (scores f r X) m → menuWin n (losses f X) i →
      0 < kl f (k n) X - kl f i X ∧
      |(kl f (k n) X - kl f m X)/(kl f (k n) X - kl f i X) + 1/2| ≤ ε := by
  set δ := min (1/2) (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  refine ((menu_cost hf hc hb r hk hd).and (menu_gain hf hc hb hk hd)).imp ?_
  filter_upwards [gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n hg X u m i hm hi
  simpa only [neg_sub] using
    ratio_bound hg he (min_le_left _ _) (min_le_right _ _) (u.1 m hm) (u.2 i hi)

theorem menu_winners (h : 0 < fisher f f') :
    ∀ᶠ n in atTop, ∀ S : ℕ → ℝ, ∃ m, menuWin n S m := by
  filter_upwards [menu_facts,rounded_mem (optimum_top h) (p := 3/4) (by norm_num),
    band_menu h (p := 3/4) (by norm_num) (by norm_num)] with n facts ref sub S
  have lift (i) (hi : i ∈ menu n) := mem_menuF.mpr ⟨facts.2 i hi,hi⟩
  obtain ⟨m,hm,u⟩ := (menuF n).exists_min_image S ⟨_,lift _ (sub _ ref)⟩
  exact ⟨m,(mem_menuF.mp hm).2,fun i hi => u i (lift i hi)⟩

end OracleCount.RegularSecond.AIC.LogScore
