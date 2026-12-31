import Count.BlockLaw

/-! # A bump in the noise

With positive probability the noise follows any given polygon (`chain_tube`). `Bump` is the polygon
used here: 0 at distance more than 1 from the centre, H between, and 1/1000 at the centre. Outside
the block the noise grows at most linearly (`bump_law`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

theorem chain_tube {M Y δ : ℝ} (hM : 0 < M) (hY : 0 < Y) (hδ : 0 < δ) (m : ℕ) (x y : ℕ → ℝ)
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, |y i| ≤ Y) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T p A : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ p + x 0 →
      p + x m ≤ T → |A| ≤ M → ZoneSuccess n T (p + x 0) (p + x m) q
        fun w => ∀ i < m, LinearTube (batchZ n T w) (p + x i) (x (i+1) - x i) (A*y i) δ := by
  induction m with
  | zero =>
    refine ⟨1, 0, one_pos, fun n T p A _ _ _ _ _ _ => ⟨univ, @MeasurableSet.univ _ (_), by simp,
      fun w _ i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  | succ m ih =>
    obtain ⟨q, N, hq, h⟩ := ih (fun i hi => hx i (by omega)) fun i hi => hy i (by omega)
    obtain ⟨r, N', hr, h'⟩ := linear_tube (sub_pos.2 (hx m (by omega))) hδ (mul_pos hM hY)
    have mono : ∀ i ≤ m, x 0 ≤ x i := fun i => by
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih' => exact fun hi => (ih' (by omega)).trans (hx i (by omega)).le
    refine ⟨q*r, max N N', by positivity, fun n T p A hT hN hn h0 h1 hA => ?_⟩
    have hxm := hx m (by omega)
    have hxm0 := mono m le_rfl
    have a1 := h n T p A hT ((le_max_left _ _).trans hN) hn h0 (by linarith) hA
    have a2 : ZoneSuccess n T (p + x m) (p + x (m+1)) r fun w =>
        LinearTube (batchZ n T w) (p + x m) (x (m+1) - x m) (A*y m) δ := by
      have := h' n T (p + x m) (A*y m) hT ((le_max_right _ _).trans hN) hn (by linarith)
        (by linarith) (by rw [abs_mul]; exact mul_le_mul hA (hy m (by omega)) (abs_nonneg _) hM.le)
      rwa [show p + x m + (x (m+1) - x m) = p + x (m+1) by ring] at this
    obtain ⟨E, e1, e2, e3⟩ := a1.append a2 (by linarith) (by linarith) (by linarith) hq.le
    refine ⟨E, e1, e2, fun w hw i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [(e3 w hw).1 i hi, (e3 w hw).2]

/-- On a piece the noise lies between the values at its ends. -/
theorem chain_range {Z : ℝ → ℝ} {p A δ : ℝ} {m : ℕ} {x v : ℕ → ℝ} (hx : ∀ i < m, x i < x (i+1))
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hv : v 0 = 0)
    (h : ∀ i < m, LinearTube Z (p + x i) (x (i+1) - x i) (A*(v (i+1) - v i)) δ) {i : ℕ} (him : i < m)
    {t lo hi : ℝ} (ht : t ∈ Icc (x i) (x (i+1))) (h1 : lo ≤ v i) (h2 : lo ≤ v (i+1))
    (h3 : v i ≤ hi) (h4 : v (i+1) ≤ hi) :
    A*lo - m*δ ≤ Z (p+t) - Z (p + x 0) ∧ Z (p+t) - Z (p + x 0) ≤ A*hi + m*δ := by
  have knot : ∀ j ≤ m, |Z (p + x j) - Z (p + x 0) - A*v j| ≤ j*δ := by
    intro j
    induction j with
    | zero => intro _; simp [hv]
    | succ j ih =>
      intro hj
      have e1 := ih (by omega)
      have e2 := (h j (by omega)).at_time (t := p + x (j+1)) (sub_pos.2 (hx j (by omega)))
        ⟨by linarith [hx j (by omega)], by linarith⟩
      have e3 : (p + x (j+1) - (p + x j))/(x (j+1) - x j) = 1 := by
        rw [add_sub_add_left_eq_sub]; exact div_self (sub_pos.2 (hx j (by omega))).ne'
      rw [e3, one_mul] at e2
      rw [abs_le] at e1 e2 ⊢
      push_cast
      constructor <;> linarith
  have e1 := knot i him.le
  have hw := sub_pos.2 (hx i him)
  have e2 := (h i him).at_time (t := p+t) hw ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [add_sub_add_left_eq_sub] at e2
  set θ := (t - x i)/(x (i+1) - x i)
  have t0 : 0 ≤ θ := div_nonneg (by linarith [ht.1]) hw.le
  have t1 : θ ≤ 1 := (div_le_one hw).2 (by linarith [ht.2])
  have im : ((i:ℝ)+1)*δ ≤ m*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast him) hδ
  have k1 : lo ≤ (1-θ)*v i + θ*v (i+1) := by nlinarith
  have k2 : (1-θ)*v i + θ*v (i+1) ≤ hi := by nlinarith
  have k3 := mul_le_mul_of_nonneg_left k1 hA
  have k4 := mul_le_mul_of_nonneg_left k2 hA
  rw [abs_le] at e1 e2
  constructor <;> linarith

/-- The noise near a centre c, in time. Z is the noise, A the unit of height, z its level. -/
structure Bump (Z : ℝ → ℝ) (c l r H A ε μ z : ℝ) : Prop where
  flat : ∀ t ∈ Icc (-l) r, 1-1/(8*10^8) ≤ |t| → |Z (c+t) - z| ≤ ε
  floor : ∀ t ∈ Icc (-l) r, -ε ≤ Z (c+t) - z
  top : ∀ t ∈ Icc (-l) r, Z (c+t) - z ≤ A*H + ε
  wall : ∀ t, 1/(2*10^8) ≤ |t| → |t| ≤ 1-1/(2*10^8) → A*H - ε ≤ Z (c+t) - z
  high : ∀ t, |t| ≤ 1-1/(2*10^8) → A*(1/1000) - ε ≤ Z (c+t) - z
  core : ∀ t, |t| ≤ 2*μ → Z (c+t) - z ≤ A*(1/1000) + ε

/-- The corners and the values of the polygon. -/
def corner (l r μ : ℝ) : ℕ → ℝ
  | 0 => -l | 1 => -1+1/(4*10^8) | 2 => -1+1/(2*10^8) | 3 => -1/(2*10^8) | 4 => -(2*μ)
  | 5 => 2*μ | 6 => 1/(2*10^8) | 7 => 1-1/(2*10^8) | 8 => 1-1/(4*10^8) | _ => r

def value (H : ℝ) : ℕ → ℝ
  | 2 => H | 3 => H | 4 => 1/1000 | 5 => 1/1000 | 6 => H | 7 => H | _ => 0

set_option maxHeartbeats 1600000 in
theorem bump_tube {l r H M μ ε : ℝ} (hl : 1 ≤ l) (hr : 1 ≤ r) (hH : 1 ≤ H) (hM : 0 < M)
    (hμ : 0 < μ) (hμ' : μ ≤ 1/10^10) (hε : 0 < ε) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T c A : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ c-l →
      c+r ≤ T → 0 ≤ A → A ≤ M → ZoneSuccess n T (c-l) (c+r) q fun w =>
        Bump (batchZ n T w) c l r H A ε μ (batchZ n T w (c-l)) := by
  have hx : ∀ i < 9, corner l r μ i < corner l r μ (i+1) := by
    intro i hi
    interval_cases i <;> simp only [corner] <;> norm_num at hμ' ⊢ <;> linarith
  obtain ⟨q, N, hq, h⟩ := chain_tube hM (show 0 < H by linarith) (by positivity : 0 < ε/9) 9
    (corner l r μ) (fun i => value H (i+1) - value H i) hx (by
      intro i hi
      interval_cases i <;> simp only [value] <;> rw [abs_le] <;> constructor <;> linarith)
  refine ⟨q, N, hq, fun n T c A hT hN hn h0 h1 hA hAM => ?_⟩
  obtain ⟨E, e1, e2, e3⟩ := h n T c A hT hN hn (by simpa only [corner, ← sub_eq_add_neg] using h0)
    (by simpa only [corner] using h1) (by rwa [abs_of_nonneg hA])
  change MeasurableSet[regionField (zone T (c + -l) (c+r))] E at e1
  rw [← sub_eq_add_neg] at e1
  refine ⟨E, e1, e2, fun w hw => ?_⟩
  have key {i : ℕ} (hi : i < 9) {t lo hi' : ℝ}
      (ht : t ∈ Icc (corner l r μ i) (corner l r μ (i+1))) (h1 : lo ≤ value H i)
      (h2 : lo ≤ value H (i+1)) (h3 : value H i ≤ hi') (h4 : value H (i+1) ≤ hi') :
      A*lo - ε ≤ batchZ n T w (c+t) - batchZ n T w (c-l) ∧
        batchZ n T w (c+t) - batchZ n T w (c-l) ≤ A*hi' + ε := by
    have := chain_range (v := value H) hx hA (by positivity : 0 ≤ ε/9) rfl (e3 w hw) hi ht
      h1 h2 h3 h4
    rw [show ((9:ℕ):ℝ)*(ε/9) = ε by push_cast; ring] at this
    simpa only [corner, ← sub_eq_add_neg] using this
  have H0 : (0:ℝ) ≤ H := by linarith
  have H1 : (1/1000:ℝ) ≤ H := by linarith
  have all (t) (ht : t ∈ Icc (-l) r) : A*0 - ε ≤ batchZ n T w (c+t) - batchZ n T w (c-l) ∧
      batchZ n T w (c+t) - batchZ n T w (c-l) ≤ A*H + ε := by
    by_cases c1 : t ≤ corner l r μ 1
    · exact key (i := 0) (by norm_num) ⟨ht.1, c1⟩ (by simp [value]) (by simp [value])
        (by simpa [value]) (by simpa [value])
    by_cases c2 : t ≤ corner l r μ 2
    · exact key (i := 1) (by norm_num) ⟨(not_le.1 c1).le, c2⟩ (by simp [value]) (by simpa [value])
        (by simpa [value]) (by simp [value])
    by_cases c3 : t ≤ corner l r μ 3
    · exact key (i := 2) (by norm_num) ⟨(not_le.1 c2).le, c3⟩ (by simpa [value]) (by simpa [value])
        (by simp [value]) (by simp [value])
    by_cases c4 : t ≤ corner l r μ 4
    · exact key (i := 3) (by norm_num) ⟨(not_le.1 c3).le, c4⟩ (by simpa [value]) (by simp [value])
        (by simp [value]) (by simpa [value] using H1)
    by_cases c5 : t ≤ corner l r μ 5
    · exact key (i := 4) (by norm_num) ⟨(not_le.1 c4).le, c5⟩ (by simp [value]) (by simp [value])
        (by simpa [value] using H1) (by simpa [value] using H1)
    by_cases c6 : t ≤ corner l r μ 6
    · exact key (i := 5) (by norm_num) ⟨(not_le.1 c5).le, c6⟩ (by simp [value]) (by simpa [value])
        (by simpa [value] using H1) (by simp [value])
    by_cases c7 : t ≤ corner l r μ 7
    · exact key (i := 6) (by norm_num) ⟨(not_le.1 c6).le, c7⟩ (by simpa [value]) (by simpa [value])
        (by simp [value]) (by simp [value])
    by_cases c8 : t ≤ corner l r μ 8
    · exact key (i := 7) (by norm_num) ⟨(not_le.1 c7).le, c8⟩ (by simpa [value]) (by simp [value])
        (by simp [value]) (by simpa [value])
    · exact key (i := 8) (by norm_num) ⟨(not_le.1 c8).le, ht.2⟩ (by simp [value]) (by simp [value])
        (by simpa [value]) (by simpa [value])
  refine ⟨fun t ht h => ?_, fun t ht => by linarith [(all t ht).1], fun t ht => (all t ht).2,
    fun t h h' => ?_, fun t h => ?_, fun t h => ?_⟩
  · rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have := key (i := 8) (t := t) (lo := 0) (hi' := 0) (by norm_num)
        ⟨by simp only [corner]; norm_num at h ⊢; linarith, ht.2⟩ (by simp [value]) (by simp [value])
        (by simp [value]) (by simp [value])
      rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonpos h0] at h
      have := key (i := 0) (t := t) (lo := 0) (hi' := 0) (by norm_num)
        ⟨ht.1, by simp only [corner]; norm_num at h ⊢; linarith⟩ (by simp [value]) (by simp [value])
        (by simp [value]) (by simp [value])
      rw [abs_le]; constructor <;> linarith
  · rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h h'
      exact (key (i := 6) (by norm_num) (hi' := H) ⟨h, h'⟩ (by simp [value]) (by simp [value])
        (by simp [value]) (by simp [value])).1
    · rw [abs_of_nonpos h0] at h h'
      exact (key (i := 2) (by norm_num) (hi' := H) ⟨by simp only [corner]; linarith,
        by simp only [corner]; norm_num at h ⊢; linarith⟩ (by simp [value]) (by simp [value])
        (by simp [value]) (by simp [value])).1
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    by_cases c3 : t ≤ corner l r μ 3
    · exact (key (i := 2) (hi' := H) (by norm_num) ⟨by simp only [corner]; linarith, c3⟩
        (by simpa [value] using H1) (by simpa [value] using H1) (by simp [value]) (by simp [value])).1
    by_cases c4 : t ≤ corner l r μ 4
    · exact (key (i := 3) (hi' := H) (by norm_num) ⟨(not_le.1 c3).le, c4⟩
        (by simpa [value] using H1) (by simp [value]) (by simp [value]) (by simpa [value] using H1)).1
    by_cases c5 : t ≤ corner l r μ 5
    · exact (key (i := 4) (hi' := H) (by norm_num) ⟨(not_le.1 c4).le, c5⟩
        (by simp [value]) (by simp [value]) (by simpa [value] using H1)
        (by simpa [value] using H1)).1
    by_cases c6 : t ≤ corner l r μ 6
    · exact (key (i := 5) (hi' := H) (by norm_num) ⟨(not_le.1 c5).le, c6⟩
        (by simp [value]) (by simpa [value] using H1) (by simpa [value] using H1) (by simp [value])).1
    · exact (key (i := 6) (hi' := H) (by norm_num) ⟨(not_le.1 c6).le, h2⟩
        (by simpa [value] using H1) (by simpa [value] using H1) (by simp [value]) (by simp [value])).1
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    exact (key (i := 4) (by norm_num) (lo := 0) (hi' := 1/1000) ⟨h1, h2⟩ (by simp [value])
      (by simp [value]) (by simp [value]) (by simp [value])).2

/-- The bump together with linear growth up to distance Q outside. -/
structure Calmed (Z : ℝ → ℝ) (c l r H A ε μ K Q z : ℝ) : Prop where
  bump : Bump Z c l r H A ε μ z
  left : ∀ t ∈ Icc (-l-Q) (-l), |Z (c+t) - z| ≤ K + |t+l|
  right : ∀ t ∈ Icc r (r+Q), |Z (c+t) - z| ≤ K + |t-r|

theorem bump_law : ∃ K : ℝ, 0 ≤ K ∧ ∀ {l r H M μ ε : ℝ}, 1 ≤ l → 1 ≤ r → 1 ≤ H → 0 < M →
    0 < μ → μ ≤ 1/10^10 → 0 < ε → ε ≤ 1 → ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T c A Q : ℝ), 1 ≤ T → N ≤ T →
      (n:ℝ) = T^3 → 0 < Q → 0 ≤ c-l-Q → c+r+Q ≤ T → 0 ≤ A → A ≤ M →
      ZoneSuccess n T (c-l-Q) (c+r+Q) q fun w =>
        Calmed (batchZ n T w) c l r H A ε μ K Q (batchZ n T w (c-l)) := by
  obtain ⟨K, hK, hg⟩ := zone_guard
  refine ⟨K+1, by linarith, fun {l r H M μ ε} hl hr hH hM hμ hμ' hε hε1 => ?_⟩
  obtain ⟨q, N, hq, h⟩ := bump_tube hl hr hH hM hμ hμ' hε
  refine ⟨1/2*q*(1/2), N, by positivity, fun n T c A Q hT hN hn hQ h0 h1 hA hAM => ?_⟩
  have g1 : ZoneSuccess n T (c-l-Q) (c-l) (1/2) fun w => ∀ t ∈ Icc (c-l-Q) (c-l),
      |batchZ n T w t - batchZ n T w (c-l)| ≤ K + |t-(c-l)| :=
    hg n T _ _ _ hT hn h0 (by linarith) (by linarith) ⟨by linarith, le_rfl⟩
  have g2 : ZoneSuccess n T (c+r) (c+r+Q) (1/2) fun w => ∀ t ∈ Icc (c+r) (c+r+Q),
      |batchZ n T w t - batchZ n T w (c+r)| ≤ K + |t-(c+r)| :=
    hg n T _ _ _ hT hn (by linarith) (by linarith) h1 ⟨le_rfl, by linarith⟩
  obtain ⟨E, e1, e2, e3⟩ := (g1.append (h n T c A hT hN hn (by linarith) (by linarith) hA hAM)
    (by linarith) (by linarith) (by linarith) (by norm_num)).append g2 (by linarith) (by linarith)
    (by linarith) (by positivity)
  refine ⟨E, e1, e2, fun w hw => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := e3 w hw
  refine ⟨a2, fun t ht => ?_, fun t ht => ?_⟩
  · have := a1 (c+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show c+t-(c-l) = t+l by ring] at this
    linarith
  · have b1 := a3 (c+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have b2 := a2.flat r ⟨by linarith, le_rfl⟩ (by rw [abs_of_nonneg (by linarith)]; norm_num; linarith)
    rw [show c+t-(c+r) = t-r by ring] at b1
    have := abs_sub_le (batchZ n T w (c+t)) (batchZ n T w (c+r)) (batchZ n T w (c-l))
    linarith

end OracleCount.MenuOrder
