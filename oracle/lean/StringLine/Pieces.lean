module

public import StringLine.Flip

/-! # Densities with finitely many monotone pieces

`Pieces`: f is monotone on finitely many intervals that cover the line. Then f is nonincreasing beyond
some point with f > 0 (`right_start`). `right_end` chooses the start c of a tail with small mass and
energy, a point b > c, and points beyond b between which the distribution function is concave.
`unit_pieces`: the density on [0,1] from `Embed.lean` is piecewise monotone. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f γ : ℝ → ℝ} {p q r x κ θ θ' : ℝ}

/-- **f has finitely many monotone pieces**: it is nondecreasing up to t₀, nonincreasing from t_k on, and
monotone on each [t_i, t_{i+1}]. -/
def Pieces (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (t : ℕ → ℝ), Monotone t ∧ MonotoneOn f (Iic (t 0)) ∧ AntitoneOn f (Ici (t k)) ∧
    ∀ i < k, MonotoneOn f (Icc (t i) (t (i+1))) ∨ AntitoneOn f (Icc (t i) (t (i+1)))

theorem Pieces.refl (h : Pieces f) : Pieces (refl f) := by
  obtain ⟨k, t, h1, h2, h3, h4⟩ := h
  refine ⟨k, fun i => -t (k-i), fun i j hij => neg_le_neg (h1 (Nat.sub_le_sub_left hij k)),
    fun x hx y hy hxy => h3 (le_neg_of_le_neg (by simpa using hy))
      (le_neg_of_le_neg (by simpa using hx)) (neg_le_neg hxy),
    fun x hx y hy hxy => h2 (neg_le.mp (by simpa using hy)) (neg_le.mp (by simpa using hx))
      (neg_le_neg hxy), fun i hi => ?_⟩
  have e : k-(i+1)+1 = k-i := by omega
  have hm {x : ℝ} (hx : x ∈ Icc (-t (k-i)) (-t (k-(i+1)))) : -x ∈ Icc (t (k-(i+1))) (t (k-(i+1)+1)) := by
    rw [e]; constructor <;> linarith [hx.1, hx.2]
  rcases h4 (k-(i+1)) (by omega) with h | h
  · exact .inr fun x hx y hy hxy => h (hm hy) (hm hx) (neg_le_neg hxy)
  · exact .inl fun x hx y hy hxy => h (hm hy) (hm hx) (neg_le_neg hxy)

/-- f is nonincreasing beyond a point at which it is positive. -/
theorem Pieces.right_start (h : Pieces f) (hf : SquareDensity f) :
    ∃ c, 0 < f c ∧ AntitoneOn f (Ici c) := by
  obtain ⟨k, t, h1, h2, h3, h4⟩ := h
  induction k with
  | zero =>
    refine ⟨t 0, (hf.nonneg _).lt_of_ne fun h0 => ?_, h3⟩
    have h5 : f = 0 := funext fun x => by
      refine le_antisymm ?_ (hf.nonneg x)
      rcases le_total x (t 0) with h | h
      · exact (h2 h (mem_Iic.mpr le_rfl) h).trans h0.ge
      · exact (h3 (mem_Ici.mpr le_rfl) h h).trans h0.ge
    have := hf.total
    rw [h5] at this
    simp at this
  | succ k ih =>
    rcases (hf.nonneg (t (k+1))).eq_or_lt with h0 | h0
    swap
    · exact ⟨_, h0, h3⟩
    have hle : t k ≤ t (k+1) := h1 (Nat.le_succ k)
    refine ih (fun x hx y hy hxy => ?_) fun i hi => h4 i (by omega)
    rcases le_total y (t (k+1)) with h5 | h5
    · rcases h4 k (Nat.lt_succ_self k) with h | h
      · -- f = 0 on the piece
        exact ((h ⟨hy, h5⟩ ⟨hle, le_rfl⟩ h5).trans h0.ge).trans (hf.nonneg x)
      · exact h ⟨hx, hxy.trans h5⟩ ⟨hy, h5⟩ hxy
    · have h6 : f y ≤ 0 := (h3 (mem_Ici.mpr le_rfl) h5 h5).trans h0.ge
      exact h6.trans (hf.nonneg x)

/-! ### A tail with small mass and energy -/

theorem right_small {c₀ : ℝ} (hf : RightH1 f c₀) (h0 : 0 < f c₀) (hA : AntitoneOn f (Ici c₀)) (hκ : 0 < κ) :
    ∃ c, c₀ ≤ c ∧ 0 < f c ∧ ∫ x in Ioi c, deriv f x ^ 2 ≤ κ ∧ 1 - lineCDF f c ≤ κ := by
  have hd := hf.density
  let D : ℝ → ℝ := (Ioi c₀).indicator fun x => deriv f x ^ 2
  have hD : Integrable D := hf.deriv_sq.integrable_indicator measurableSet_Ioi
  have eD (c : ℝ) (h : c₀ ≤ c) : ∫ x in Ioi c, deriv f x ^ 2 = ∫ x in Ioi c, D x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => (indicator_of_mem
      (show x ∈ Ioi c₀ from h.trans_lt hx) fun x => deriv f x ^ 2).symm
  have eI (g : ℝ → ℝ) (hg : Integrable g) (c : ℝ) : ∫ x in Ioi c, g x = (∫ x, g x) - ∫ x in Iic c, g x := by
    rw [← integral_add_compl (measurableSet_Iic (a := c)) hg, compl_Iic]; ring
  by_cases hz : ∃ z, c₀ ≤ z ∧ f z = 0
  · -- the first zero β
    let Z : Set ℝ := {z | c₀ ≤ z ∧ f z = 0}
    have hZc : IsClosed Z := hf.cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hb : BddBelow Z := ⟨c₀, fun z hz => hz.1⟩
    have hβ : sInf Z ∈ Z := hZc.csInf_mem hz hb
    set β := sInf Z
    have hβ0 : c₀ < β := hβ.1.lt_of_ne fun h => by rw [h, hβ.2] at h0; exact h0.false
    have hz0 (x : ℝ) (hx : x ∈ Ioi β) : f x = 0 :=
      le_antisymm ((hA hβ.1 (hβ.1.trans hx.le) hx.le).trans hβ.2.le) (hd.nonneg x)
    have hz1 (x : ℝ) (hx : x ∈ Ioi β) : deriv f x = 0 := by
      have : f =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [Ioi_mem_nhds hx] with y hy; exact hz0 y hy
      rw [this.deriv_eq]; simp
    have g1 : ContinuousAt (fun c => ∫ x in Ioi c, D x) β := by
      have : (fun c => ∫ x in Ioi c, D x) = fun c => (∫ x in Ioi (0:ℝ), D x) -
          ∫ x in (0:ℝ)..c, D x := funext fun c => by
        rw [eI _ hD, eI _ hD, ← intervalIntegral.integral_Iic_sub_Iic hD.integrableOn hD.integrableOn]
        ring
      rw [this]
      exact (continuous_const.sub (intervalIntegral.continuous_primitive
        (fun a b => hD.intervalIntegrable) 0)).continuousAt
    have g2 : ∫ x in Ioi β, D x = 0 := by
      rw [← eD β hβ.1]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun x hx => by
        beta_reduce; rw [hz1 x hx]; norm_num]
      simp
    have g3 : lineCDF f β = 1 := by
      have := eI f hd.integrable β
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) hz0, hd.total] at this
      simp only [integral_zero] at this
      rw [lineCDF]; linarith
    have g4 := (g1.tendsto.eventually_lt_const (show _ < κ by rw [g2]; exact hκ)).and
      (((lineCDF_cont hd).tendsto β).eventually_const_lt (show 1-κ < lineCDF f β by rw [g3]; linarith))
    obtain ⟨c, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((g4.and (Ioi_mem_nhds hβ0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio β))).exists
    have k3 : c₀ < c := k3
    refine ⟨c, k3.le, (hd.nonneg c).lt_of_ne fun h => ?_, (eD c k3.le).trans_le k1.le,
      by linarith⟩
    exact (csInf_le hb (show c ∈ Z from ⟨k3.le, h.symm⟩)).not_gt k4
  · push Not at hz
    have g1 : Tendsto (fun c => ∫ x in Ioi c, D x) atTop (𝓝 0) := by
      have := ((aecover_Iic (tendsto_id (α := ℝ) (x := atTop))).integral_tendsto_of_countably_generated
        hD).const_sub (∫ x, D x)
      rw [sub_self] at this
      exact this.congr fun c => (eI _ hD c).symm
    obtain ⟨c, ⟨k1, k2⟩, k3⟩ := (((g1.eventually_lt_const hκ).and
      ((lineCDF_top hd).eventually_const_lt (show 1-κ < 1 by linarith))).and
        (eventually_ge_atTop c₀)).exists
    exact ⟨c, k3, (hd.nonneg c).lt_of_ne (hz c k3).symm, (eD c k3).trans_le k1.le, by linarith⟩

/-! ### Points between which F is concave -/

theorem Bent.anti {F : ℝ → ℝ} (h : Bent F θ p r q) (hθ : θ' ≤ θ) : Bent F θ' p r q := by
  refine ⟨h.1, h.2.1, lt_of_le_of_lt ?_ h.2.2⟩
  have := h.1.trans h.2.1
  gcongr

/-- F is concave where f falls. -/
theorem exists_bent {c : ℝ} (hf : RightH1 f c) (hA : AntitoneOn f (Ici c)) (hp : c ≤ p) (hpr : p < r)
    (hrq : r < q) (h : f r < f p) : ∃ θ > 0, Bent (lineCDF f) θ p r q := by
  have hd := hf.density
  have hc : ContinuousOn f (Icc p r) := hf.cont.mono fun x hx => hp.trans hx.1
  have g1 : f r*(r-p) < lineCDF f r - lineCDF f p := by
    rw [lineCDF_sub hd]
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpr
      (continuousOn_const (c := f r)) hc
      (fun x hx => hA (show c ≤ x by linarith [hx.1]) (show c ≤ r by linarith) hx.2)
      ⟨p, ⟨le_rfl, hpr.le⟩, h⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have g2 := (TailOf.falls ⟨hf, hA, le_rfl⟩).hi r q (by linarith) hrq.le
  have hrp : 0 < r-p := by linarith
  have hqr : 0 < q-r := by linarith
  have g3 : (lineCDF f q - lineCDF f r)*(r-p) < (lineCDF f r - lineCDF f p)*(q-r) := by
    calc _ ≤ f r*(q-r)*(r-p) := by gcongr
      _ = f r*(r-p)*(q-r) := by ring
      _ < _ := by gcongr
  have hqp : 0 < q-p := by linarith
  refine ⟨((lineCDF f r - lineCDF f p)*(q-r) - (lineCDF f q - lineCDF f r)*(r-p))/(4*(q-p)),
    div_pos (by linarith) (by positivity), hpr, hrq, ?_⟩
  have e : 2*(((lineCDF f r - lineCDF f p)*(q-r) - (lineCDF f q - lineCDF f r)*(r-p))/(4*(q-p)))*(q-p) =
      ((lineCDF f r - lineCDF f p)*(q-r) - (lineCDF f q - lineCDF f r)*(r-p))/2 := by
    field_simp; norm_num
  rw [e]; linarith

/-- What is needed at the right end. -/
structure RightEnd (f : ℝ → ℝ) (ν c b r₃ g₁ r₄ g₂ q θ : ℝ) : Prop where
  tail : TailOf f c (ν^3)
  pos : 0 < f c
  mass : 1 - lineCDF f c ≤ ν^3
  lt : c < b
  a3 : Bent (lineCDF f) θ b r₃ g₁
  a4 : Bent (lineCDF f) θ g₁ r₄ g₂
  room : g₂ < q
  top : 0 < f q
  small : 0 < θ
  high : θ < 1 - lineCDF f g₂

theorem RightEnd.anti {ν c b r₃ g₁ r₄ g₂ q : ℝ} (h : RightEnd f ν c b r₃ g₁ r₄ g₂ q θ) (h0 : 0 < θ')
    (hθ : θ' ≤ θ) : RightEnd f ν c b r₃ g₁ r₄ g₂ q θ' :=
  ⟨h.tail, h.pos, h.mass, h.lt, h.a3.anti hθ, h.a4.anti hθ, h.room, h.top, h0, hθ.trans_lt h.high⟩

theorem right_end (hd : SquareDensity f) (hf : ∀ c, 0 < f c → RightH1 f c) (hp : Pieces f) {ν : ℝ} (hν : 0 < ν) :
    ∃ c b r₃ g₁ r₄ g₂ q θ, RightEnd f ν c b r₃ g₁ r₄ g₂ q θ := by
  obtain ⟨c₀, h0, hA₀⟩ := hp.right_start hd
  obtain ⟨c, hc, h1, h2, h3⟩ := right_small (hf c₀ h0) h0 hA₀ (pow_pos hν 3)
  have hA : AntitoneOn f (Ici c) := hA₀.mono (Ici_subset_Ici.mpr hc)
  have hT : TailOf f c (ν^3) := ⟨hf c h1, hA, h2⟩
  -- the next point, with half the value
  have next (x : ℝ) (hx : c ≤ x) (h : 0 < f x) : ∃ y, x < y ∧ f y = f x/2 := by
    obtain ⟨y, h4, h5⟩ := hT.exists_level hx (half_pos h) (by linarith)
    exact ⟨y, h4.lt_of_ne fun h6 => by rw [← h6] at h5; linarith, h5⟩
  obtain ⟨b, b1, b2⟩ := next c le_rfl h1
  obtain ⟨r₃, c1, c2⟩ := next b (by linarith) (by linarith)
  obtain ⟨g₁, d1, d2⟩ := next r₃ (by linarith) (by linarith)
  obtain ⟨r₄, e1, e2⟩ := next g₁ (by linarith) (by linarith)
  obtain ⟨g₂, k1, k2⟩ := next r₄ (by linarith) (by linarith)
  obtain ⟨q, l1, l2⟩ := next g₂ (by linarith) (by linarith)
  obtain ⟨θ₁, t1, t2⟩ := exists_bent (hf c h1) hA (by linarith : c ≤ b) c1 d1 (by linarith)
  obtain ⟨θ₂, t3, t4⟩ := exists_bent (hf c h1) hA (by linarith : c ≤ g₁) e1 k1 (by linarith)
  have hm : 0 < 1 - lineCDF f g₂ := by
    have g1 := hT.falls.lo g₂ q (by linarith) l1.le
    have g2 := (lineCDF_mem hd q).2
    have g3 : 0 < f q*(q-g₂) := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨c, b, r₃, g₁, r₄, g₂, q, min (min θ₁ θ₂) ((1 - lineCDF f g₂)/2), hT, h1, h3, b1,
    t2.anti ((min_le_left _ _).trans (min_le_left _ _)),
    t4.anti ((min_le_left _ _).trans (min_le_right _ _)), l1, by linarith,
    lt_min (lt_min t1 t3) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩

/-- Reflection of the shape. -/
theorem Bent.refl (hf : SquareDensity f) (h : Bent (lineCDF (refl f)) θ p r q) :
    Bent (fun x => -lineCDF f x) θ (-q) (-r) (-p) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [refl_cdf hf, refl_cdf hf, refl_cdf hf] at h3
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

/-! ### The density on [0,1] -/

theorem unit_pieces (h : Core f γ p q) (hp : Pieces f) : PiecewiseMonotone (unitDens f p q) := by
  have hW := h.span_pos
  obtain ⟨k, t, h1, h2, h3, h4⟩ := hp
  -- the points on the line, and their images
  let a : ℝ → ℝ := fun u => lowEnd f p + span f p q*u
  have ha : Monotone a := fun u v huv => by simp only [a]; gcongr
  let g : ℝ → ℝ := fun x => max 0 (min 1 ((x-lowEnd f p)/span f p q))
  have hg : Monotone g := fun x y hxy => by simp only [g]; gcongr
  have hg01 (x : ℝ) : g x ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- on an interval between images the argument stays in the piece
  have up {x u : ℝ} (hu : g x ≤ u) (hu1 : u < 1) : x ≤ a u := by
    by_contra! h5
    have h6 : u < (x-lowEnd f p)/span f p q := by
      rw [lt_div_iff₀ hW]; simp only [a] at h5; linarith
    exact (lt_of_lt_of_le (lt_min hu1 h6) (le_max_right _ _)).not_ge hu
  have dn {x u : ℝ} (hu : u ≤ g x) (hu0 : 0 < u) : a u ≤ x := by
    by_contra! h5
    have h6 : (x-lowEnd f p)/span f p q < u := by
      rw [div_lt_iff₀ hW]; simp only [a] at h5; linarith
    exact (max_lt hu0 ((min_le_right _ _).trans_lt h6)).not_ge hu
  have hends := h.ends
  have a1 : q ≤ a 1 := by simp only [a, span]; linarith
  have a0 : a 0 ≤ p := by simp only [a]; linarith
  -- a monotone choice of points in a piece J of the line
  have key {J I : Set ℝ} (hJ : J.OrdConnected) (y : ℝ → ℝ) (hy : Monotone y) (hyJ : ∀ u ∈ I, y u ∈ J)
      (hya : ∀ u ∈ I, clamp p q (y u) = clamp p q (a u)) (hJm : MonotoneOn f J ∨ AntitoneOn f J) :
      MonotoneOn (unitDens f p q) I ∨ AntitoneOn (unitDens f p q) I := by
    have hu (u : ℝ) (hu : u ∈ I) : unitDens f p q u = span f p q * f (clamp p q (y u)) := by
      rw [unitDens, flat, hya u hu]
    -- clamped points are equal, or they stay in J
    have hcl (u : ℝ) (h1 : u ∈ I) (v : ℝ) (h2 : v ∈ I) (huv : u ≤ v) :
        clamp p q (y u) = clamp p q (y v) ∨ clamp p q (y u) ∈ J ∧ clamp p q (y v) ∈ J := by
      have hyy := hy huv
      by_cases h5 : q ≤ y u
      · left; rw [clamp_high h5 h.lt.le, clamp_high (h5.trans hyy) h.lt.le]
      by_cases h6 : y v ≤ p
      · left; rw [clamp_low q h6, clamp_low q (hyy.trans h6)]
      push Not at h5 h6
      right
      constructor
      · refine hJ.out (hyJ u h1) (hyJ v h2) ⟨?_, ?_⟩
        · exact (le_min h5.le le_rfl).trans (le_max_right _ _)
        · exact max_le h6.le ((min_le_right _ _).trans hyy)
      · refine hJ.out (hyJ u h1) (hyJ v h2) ⟨?_, ?_⟩
        · exact (le_min h5.le hyy).trans (le_max_right _ _)
        · exact max_le h6.le (min_le_right _ _)
    rcases hJm with hm | hm
    · refine .inl fun u h1 v h2 huv => ?_
      rw [hu u h1, hu v h2]
      rcases hcl u h1 v h2 huv with h3 | ⟨h3, h4⟩
      · rw [h3]
      · exact mul_le_mul_of_nonneg_left (hm h3 h4 (clamp_mono p q (hy huv))) hW.le
    · refine .inr fun u h1 v h2 huv => ?_
      rw [hu u h1, hu v h2]
      rcases hcl u h1 v h2 huv with h3 | ⟨h3, h4⟩
      · rw [h3]
      · exact mul_le_mul_of_nonneg_left (hm h3 h4 (clamp_mono p q (hy huv))) hW.le
  -- the argument is changed only where f is constant
  have low {x u : ℝ} (hu : g x ≤ u) (hu1 : u ≤ 1) : clamp p q (max x (a u)) = clamp p q (a u) := by
    rcases hu1.lt_or_eq with h5 | rfl
    · rw [max_eq_right (up hu h5)]
    · rw [clamp_high a1 h.lt.le, clamp_high (a1.trans (le_max_right _ _)) h.lt.le]
  have high {x u : ℝ} (hu : u ≤ g x) (hu0 : 0 ≤ u) : clamp p q (min x (a u)) = clamp p q (a u) := by
    rcases hu0.lt_or_eq with h5 | rfl
    · rw [min_eq_right (dn hu h5)]
    · rw [clamp_low q a0, clamp_low q ((min_le_right _ _).trans a0)]
  let τ : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ k+1 then g (t (i-1)) else 1
  have τ0 : τ 0 = 0 := rfl
  have τi (i : ℕ) (hi : i ≤ k) : τ (i+1) = g (t i) := by
    simp only [τ]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have τk (i : ℕ) (hi : k+1 < i) : τ i = 1 := by
    simp only [τ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨k+2, τ, monotone_nat_of_le_succ fun i => ?_, τ0, τk _ (by omega), fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [τ0, τi 0 (Nat.zero_le _)]; exact (hg01 _).1
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rcases lt_trichotomy j k with h5 | rfl | h5
    · rw [τi j h5.le, τi (j+1) h5]; exact hg (h1 (Nat.le_succ j))
    · rw [τi j le_rfl, τk _ (by omega)]; exact (hg01 _).2
    · rw [τk _ (by omega), τk _ (by omega)]
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [τ0, τi 0 (Nat.zero_le _)]
      exact key ordConnected_Iic (fun u => min (t 0) (a u)) (fun u v huv => min_le_min_left _ (ha huv))
        (fun u _ => min_le_left _ _) (fun u hu => high hu.2 hu.1) (.inl h2)
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rcases Nat.lt_or_ge j k with h5 | h5
    · rw [τi j h5.le, τi (j+1) h5]
      have hj : t j ≤ t (j+1) := h1 (Nat.le_succ j)
      refine key ordConnected_Icc (fun u => max (t j) (min (t (j+1)) (a u)))
        (fun u v huv => max_le_max_left _ (min_le_min_left _ (ha huv)))
        (fun u _ => ⟨le_max_left _ _, max_le hj (min_le_left _ _)⟩) (fun u hu => ?_) (h4 j h5)
      have hu0 := (hg01 (t j)).1.trans hu.1
      have hu1 := hu.2.trans (hg01 (t (j+1))).2
      rcases le_total (a u) (t (j+1)) with h6 | h6
      · rw [min_eq_right h6]; exact low hu.1 hu1
      · have h7 := high hu.2 hu0
        rw [min_eq_left h6] at h7 ⊢
        rw [max_eq_right hj, h7]
    · obtain rfl : j = k := by omega
      rw [τi j le_rfl, τk _ (by omega)]
      exact key ordConnected_Ici (fun u => max (t j) (a u)) (fun u v huv => max_le_max_left _ (ha huv))
        (fun u _ => le_max_left _ _) (fun u hu => low hu.1 hu.2) (.inr h3)

end OracleCount.StringLine
