module
public import RegularSecond.AIC.LogCurve

/-! # The selected loss and the hindsight gain on the critical band
See oracle/notes/regular-ranking.md sections 14.1 and 15.12. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

def Likely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) :=
  Tendsto (fun n => sampleLaw f n {X | ¬ P n X}) atTop (𝓝 0)

variable {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}

theorem Likely.and (p : Likely f P) (q : Likely f Q) :
    Likely f (fun n X => P n X ∧ Q n X) := by
  unfold Likely at *
  have h := p.add q
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro X bad
  by_cases u : P n X
  · exact .inr fun v => bad ⟨u,v⟩
  · exact .inl u

theorem Likely.imp (p : Likely f P) (h : ∀ᶠ n in atTop, ∀ X, P n X → Q n X) :
    Likely f Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono fun X b u => b (hn X u)

def profile (t : ℝ) := √(4+2*t+t^2)

theorem profile_zero : profile 0 = 2 := by norm_num [profile]

theorem profile_bound (t : ℝ) : profile t ≤ 2 + t/2 + t^2/4 := by
  have h := sq_sqrt (show 0 ≤ 4+2*t+t^2 by nlinarith [sq_nonneg (1+t)])
  unfold profile
  nlinarith [sq_nonneg (√(4+2*t+t^2) - 2)]

theorem profile_far {t : ℝ} (ht : 0 < t) :
    t-2 ≤ profile (-t) ∧ profile (-t) ≤ t+2 := by
  unfold profile
  constructor
  · nlinarith [sqrt_nonneg (4+2*(-t)+(-t)^2),
      sq_sqrt (show 0 ≤ 4+2*(-t)+(-t)^2 by nlinarith [sq_nonneg (1-t)])]
  · apply sqrt_le_iff.mpr
    constructor <;> nlinarith

def winsOn (I : Finset ℕ) (S : ℕ → ℝ) (m : ℕ) :=
  m ∈ I ∧ ∀ i ∈ I, S m ≤ S i

variable {I : Finset ℕ} {S L : ℕ → ℝ} {g t : ℝ}

def tilted (S L : ℕ → ℝ) (k : ℕ) (t : ℝ) (m : ℕ) :=
  S k - S m + t*(L m - L k)

theorem secant (hg : 0 < g)
    (z : Peak I (tilted S L k 0) (profile 0*g) (t^2/8*g))
    (u : Peak I (tilted S L k t) (profile t*g) (t^2/8*g))
    (w : winsOn I S m) :
    t*(L m - L k - g/2) ≤ t^2/2*g := by
  obtain ⟨i,hi,r⟩ := z.2
  have a := u.1 m w.1
  rw [profile_zero] at r
  unfold tilted at r a
  linarith only [r,a,w.2 i hi,mul_le_mul_of_nonneg_right (profile_bound t) hg.le]

theorem extract_cost (hg : 0 < g) (ht : 0 < t)
    (z : Peak I (tilted S L k 0) (profile 0*g) (t^2/8*g))
    (u : Peak I (tilted S L k t) (profile t*g) (t^2/8*g))
    (v : Peak I (tilted S L k (-t)) (profile (-t)*g) (t^2/8*g))
    (w : winsOn I S m) :
    |L m - L k - g/2| ≤ t*g := by
  have r := secant hg z u w
  have l := secant (t := -t) hg (by rw [neg_sq]; exact z) (by rw [neg_sq]; exact v) w
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith [mul_pos (sq_pos_of_pos ht) hg]

theorem extract_gain (hg : 0 < g) (ht : 0 < t)
    (z : Peak I (tilted S L k 0) (profile 0*g) (1*g))
    (y : Peak I (fun i => -(tilted S L k 0 i)) (profile 0*g) (1*g))
    (v : Peak I (tilted S L k (-t)) (profile (-t)*g) (1*g)) :
    Peak I (fun i => L k - L i) g (6/t*g) := by
  obtain ⟨b,d⟩ := profile_far ht
  rw [profile_zero] at z y
  have e : t*(6/t*g) = 6*g := by field_simp
  constructor
  · intro i hi
    have a := y.1 i hi
    have u := v.1 i hi
    unfold tilted at a u
    apply le_of_mul_le_mul_left _ ht
    linarith only [e,a,u,mul_le_mul_of_nonneg_right d hg.le]
  · obtain ⟨i,hi,u⟩ := v.2
    refine ⟨i,hi,?_⟩
    have a := z.1 i hi
    unfold tilted at a u
    apply le_of_mul_le_mul_left _ ht
    linarith only [e,a,u,mul_le_mul_of_nonneg_right b hg.le]

def scores (f : ℝ → ℝ) (r : Option Bool) (X : Fin n → ℝ) (m : ℕ) := observed f r 0 m X
def losses (f : ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) := kl f m X

theorem tilted_peak (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => Peak (band (optimum f f') (3/4) n)
      (tilted (scores f r X) (losses f X) (k n) t)
      (profile t * gainScale (optimum f f') n) (ε * gainScale (optimum f f') n) := by
  have eq (n : ℕ) (X : Fin n → ℝ) :
      tilted (scores f r X) (losses f X) (k n) t =
      fun m => -1 * (observed f r t m X - observed f r t (k n) X) := by
    ext m
    unfold tilted scores losses observed
    ring
  unfold Likely
  simp_rw [eq]
  exact critical_peak hf hc hb r (by norm_num : (-1:ℝ)^2 = 1) t hk he

theorem critical_cost (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m, winsOn (band (optimum f f') (3/4) n) (scores f r X) m →
      |kl f m X - kl f (k n) X - gainScale (optimum f f') n / 2| ≤
        ε * gainScale (optimum f f') n := by
  have u := fun t => tilted_peak hf hc hb r hk t (show 0 < ε^2/8 by positivity)
  refine (((u 0).and (u ε)).and (u (-ε))).imp ?_
  filter_upwards [gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n hg X h m hm
  exact extract_cost hg he h.1.1 h.1.2 h.2 hm

theorem critical_gain (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => Peak (band (optimum f f') (3/4) n)
      (fun m => kl f (k n) X - kl f m X)
      (gainScale (optimum f f') n) (ε * gainScale (optimum f f') n) := by
  have u := fun t => tilted_peak hf hc hb none hk t one_pos
  have v : Likely f fun n X => Peak (band (optimum f f') (3/4) n)
      (fun i => -(tilted (scores f none X) (losses f X) (k n) 0 i))
      (profile 0 * gainScale (optimum f f') n) (1 * gainScale (optimum f f') n) := by
    unfold Likely
    simpa only [profile, tilted,scores,zero_mul,add_zero,neg_sub,one_mul] using
      critical_peak hf hc hb none (by norm_num : (1:ℝ)^2 = 1) 0 hk one_pos
  refine (((u 0).and v).and (u (-(6/ε)))).imp ?_
  filter_upwards [gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n hg X h
  have a := extract_gain hg (show 0 < 6/ε by positivity) h.1.1 h.1.2 h.2
  rw [show 6/(6/ε) = ε by field_simp] at a
  exact a

private theorem ratio_bound {x y e δ : ℝ} (hg : 0 < g) (he : 0 < e)
    (hd : δ ≤ 1/2) (hδ : δ ≤ e/4)
    (hx : |x-g/2| ≤ δ*g) (hy : |y-g| ≤ δ*g) :
    0 < y ∧ |(-x)/y + 1/2| ≤ e := by
  have u := abs_le.mp hx
  have v := abs_le.mp hy
  have b : g/2 ≤ y := by linarith [mul_le_mul_of_nonneg_right hd hg.le]
  have p : 0 < y := by linarith
  refine ⟨p,?_⟩
  rw [show (-x)/y + 1/2 = (-x + y/2)/y by field_simp]
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hδ hg.le,
    mul_le_mul_of_nonneg_left b he.le,mul_pos he hg]

/-- The reference is deterministic and the two optimizations use the same band. -/
theorem critical_share (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Likely f fun n X => ∀ m i,
      winsOn (band (optimum f f') (3/4) n) (scores f r X) m →
      winsOn (band (optimum f f') (3/4) n) (losses f X) i →
      0 < kl f (k n) X - kl f i X ∧
      |(kl f (k n) X - kl f m X)/(kl f (k n) X - kl f i X) + 1/2| ≤ ε := by
  set δ := min (1/2) (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  refine ((critical_cost hf hc hb r hk hd).and (critical_gain hf hc hb hk hd)).imp ?_
  filter_upwards [gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n hg X u m i hm hi
  obtain ⟨b,j,hj,w⟩ := u.2
  have y : |kl f (k n) X - kl f i X - gainScale (optimum f f') n| ≤
      δ * gainScale (optimum f f') n := by
    have h : kl f i X ≤ kl f j X := hi.2 _ hj
    rw [abs_le]
    constructor <;> linarith [b i hi.1]
  simpa only [neg_sub] using
    ratio_bound hg he (min_le_left _ _) (min_le_right _ _) (u.1 m hm) y

end OracleCount.RegularSecond.AIC.LogScore
