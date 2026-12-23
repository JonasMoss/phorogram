module

public import PriceLimit.Reduce
public import PriceLimit.Chain
import Mathlib.Tactic

/-! # Lemma F

`sure_block` puts Lemma B for the three functionals into `one_path`, for fixed parameters. `lemF`
chooses the parameters: first N, then R, then η, then ps, then δ, and the price last. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {Λ : ℝ}

/-- Lemma F for fixed parameters, given the bound for the local times. -/
theorem sure_block (hB : LemB Λ) (hD : LemD) (hV : LemV) {N R p j n b : ℕ}
    {σ d δ η ps t A₀ : ℝ} {E : Set ((ℕ → ℝ) × ℝ)} (hN : 0 < N) (hR : 0 < R) (hp : 0 < p)
    (hj : 0 < j) (hσ : 0 < σ) (hd : p*j*d = σ) (hn : n = N*p*j) (hb : b = R*n)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hδR : δ ≤ 1/(2*√R))
    (hps1 : ps ≤ 1) (hA : 1 ≤ A₀) (h1 : R*N*σ < 1) (hτδ : R*N*σ ≤ δ)
    (hiii : 5*Λ*lgt (R*N*σ)^3*(R*N*σ)^(1/6:ℝ)*δ^(-(2/3):ℝ) ≤ 1)
    (ht : rate Λ A₀ (40 + √R*N^(5/2:ℝ)) (R*N*σ) δ ≤ t) (hE : MeasurableSet E)
    (hdep : ∀ z, DependsOn (fun g => (g, z) ∈ E) (Iio b))
    (hP : ∀ z, gaussLaw.real {g | (g, z) ∈ E} ≤ 15*√ps*Real.exp (-(|z|/√(R*N*σ))))
    (hnear : ∀ g z, (g, z) ∈ E →
      ∃ x < b, Near (2*δ*√(R*N*σ)) (fun x => z + path d g x) x)
    (hcl : ∀ (g u : ℕ → ℝ) (z : ℝ), (g, z) ∉ E → (∀ x ≤ b, |u x| ≤ 2*δ*√(R*N*σ)) →
      ∀ i < R, Close d (η*σ)
        (zer (fun x => z + path d g x - u x) 1 (i*n) ((i+1)*n))
        (zer (fun x => z + path d g x) j (i*n) ((i+1)*n))) :
    Sure fun m g => (∀ u, Curve d Λ m u → ∀ i : ℕ, 4^i*b*d < 1 →
        locT d (4^i*b) m (fun x => path d g x - u x) ≤ A₀*(m*d)) → ∀ u, Curve d Λ m u →
      |mrg (σ^3) d (zer (fun x => path d g x - u x) 1 0 m) 0 m / σ^(5/2:ℝ) -
        aN N p * locT d b m (fun x => path d g x - u x)| ≤
          √σ + errF Λ A₀ N R η ps δ σ t * (m*d) := by
  have hd0 := mesh_pos hp hj hσ hd
  have hlen : (b:ℝ)*d = R*N*σ := by rw [hb, hn]; exact len_block hd
  have hn0 : 0 < n := by rw [hn]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hτ : 0 < (R:ℝ)*N*σ := by positivity
  have hN1 : (1:ℝ) ≤ N^(5/2:ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hc : √(R:ℝ) ≤ √R*N^(5/2:ℝ) := le_mul_of_one_le_right (Real.sqrt_nonneg _) hN1
  have hc0 : 0 ≤ √(R:ℝ)*N^(5/2:ℝ) := by positivity
  set B := 40 + √(R:ℝ)*N^(5/2:ℝ)
  -- the three functionals
  have lM : Local d b B (XM σ d R n j) := by
    subst hb hn; exact local_XM hN hR hp hj hσ hd h1
  have lV : Local d b B (XV d (2*δ*√(R*N*σ)) R n) := by
    subst hb hn; exact (local_XV hN hR hp hj hσ hd h1 hδ hδR hV).mono (by linarith)
  have lE := local_XE (d := d) (b := b) (r := 2*δ*√(R*N*σ)) (E := E) (ps := ps)
    (by rw [hlen]; exact hτ) (by rw [hlen]; exact h1) (by rw [hlen]; exact r_le hR hδR) hps1 hE
    hdep (by rw [hlen]; exact hP) hnear
  rw [hlen] at lE
  have lE1 := lE.1.mono (B' := B) (by linarith)
  have mM (z : ℝ) := hD.2 N R p j σ d z hN hR hp hj hσ hd
  have mV (z : ℝ) := hV N R p j σ d δ z hN hR hp hj hσ hd hδ hδR
  rw [← hn] at mM mV
  -- the top length
  obtain ⟨I, hI, hI1⟩ := exists_top hτ h1
  rw [← hlen, ← mul_assoc] at hI hI1
  have hev : ∀ M : ℕ, 0 < M → ∃ S : Set (ℕ → ℝ), MeasurableSet S ∧
      gaussLaw.real S ≤ 3*failP d (R*N*σ) ((M*(4^I*b):ℕ):ℝ) ∧ ∀ g, g ∉ S →
        (∀ u, Curve d Λ (M*(4^I*b)) u → ∀ i : ℕ, 4^i*b*d < 1 →
          locT d (4^i*b) (M*(4^I*b)) (fun x => path d g x - u x) ≤
            A₀*((M*(4^I*b):ℕ)*d)) → ∀ u, Curve d Λ (M*(4^I*b)) u →
        |mrg (σ^3) d (zer (fun x => path d g x - u x) 1 0 (M*(4^I*b))) 0 (M*(4^I*b)) /
          σ^(5/2:ℝ) - aN N p * locT d b (M*(4^I*b)) (fun x => path d g x - u x)| ≤
            √σ + errF Λ A₀ N R η ps δ σ t * ((M*(4^I*b):ℕ)*d) := fun M hM => by
    obtain ⟨G, v, hG, hX⟩ := hB d δ b I M hd0 hb0 hM hI hI1 (by rwa [hlen]) hδ1 (by rwa [hlen])
    obtain ⟨S1, m1, p1, q1⟩ := hX A₀ B _ hA (by linarith) lM
    obtain ⟨S2, m2, p2, q2⟩ := hX A₀ B _ hA (by linarith) lV
    obtain ⟨S3, m3, p3, q3⟩ := hX A₀ B _ hA (by linarith) lE1
    rw [hlen] at p1 p2 p3 q1 q2 q3
    simp only [hlen] at hG
    rw [← mul_assoc M]
    refine ⟨S1 ∪ S2 ∪ S3, (m1.union m2).union m3, ?_, fun g hg hT u hu => ?_⟩
    · have h2 := measureReal_union_le (μ := gaussLaw) (S1 ∪ S2) S3
      have h3 := measureReal_union_le (μ := gaussLaw) S1 S2
      unfold failP
      linarith
    · simp only [mem_union, not_or] at hg
      obtain ⟨hG1, hG2, hG3⟩ := hG (path d g) u hu
      have hT' : ∀ u, Curve d Λ (M*4^I*b) u → ∀ i ≤ I, locT d (4^i*b) (M*4^I*b)
          (fun x => path d g x - u x) ≤ A₀*((M*4^I*b:ℕ)*d) := fun u hu i hi => by
        refine hT u hu i (lt_of_le_of_lt ?_ hI1)
        gcongr
        norm_num
      have hmono : rate Λ A₀ B (R*N*σ) δ*((M*4^I*b:ℕ)*d) ≤ t*((M*4^I*b:ℕ)*d) := by gcongr
      exact one_path (E := E) (G := G (path d g) u) (v := v (path d g) u) (η := η) (ps := ps)
        hN hR hp hj hσ hd hn hb (by positivity) hη hη1 hδ hδ1 (hD.1 N p).1 (hD.1 N p).2 hG1 hG2
        hG3 (fun y => by
          have h2 := hT' _ (hu.add y) 0 (Nat.zero_le _)
          simpa only [pow_zero, one_mul, sub_add_eq_sub_sub] using h2) hcl
        mM mV
        lE.2 ((q1 g hg.1.1 hT' u hu).trans hmono) ((q2 g hg.1.2 hT' u hu).trans hmono)
        ((q3 g hg.2 hT' u hu).trans hmono)
  choose! S hS using hev
  refine sure_of (k := 4^I*b) (by positivity) (B := S)
    (e := fun M => 3*failP d (R*N*σ) ((M*(4^I*b):ℕ):ℝ)) ?_ hS
  simpa using (failP_tendsto hd0 hτ h1.le (k := 4^I*b) (by positivity)).const_mul 3

/-! ### Limits -/

theorem rpow_zero_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => x^s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem lgt_limit (k : ℕ) {s : ℝ} (hs : k/120 < s) :
    Tendsto (fun x : ℝ => lgt x^k*x^s) (𝓝[>] 0) (𝓝 0) := by
  have h := (rpow_zero_limit (sub_pos.2 hs)).const_mul (120^k:ℝ)
  rw [mul_zero] at h
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [h1] with x hx
    have := one_le_lgt hx.1.le hx.2
    have := hx.1
    positivity
  · filter_upwards [h1] with x hx
    have h2 := one_le_lgt hx.1.le hx.2
    have h0 := hx.1
    calc _ ≤ (120*x^(-(1/120):ℝ))^k*x^s := by gcongr; exact lgt_le h0
      _ = 120^k*(x^(s-k/120)) := by
        rw [mul_pow, ← Real.rpow_natCast (x^(-(1/120):ℝ)), ← Real.rpow_mul h0.le, mul_assoc,
          ← Real.rpow_add h0]
        congr 2; ring

theorem root_log_limit :
    Tendsto (fun R : ℕ => √((1 + Real.log R)/√R)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  have h2 := tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)
  have h3 := (h2.add h1).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at h3
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  refine h4.congr fun R => ?_
  simp only [Function.comp]
  rw [Real.rpow_neg (Nat.cast_nonneg R), ← Real.sqrt_eq_rpow]
  congr 1; rw [add_div, one_div]

/-- All conditions on the price for fixed N, R and δ. -/
theorem small_price {N R : ℕ} {A₀ B c δ τ₁ t κ : ℝ} (hN : 0 < N) (hR : 0 < R) (hδ : 0 < δ)
    (hτ₁ : 0 < τ₁) (ht : 0 < t) (hκ : 0 < κ) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      R*N*σ < 1 ∧ R*N*σ ≤ δ ∧ R*N*σ ≤ τ₁ ∧
      5*Λ*lgt (R*N*σ)^3*(R*N*σ)^(1/6:ℝ)*δ^(-(2/3):ℝ) ≤ 1 ∧
      rate Λ A₀ B (R*N*σ) δ ≤ t ∧ √σ ≤ κ ∧
      (2*√σ*R + c*√(R*N*σ))*(Λ/δ^2) ≤ κ := by
  have hc : (0:ℝ) < R*N := by positivity
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsc : Tendsto (fun x : ℝ => R*N*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using hid.const_mul (R*N:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hc hx
  have hsq : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hid
    rwa [Real.sqrt_zero] at this
  have l1 := (hid.comp hsc)
  have l2 : Tendsto (fun x => 5*Λ*lgt x^3*x^(1/6:ℝ)*δ^(-(2/3):ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (lgt_limit 3 (s := 1/6) (by norm_num)).const_mul (5*Λ*δ^(-(2/3):ℝ))
    rw [mul_zero] at this
    exact this.congr fun x => by ring
  have l3 : Tendsto (fun x => rate Λ A₀ B x δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (lgt_limit 2 (s := 1/12) (by norm_num)).const_mul (800*Λ*A₀*B*δ^(-(1/3):ℝ))
    have h2 := (rpow_zero_limit (s := 3/2) (by norm_num)).const_mul (2*B)
    have h3 := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at h3
    exact h3.congr fun x => by unfold rate; ring
  have l4 : Tendsto (fun x : ℝ => (2*√x*R + c*√(R*N*x))*(Λ/δ^2)) (𝓝[>] 0) (𝓝 0) := by
    have := (((hsq.const_mul 2).mul_const (R:ℝ)).add ((hsq.comp hsc).const_mul c)).mul_const
      (Λ/δ^2)
    simpa using this
  have hev := ((l1.eventually_lt_const one_pos).and ((l1.eventually_le_const hδ).and
    ((l1.eventually_le_const hτ₁).and (((l2.comp hsc).eventually_le_const one_pos).and
      (((l3.comp hsc).eventually_le_const ht).and ((hsq.eventually_le_const hκ).and
        (l4.eventually_le_const hκ)))))))
  obtain ⟨σ₀, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  exact ⟨σ₀, h0, fun σ h2 h3 => h1 ⟨h2, h3⟩⟩

/-- **Lemma F.** -/
theorem lemF {Λ : ℝ} (_hΛ : 1 ≤ Λ) (hB : LemB Λ) (hC : LemC Λ) (hD : LemD) (hE : LemE)
    (hV : LemV) : LemF aN Λ := by
  intro ε hε
  obtain ⟨τ₁, A, C, hτ₁, -, -, hC1, -⟩ := hC
  set A₀ := max A 1
  have hA : 1 ≤ A₀ := le_max_right _ _
  have hA0 : 0 < A₀ := by linarith
  set T := 1960*A₀+1
  have hT : 0 < T := by positivity
  -- N
  obtain ⟨N, hN⟩ := exists_nat_gt ((16*T/ε)^2)
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have hN0 : 0 < N := Nat.cast_pos.1 hN'
  have bN : 2/√N*T ≤ ε/8 := by
    have h1 : 16*T/ε ≤ √N := Real.le_sqrt_of_sq_le hN.le
    rw [div_le_iff₀ hε] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  -- R
  obtain ⟨R, hR0, bR⟩ : ∃ R : ℕ, 0 < R ∧ 8610*√((1 + Real.log R)/√R)*A₀ ≤ ε/8 := by
    have h1 := (root_log_limit.const_mul 8610).mul_const A₀
    rw [mul_zero, zero_mul] at h1
    obtain ⟨R, h2, h3⟩ := ((h1.eventually_le_const (by positivity : 0 < ε/8)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨R, h3, h2⟩
  have hR' : (0:ℝ) < R := Nat.cast_pos.2 hR0
  set c0 := √(R:ℝ)*N^(5/2:ℝ) with hc0
  have hc0' : 0 < c0 := by positivity
  -- η and ps
  set η := min 1 (ε/8/(4*N^(5/2:ℝ)*T))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have bη : 4*N^(5/2:ℝ)*η*T ≤ ε/8 := by
    have h1 : η ≤ ε/8/(4*N^(5/2:ℝ)*T) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set y := ε/8/(c0*1050*A₀)
  have hy : 0 < y := by positivity
  set ps := min 1 (y^2)
  have hps : 0 < ps := lt_min one_pos (by positivity)
  have bp : c0*(1050*√ps*A₀) ≤ ε/8 := by
    have h1 : √ps ≤ y := Real.sqrt_le_iff.2 ⟨hy.le, min_le_right _ _⟩
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- δ
  obtain ⟨δ₀, hδ₀, hδ₀1, hE1⟩ := hE N R η ps hN0 hR0 hη (min_le_left _ _) hps
  set δ := min δ₀ (min (1/(2*√R)) (ε/8/(7000*A₀)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by positivity) (by positivity))
  have hδδ : δ ≤ δ₀ := min_le_left _ _
  have hδR : δ ≤ 1/(2*√R) := (min_le_right _ _).trans (min_le_left _ _)
  have bδ : 7000*δ*A₀ ≤ ε/8 := by
    have h1 : δ ≤ ε/8/(7000*A₀) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨p₀, hp₀, hE2⟩ := hE1 δ hδ hδδ
  -- the rate and the price
  set t := min 1 (ε/8/(c0+1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have bt : c0*t + t ≤ ε/8 := by
    have h1 : t ≤ ε/8/(c0+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨σ₀, hσ₀, hsm⟩ := small_price (Λ := Λ) (A₀ := A₀) (B := 40 + c0) (c := c0+31) hN0 hR0
    hδ hτ₁ ht (by positivity : 0 < ε/16)
  refine ⟨N, R, p₀, σ₀, hN0, hR0, hp₀, hσ₀, fun p j σ d hp hpp hj hσ hσ1 hd => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsm σ hσ hσ1
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := hE2 p j σ d hp hpp hj hσ hd
  have hd0 := mesh_pos hp hj hσ hd
  have hlen : ((R*(N*p*j):ℕ):ℝ)*d = R*N*σ := len_block hd
  have hF := sure_block hB hD hV hN0 hR0 hp hj hσ hd rfl rfl hη.le (min_le_left _ _) hδ
    (hδδ.trans hδ₀1) hδR (min_le_left _ _) hA s1 s2 s4 s5 e1 e2 e3 e4 e5
  have hCd := hC1 d (R*(N*p*j)) hd0 (by positivity) (by rwa [hlen])
  refine (hCd.and hF).mono ?_
  have hmul : R*N*p*j = R*(N*p*j) := by ring
  rw [hmul]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/d)]
    with m hm g hg u hu
  have hl : 1 ≤ m*d := by rwa [div_le_iff₀ hd0] at hm
  refine (hg.2 (fun u hu i hi => (hg.1 u hu i hi).1.trans ?_) u hu).trans ?_
  · gcongr; exact le_max_left _ _
  have herr : errF Λ A₀ N R η ps δ σ t ≤ 6*(ε/8) + ε/16 := by
    unfold errF
    rw [← hc0]
    have h1 : (2/√N + 4*N^(5/2:ℝ)*η)*(1960*A₀+t) ≤ (2/√N + 4*N^(5/2:ℝ)*η)*T := by
      have : 1960*A₀+t ≤ T := by linarith
      gcongr
    linarith
  calc _ ≤ ε/16*(m*d) + (6*(ε/8) + ε/16)*(m*d) := by
        refine add_le_add (s6.trans ?_) (by gcongr)
        exact le_mul_of_one_le_right (by positivity) hl
    _ = 7/8*ε*(m*d) := by ring
    _ ≤ 1*ε*(m*d) := by gcongr; norm_num
    _ = _ := by ring

end OracleCount.PriceLimit
