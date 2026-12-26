module

public import PilotFine.Slope
public import PilotFine.NoiseSum
public import GridH1.Energy
public import GridGeneral.Fits

/-! # Cells of large energy inside one gap

A gap is an interval J = [p,q] on which a histogram h is close to its mean c, the height of J as a
single bin. The curve of h - f has two parts. The first has energy at most n |J|² ∫ g² and the like,
and the second is a line whose slope is the mass error of J over its length. The cells of depth d+j
on which the line has energy of order one are at most a constant times the squared normalized mass
error of J, and this is controlled by `noise_total`. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1
variable {f g h : ℝ → ℝ} {lam hi p q E R : ℝ} {n d j : ℕ} {X : Fin n → ℝ}

theorem disc_mass (hf : PosDens f g lam) (X : Fin n → ℝ) (hn : 0 < n) (hpq : p ≤ q) :
    (n:ℝ)*massErr f X p q = disc f X (prim f q) - disc f X (prim f p) := by
  unfold disc
  rw [before_times hf X hn, before_times hf X hn, massErr, sampleMass_eq X hpq]; ring

/-- A depth at which the cell length is comparable to t. -/
theorem scale_exists {t : ℝ} (h1 : t ≤ width d) (h2 : width (d+j) ≤ t) :
    ∃ k ≤ j, t ≤ width (d+k) ∧ width (d+k) ≤ 2*t := by
  induction j with
  | zero =>
    have := width_pos (d+0)
    exact ⟨0, le_rfl, by simpa using h1, by linarith⟩
  | succ j ih =>
    rcases le_or_gt (width (d+j)) t with h | h
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, by omega, hk'⟩
    · refine ⟨j, by omega, h.le, ?_⟩
      have := width_succ (d+j)
      rw [show d+j+1 = d+(j+1) by omega] at this
      linarith

theorem gap_cells (hf : PosDens f g lam) (s : Spot f lam hi 0 1) (hn : 0 < n)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (h1 : IntervalIntegrable h volume p q)
    (h2 : IntervalIntegrable (fun x => h x ^ 2) volume p q)
    (hE : ∫ x in p..q, (h x - sampleHeight X p q)^2 ≤ E) (hR : 0 ≤ R)
    (hw : prim f q - prim f p ≤ width d)
    (hnoise : ∀ k ≤ j, prim f q - prim f p ≤ width (d+k) →
      (disc f X (prim f q) - disc f X (prim f p))^2 ≤ 9*((21/20:ℝ)^k + R)*((n:ℝ)*width (d+k)))
    (S : Finset ℕ) (hS : ∀ k ∈ S, prim f p ≤ left (d+j) k ∧ right (d+j) k ≤ prim f q ∧
      lam < n*∫ x in hf.quant (left (d+j) k)..hf.quant (right (d+j) k), (h x - f x)^2) :
    (S.card:ℝ) ≤ 6*n/lam*(E + (q-p)^2*∫ x in p..q, g x ^ 2) +
      108*(hi/lam)^2*((21/20:ℝ)^j + R) := by
  have hlam := hf.pos
  have hhi := s.hi_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < q-p := sub_pos.mpr hpq
  have hw0 := width_pos (d+j)
  set Γ := ∫ x in p..q, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall hpq.le fun _ => sq_nonneg _
  set c := sampleHeight X p q
  -- the mean of f is a value of f
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope (prim f) f hpq
    (prim_cont hf.cont).continuousOn fun z _ => prim_deriv hf.cont z
  set e := massErr f X p q/(q-p)
  have hce : c - f z = e := by
    simp only [c, e, massErr, sampleHeight, hz']; ring
  have hosc (x) (hx : x ∈ Icc p q) : (f x - f z)^2 ≤ (q-p)*Γ := by
    rcases le_total x z with hxz | hxz
    · rw [← sq_abs, abs_sub_comm, sq_abs]
      exact GridH1.osc_sq hf.toDens hx.1 hxz hz.2.le
    · exact GridH1.osc_sq hf.toDens hz.1.le hxz hx.2
  let ψ (x : ℝ) := (h x - c)^2 + (f x - f z)^2
  have i1 : IntervalIntegrable (fun x => (h x - c)^2) volume p q := by
    have : (fun x => (h x - c)^2) = fun x => h x ^ 2 - 2*c*h x + c^2 := by ext x; ring
    rw [this]
    exact (h2.sub (h1.const_mul _)).add intervalIntegrable_const
  have i2 : IntervalIntegrable (fun x => (f x - f z)^2) volume p q :=
    ((hf.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have hψ : IntervalIntegrable ψ volume p q := i1.add i2
  have hψ0 (x) : 0 ≤ ψ x := by positivity
  have hψI : ∫ x in p..q, ψ x ≤ E + (q-p)^2*Γ := by
    rw [intervalIntegral.integral_add i1 i2]
    refine add_le_add hE ?_
    calc _ ≤ ∫ _ in p..q, (q-p)*Γ :=
          intervalIntegral.integral_mono_on hpq.le i2 intervalIntegrable_const hosc
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let a (k : ℕ) := hf.quant (left (d+j) k)
  let b (k : ℕ) := hf.quant (right (d+j) k)
  have hab (k) : a k < b k := hf.quant.strictMono (left_lt_right _ _)
  have hpa (k) (hk : k ∈ S) : p ≤ a k := by
    have := hf.quant.monotone (hS k hk).1
    rwa [hf.quant_prim] at this
  have hbq (k) (hk : k ∈ S) : b k ≤ q := by
    have := hf.quant.monotone (hS k hk).2.1
    rwa [hf.quant_prim] at this
  have hlen (k) (hk : k ∈ S) : lam*(b k-a k) ≤ width (d+j) ∧ width (d+j) ≤ hi*(b k-a k) := by
    have := s.time (T := 1) hf.cont zero_le_one (hp.trans (hpa k hk)) (hab k).le
      ((hbq k hk).trans hq)
    simp only [one_mul, a, b, hf.prim_quant, right_sub_left] at this
    exact this
  have hdis (U : Finset ℕ) (hU : U ⊆ S) :
      DisjointIntervals p q (fun k : ↥U => a k) (fun k => b k) := by
    refine ⟨fun k => hpa k (hU k.2), fun k => hab k, fun k => hbq k (hU k.2), ?_⟩
    intro k i hki
    rcases lt_or_gt_of_ne (show k.val ≠ i.val from fun e => hki (Subtype.ext e)) with h | h
    · exact Or.inl (hf.quant.monotone ((left_mono (d+j)).monotone h))
    · exact Or.inr (hf.quant.monotone ((left_mono (d+j)).monotone h))
  let S₁ := S.filter fun k => lam/6 < n*∫ x in a k..b k, ψ x
  let S₂ := S.filter fun k => lam/6 < n*((b k-a k)*e^2)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro k hk
    by_contra hnot
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, hk, true_and, not_or, not_lt] at hnot
    obtain ⟨n1, n2⟩ := hnot
    have h3 := (hS k hk).2.2
    have sub1 : IntervalIntegrable ψ volume (a k) (b k) :=
      restrict_interval hψ (hpa k hk) (hab k).le (hbq k hk)
    have hhf : IntervalIntegrable (fun x => (h x - f x)^2) volume (a k) (b k) := by
      refine restrict_interval ?_ (hpa k hk) (hab k).le (hbq k hk)
      have : (fun x => (h x - f x)^2) = fun x => h x ^ 2 - 2*(h x*f x) + f x ^ 2 := by ext x; ring
      rw [this]
      exact (h2.sub ((h1.mul_continuousOn hf.cont.continuousOn).const_mul _)).add
        ((hf.cont.pow 2).intervalIntegrable _ _)
    have h4 : ∫ x in a k..b k, (h x - f x)^2 ≤ ∫ x in a k..b k, (3*ψ x + 3*e^2) := by
      refine intervalIntegral.integral_mono_on (hab k).le hhf
        ((sub1.const_mul _).add intervalIntegrable_const) fun x _ => ?_
      simp only [ψ]
      rw [← hce]
      nlinarith [sq_nonneg ((h x - c)+(f x - f z)), sq_nonneg ((h x - c)-(c - f z)),
        sq_nonneg ((f x - f z)+(c - f z))]
    rw [intervalIntegral.integral_add (sub1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hn'.le
    change lam < n*∫ x in a k..b k, (h x - f x)^2 at h3
    linarith
  have hc₁ : (S₁.card:ℝ) ≤ 6*n/lam*(E+(q-p)^2*Γ) := by
    have h3 := (hdis S₁ (Finset.filter_subset _ _)).sum_integral_le hpq.le hψ hψ0
    have h4 : (S₁.card:ℝ)*(lam/6) ≤ n*∑ k : ↥S₁, ∫ x in a k..b k, ψ x := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Fintype.card_coe, ← Finset.card_univ,
        ← Finset.sum_const]
      exact Finset.sum_le_sum fun k _ => (Finset.mem_filter.mp k.2).2.le
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (h3.trans hψI) hn'.le)
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 6/lam by positivity)
    calc (S₁.card:ℝ) = 6/lam*(S₁.card*(lam/6)) := by field_simp
      _ ≤ _ := h6
      _ = _ := by ring
  have hc₂ : (S₂.card:ℝ) ≤ 108*(hi/lam)^2*((21/20:ℝ)^j+R) := by
    rcases S₂.eq_empty_or_nonempty with he | ⟨k, hk⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hkS, hk2⟩ := Finset.mem_filter.mp hk
    have h3 : (S₂.card:ℝ)*width (d+j) ≤ hi*(q-p) := by
      have h3 := (hdis S₂ (Finset.filter_subset _ _)).sum_integral_le hpq.le
        (intervalIntegrable_const (c := hi)) fun _ => hhi.le
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h3
      refine le_trans ?_ (h3.trans_eq (mul_comm _ _))
      rw [← nsmul_eq_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm]
      exact (hlen k (Finset.filter_subset _ _ k.2)).2
    set t := prim f q - prim f p
    have ht : width (d+j) ≤ t := by
      have h4 := hS k hkS
      have h5 := right_sub_left (d+j) k
      simp only [t]; linarith [h4.1, h4.2.1]
    have ht' : t ≤ hi*(q-p) := by
      have := (s.time (T := 1) hf.cont zero_le_one hp hpq.le hq).2
      simpa only [one_mul] using this
    obtain ⟨k', hk', h5, h6⟩ := scale_exists (j := j) hw ht
    have h7 := hnoise k' hk' h5
    rw [← disc_mass hf X hn hpq.le] at h7
    set Q := (21/20:ℝ)^j+R
    have hQ : 0 < Q := by positivity
    have hkQ : (21/20:ℝ)^k'+R ≤ Q :=
      add_le_add (pow_le_pow_right₀ (by norm_num) hk') le_rfl
    have h8 : (n*massErr f X p q)^2 ≤ 18*Q*n*(hi*(q-p)) := by
      calc _ ≤ 9*((21/20:ℝ)^k'+R)*(n*width (d+k')) := h7
        _ ≤ 9*Q*(n*(2*(hi*(q-p)))) := by
          have h9 : width (d+k') ≤ 2*(hi*(q-p)) := by linarith
          have := (width_pos (d+k')).le
          gcongr
        _ = _ := by ring
    have h9 : n*e^2 ≤ 18*Q*hi/(q-p) := by
      rw [le_div_iff₀ hL]
      have e1 : (n*massErr f X p q)^2 = n*(q-p)*(n*e^2*(q-p)) := by
        simp only [e]; field_simp
      rw [e1] at h8
      refine le_of_mul_le_mul_left ?_ (mul_pos hn' hL)
      linarith
    have h10 : lam^2 < 6*width (d+j)*(18*Q*hi/(q-p)) := by
      have h11 := (hlen k hkS).1
      have h12 : 0 ≤ n*e^2 := by positivity
      calc lam^2 = 6*lam*(lam/6) := by ring
        _ < 6*lam*(n*((b k-a k)*e^2)) := mul_lt_mul_of_pos_left hk2 (by positivity)
        _ = 6*(lam*(b k-a k))*(n*e^2) := by ring
        _ ≤ 6*width (d+j)*(n*e^2) := by gcongr
        _ ≤ _ := by gcongr
    have h13 : lam^2*(q-p) ≤ 108*width (d+j)*Q*hi := by
      have := mul_le_mul_of_nonneg_right h10.le hL.le
      calc _ ≤ _ := this
        _ = _ := by field_simp; ring
    refine le_of_mul_le_mul_right ?_ (show 0 < width (d+j)*lam^2 by positivity)
    calc (S₂.card:ℝ)*(width (d+j)*lam^2) = S₂.card*width (d+j)*lam^2 := by ring
      _ ≤ hi*(q-p)*lam^2 := by gcongr
      _ = hi*(lam^2*(q-p)) := by ring
      _ ≤ hi*(108*width (d+j)*Q*hi) := by gcongr
      _ = _ := by field_simp
  have h14 : (S.card:ℝ) ≤ S₁.card + S₂.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-- At a knot the integral of the histogram is the empirical distribution function. -/
theorem cum_knot {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B)
    (hX : ∀ i, 0 ≤ X i) (hp : p ∈ Ico (0:ℝ) 1) (hk : IsKnot B p) :
    ∫ x in (0:ℝ)..p, histogram X B x = leftCDF X p := by
  obtain ⟨e, he, h1⟩ := hB.covers p hp
  have h2 : e.1 = p := h1.1.eq_or_lt.resolve_right fun h => h1.2.not_ge (hk e he h)
  rw [hB.integral_eq_fittedCDF hX he ⟨h1.1, h1.2.le⟩, fittedCDF, h2, sub_self, zero_mul, add_zero]

/-- Between two knots of a best fit to a target the histogram is close to one bin. -/
theorem fit_near {G : ℕ} {φ t : ℝ → ℝ} {B : Bins} (ht : Continuous t) (hs : SlopeBound φ t)
    (hφ : SqInt φ) (hB : SharpRisk.GridFit t X G B) (hX : ∀ i, 0 ≤ X i) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q < 1) (hkp : IsKnot B p) (hkq : IsKnot B q) :
    ∫ x in p..q, (histogram X B x - sampleHeight X p q)^2 ≤ 4*((q-p)^2*∫ x in p..q, φ x ^ 2) := by
  have hL : 0 < q-p := sub_pos.mpr hpq
  set c := sampleHeight X p q with hc
  set Φ := ∫ x in p..q, φ x ^ 2
  have hrep := GridGeneral.fit_replace ht hB hp hpq hq.le hkp hkq
    (Patch.singleton (allowed := OnGrid G) hpq (hkp.allowed hB.1 ⟨hp, hpq.trans hq⟩)
      (hkq.allowed hB.1 ⟨hp.trans hpq.le, hq⟩))
  have hint {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) : IntervalIntegrable u volume p q :=
    restrict_interval hu hp hpq.le hq.le
  have h1 : IntervalIntegrable (histogram X B) volume p q := hint (hB.1.histogram_integrable X)
  have h2 : IntervalIntegrable (fun x => (histogram X B x - c)^2) volume p q :=
    hint (hB.1.integrate X (fun a _ => (a - c)^2) fun _ => continuous_const).1
  have h3 : IntervalIntegrable (fun x => (histogram X B x - c)*(t x - t p)) volume p q :=
    (h1.sub intervalIntegrable_const).mul_continuousOn (ht.sub continuous_const).continuousOn
  have h4 : IntervalIntegrable (fun x => (t x - c)^2) volume p q :=
    ((ht.sub continuous_const).pow 2).intervalIntegrable _ _
  have h5 : IntervalIntegrable (fun x => (t x - t p)^2) volume p q :=
    ((ht.sub continuous_const).pow 2).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun x => histogram X B x - c) volume p q :=
    h1.sub intervalIntegrable_const
  have hmean : ∫ x in p..q, (histogram X B x - c) = 0 := by
    have e1 : ∫ x in p..q, histogram X B x = leftCDF X q - leftCDF X p := by
      rw [← cum_knot hB.1 hX ⟨hp, hpq.trans hq⟩ hkp,
        ← cum_knot hB.1 hX ⟨hp.trans hpq.le, hq⟩ hkq,
        intervalIntegral.integral_interval_sub_left
          (restrict_interval (hB.1.histogram_integrable X) le_rfl (hp.trans hpq.le) hq.le)
          (restrict_interval (hB.1.histogram_integrable X) le_rfl hp (hpq.trans hq).le)]
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const, e1,
      intervalIntegral.integral_const, smul_eq_mul, hc, sampleHeight, sampleMass_eq X hpq.le]
    field_simp; ring
  have hrep' : ∫ x in p..q, (histogram X B x - t x)^2 ≤ ∫ x in p..q, (t x - c)^2 := by
    simpa [lossOf, binLossOf, SharpRisk.sqErr] using hrep
  have e2 : ∫ x in p..q, (histogram X B x - t x)^2 =
      (∫ x in p..q, (histogram X B x - c)^2) - 2*(∫ x in p..q, (histogram X B x - c)*(t x - t p)) +
      (∫ x in p..q, (t x - c)^2) := by
    have e3 : ∫ x in p..q, (histogram X B x - t x)^2 = ∫ x in p..q,
        ((histogram X B x - c)^2 - 2*((histogram X B x - c)*(t x - t p)) + (t x - c)^2 -
          2*(t p - c)*(histogram X B x - c)) := by
      congr 1; ext x; ring
    rw [e3, intervalIntegral.integral_sub ((h2.sub (h3.const_mul 2)).add h4) (h0.const_mul _),
      intervalIntegral.integral_add (h2.sub (h3.const_mul 2)) h4,
      intervalIntegral.integral_sub h2 (h3.const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmean]
    ring
  have h6 : 2*(∫ x in p..q, (histogram X B x - c)*(t x - t p)) ≤
      1/2*(∫ x in p..q, (histogram X B x - c)^2) + 2*∫ x in p..q, (t x - t p)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h2.const_mul _) (h5.const_mul _)]
    refine intervalIntegral.integral_mono_on hpq.le (h3.const_mul 2)
      ((h2.const_mul _).add (h5.const_mul _)) fun x _ => ?_
    nlinarith [sq_nonneg ((histogram X B x - c) - 2*(t x - t p))]
  have h7 : ∫ x in p..q, (t x - t p)^2 ≤ (q-p)^2*Φ := by
    calc _ ≤ ∫ _ in p..q, (q-p)*Φ :=
          intervalIntegral.integral_mono_on hpq.le h5 intervalIntegrable_const fun x hx =>
            hs.osc hφ hp le_rfl hx.1 hx.2 hq.le
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

end OracleCount.PilotFine
