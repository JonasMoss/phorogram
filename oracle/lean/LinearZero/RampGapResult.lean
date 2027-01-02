module

public import LinearZero.RampSeparation

/-!
# A quantitative gap and certified exact counts for the ramp

At the adaptive probe scales, force separation holds at every centre
with room to probe. The gap estimate and correctness of a passing round
therefore require no additional separation assumption.
-/

open Set MeasureTheory Filter
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {n : ℕ} {X Y : Fin n → ℝ} {P : List Knot} {e s τ M : ℝ} {p : ℝ → ℝ}

theorem forceScale_le_one (hn : 0 < n) : forceScale n ≤ 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h9 : 1 ≤ (n:ℝ)^9 := one_le_pow₀ hn1
  unfold forceScale
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem separation_at_centre (hn : 0 < n) (hy : Room Y s) (hs : 0 < s)
    (he : 0 < e) (he' : e ≤ (forceScale n)^2/(128*(4096*(n:ℝ)^5))) :
    Separation Y e (forceScale n) := by
  obtain ⟨hi,inj,_⟩ := shifted hy hs ⟨0,hn⟩ (t := 0) (by simpa using hs.le)
  simp only [shiftAt,add_zero,Function.update_eq_self] at hi inj
  apply force_separation hn hi inj he.le
  apply he'.trans_lt
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h15 : 1 ≤ (n:ℝ)^15 := one_le_pow₀ hn1
  unfold forceScale
  field_simp
  linarith

/-- Outer probability of two distinct near-optimal compositions for iid
observations with bounded density. There is no union over compositions. -/
theorem nearTie_probability (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n)
    (he : 0 < e) (he' : e ≤ (forceScale n)^2/(128*(4096*(n:ℝ)^5))) :
    let s := 16*e/forceScale n
    sampleLaw p n {X | NearTie X e} ≤ ENNReal.ofReal
      ((n:ℝ) * M * (2*n*s + 8*(4096*(n:ℝ)^5 + n*(256*(n:ℝ)^3))*s/forceScale n)) := by
  have ha := forceScale_pos hn
  exact gap_probability hp hM hden hn ha (forceScale_le_one hn) he he'
    (fun _ hy => separation_at_centre hn hy (by positivity) he he')

/-- Once the numerical test passes, the entire composition and both count
extremes are certified throughout the input error box. -/
theorem certified_probe (hn : 0 < n) (j : ℕ) (hs : s = probe n (forceScale n) j)
    (he : e = forceScale n*s/16)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) (ht : Pass Y s e τ U) (hτ : τ ≤ e/8)
    (herr : ∀ i, |Y i-X i| ≤ e/(16*(256*(n:ℝ)^3)))
    (hp : IsPartition Y P) (hw : loss ramp n P = U Y) :
    (∀ Q, IsOptimal ramp X Q → composition Q = composition P) ∧
      mMin ramp X = bins P ∧ mMax ramp X = bins P := by
  have ha := forceScale_pos hn
  have ha' := forceScale_le_one hn
  have hs0 : 0 < s := hs.symm ▸ probe_pos hn ha j
  have he0 : 0 < e := by rw [he]; positivity
  have he' : e ≤ (forceScale n)^2/(128*(4096*(n:ℝ)^5)) := by
    rw [he,hs,probe]
    have le : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ forceScale n*(forceScale n/(8*(4096*(n:ℝ)^5))*1)/16 := by gcongr
      _ = _ := by ring
  obtain ⟨_,h1,hsmall,hscale,hcurv⟩ := scale hn ha ha' he0 he' (s := s) (by rw [he]; field_simp)
  exact exact_of_pass hn hs0 h1 hsmall hscale hcurv ha' hu ht hτ herr hp hw
    (separation_at_centre hn ht.1 hs0 he0 he')

/-- Almost surely, every sufficiently precise round passes and returns the
true optimal composition, uniformly over all admissible numerical choices. -/
theorem ae_eventually_exact (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n) :
    ∀ᵐ X ∂sampleLaw p n, ∀ᶠ j in atTop,
      let s := probe n (forceScale n) j
      let e := forceScale n*s/16
      ∀ Y : Fin n → ℝ, (∀ i, |Y i-X i| ≤ e/(16*(256*(n:ℝ)^3))) →
        Room Y s ∧ ∀ τ U, τ ≤ e/8 → Accurate Y s τ U → Pass Y s e τ U ∧
          ∀ P, IsPartition Y P → loss ramp n P = U Y →
            (∀ Q, IsOptimal ramp X Q → composition Q = composition P) ∧
            mMin ramp X = bins P ∧ mMax ramp X = bins P := by
  filter_upwards [ae_eventually_pass hp hM hden hn (forceScale_pos hn) (forceScale_le_one hn)]
    with X hX
  filter_upwards [hX] with j hj
  intro s e Y herr
  refine ⟨Classical.byContradiction fun h => hj ⟨Y,herr,.inl h⟩,?_⟩
  intro τ U hτ hu
  have ht : Pass Y s e τ U := Classical.byContradiction fun h => hj ⟨Y,herr,.inr ⟨τ,U,hτ,hu,h⟩⟩
  exact ⟨ht,fun _ hP hw => certified_probe hn j rfl rfl hu ht hτ herr hP hw⟩

private theorem polynomial_bound (hn : 0 < n) (hM : 1 ≤ M) (he : 0 < e)
    (hp : IsDensity p) (hden : ∀ᵐ x ∂volume, p x ≤ M) :
    sampleLaw p n {X | NearTie X e} ≤ ENNReal.ofReal (56000000000000*M*n^24*e) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 := zero_le_one.trans hM
  rcases le_or_gt e ((forceScale n)^2/(128*(4096*(n:ℝ)^5))) with h|h
  · apply (nearTie_probability hp hM0 hden hn he h).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (320000*(n:ℝ)^11 + 3276800000000*n^23 + 52428800000000*n^24)*M*e := by
        unfold forceScale
        field_simp
        ring
      _ ≤ (320000*(n:ℝ)^24 + 3276800000000*n^24 + 52428800000000*n^24)*M*e := by
        gcongr <;> norm_num
      _ ≤ _ := by
        rw [show (56000000000000:ℝ)*M*n^24*e = (56000000000000*(n:ℝ)^24)*M*e by ring]
        gcongr
        linarith [show 0 ≤ (n:ℝ)^24 by positivity]
  have : IsProbabilityMeasure (sampleLaw p n) := by
    have := hp.isProbabilityMeasure
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => obsLaw p))
    infer_instance
  refine prob_le_one.trans ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1:ℝ) ≤ 56000000000000*1*n^24*((forceScale n)^2/(128*(4096*(n:ℝ)^5))) := by
      unfold forceScale
      field_simp
      linarith
    _ ≤ _ := by gcongr

/-- A single polynomial bound for all tolerances, including zero.
Above the probe range the displayed upper bound already exceeds one. -/
theorem nearTie_polynomial (hp : IsDensity p) (hden : ∀ᵐ x ∂volume, p x ≤ M)
    (hn : 0 < n) (he : 0 ≤ e) :
    sampleLaw p n {X | NearTie X e} ≤ ENNReal.ofReal (56000000000000*M*n^24*e) := by
  have hM : 1 ≤ M := by
    have h := intervalIntegral.integral_mono_ae (μ := volume) (g := fun _ : ℝ => M)
      zero_le_one hp.integrable.intervalIntegrable intervalIntegrable_const hden
    simpa [hp.total] using h
  have hc : Continuous fun u : ℝ => ENNReal.ofReal (56000000000000*M*n^24*u) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
  refine ge_of_tendsto (hc.continuousWithinAt (x := e) (s := Ioi e)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  refine le_trans (measure_mono ?_) (polynomial_bound hn hM (he.trans_lt hu) hp hden)
  rintro X ⟨P,Q,hP,hQ,lP,lQ,diff⟩
  exact ⟨P,Q,hP,hQ,lP.trans (add_le_add_right (le_of_lt hu) _),
    lQ.trans (add_le_add_right (le_of_lt hu) _),diff⟩

end LinearZero.GapIntegral
