import MenuOrder.Excess
import GridH1.Energy

/-! # The excess of every menu is at least c min((nG)^(-1/2), 1/G)

`dens_lower`: the bound for a density on [0,1] and all G ≥ n^(1/3), uniformly in the menu. The grid
that is added to the menu has a multiple of n^(1/3) cells. It makes the menu fine enough for the
blocks, and it changes neither the order of G nor the direction of the bound. -/

open MeasureTheory Set Real Filter
open scoped Classical Topology
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {a lo hi A B w R H K ζ μ ε η κ L d T : ℝ}

theorem ne_place (hD : Dens f g) (n : ℕ) (y : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ≠ y := by
  have := hD.prob
  have hac : densLaw f ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  exact ae_all_iff.mpr fun i => (measurePreserving_eval
    (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae (hac.ae_le (Measure.ae_ne volume y))

/-- The menu M with 0, 1 and the multiples of 1/N. -/
def fine (M : Finset ℝ) (N : ℕ) : Finset ℝ :=
  (M ∪ {0,1}) ∪ (Finset.range (N+1)).image fun i : ℕ => (i:ℝ)/N

theorem fine_card (M : Finset ℝ) (N : ℕ) : (fine M N).card ≤ M.card + N + 3 := by
  have h1 := Finset.card_union_le (M ∪ {0,1}) ((Finset.range (N+1)).image fun i : ℕ => (i:ℝ)/N)
  have h2 := Finset.card_union_le M {0,1}
  have h3 : ({0,1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have h4 := Finset.card_image_le (s := Finset.range (N+1)) (f := fun i : ℕ => (i:ℝ)/N)
  rw [Finset.card_range] at h4
  unfold fine; omega

theorem fine_sub (M : Finset ℝ) (N : ℕ) : (M ∪ {0,1} : Set ℝ) ⊆ (fine M N : Set ℝ) := by
  intro x hx
  simp only [fine, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton]
  exact .inl hx

theorem fine_grid {M : Finset ℝ} {N : ℕ} {x : ℝ} (hx : OnGrid N x) : x ∈ (fine M N : Set ℝ) := by
  obtain ⟨j, hj, rfl⟩ := hx
  exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
    ⟨j, Finset.mem_range.2 (by omega), rfl⟩))

theorem part_mono {S S' : ℝ → Prop} {C : Bins} (h : PartitionOn S C) (hS : ∀ x, S x → S' x) :
    PartitionOn S' C :=
  ⟨h.proper, fun e he => ⟨hS _ (h.knots e he).1, hS _ (h.knots e he).2⟩, h.sep, h.covers⟩

theorem large_fine (C : Consts a lo hi w R H K ζ μ ε η κ L d) (sp : Spot f lo hi A B) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Finset ℝ) (N : ℕ), (hi/μ)*(n:ℝ)^(1/3:ℝ) ≤ N →
      Large f a lo hi A B R μ ε ((n:ℝ)^(1/3:ℝ)) (1/N) (fine M N : Set ℝ) := by
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hμ := C.sizes.μ0
  have hε := C.ε0
  have hAB := sub_pos.2 sp.lt
  have hR := C.R2.2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (1/ε),
    ht.eventually_ge_atTop (|a| *(R*(R+1))/lo^2/μ), ht.eventually_ge_atTop (4*(R/lo)/(B-A))]
    with n h1 h2 h3 h4 M N hN
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  have hN0 : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  refine ⟨h1, (one_div_le hT hε).2 h2, by rwa [div_le_iff₀' hμ] at h3,
    by rwa [div_le_iff₀' hAB] at h4, by positivity, ?_, fun x hx hx' => ?_⟩
  · rw [mul_one_div, div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left hN hμ.le
    refine le_of_eq_of_le ?_ this
    field_simp
  · obtain ⟨-, -, r3, r4⟩ := GridH1.round_pair hN1 hx
    refine ⟨_, fine_grid ⟨⌈x*N⌉₊, ?_, rfl⟩, r3, r4⟩
    have : ((⌈x*N⌉₊:ℕ):ℝ)/N ≤ 1 := r4.trans hx'
    rw [div_le_one hN0] at this
    exact_mod_cast this

theorem scale_le {T G : ℝ} (hT : 1 ≤ T) (hG : T ≤ G) {e : ℝ} (he : e = min (√(T/G)) (T^2/G)) :
    0 < e ∧ G*e^2 ≤ T ∧ G*(e/T) ≤ T ∧ min (1/√(T^3*G)) (1/G) = e/T^2 := by
  have hT0 : 0 < T := by linarith
  have hG0 : 0 < G := by linarith
  have h1 : 0 < √(T/G) := sqrt_pos.2 (by positivity)
  have he0 : 0 < e := he ▸ lt_min h1 (by positivity)
  refine ⟨he0, ?_, ?_, ?_⟩
  · have h2 : e^2 ≤ T/G := by
      have h3 : e ≤ √(T/G) := he ▸ min_le_left _ _
      calc e^2 ≤ (√(T/G))^2 := by gcongr
        _ = _ := sq_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_left h2 hG0.le
    refine this.trans_eq ?_
    field_simp
  · have h3 : e ≤ T^2/G := he ▸ min_le_right _ _
    calc G*(e/T) ≤ G*((T^2/G)/T) := by gcongr
      _ = T := by field_simp
  · have e1 : 1/√(T^3*G) = √(T/G)/T^2 := by
      have h4 : √(T^3*G)*√(T/G) = T^2 := by
        rw [← sqrt_mul (by positivity), show T^3*G*(T/G) = (T^2)^2 by field_simp,
          sqrt_sq (by positivity)]
      have h5 : 0 < √(T^3*G) := sqrt_pos.2 (by positivity)
      rw [div_eq_div_iff h5.ne' (by positivity)]
      linarith
    have e2 : 1/G = T^2/G/T^2 := by field_simp
    rw [e1, e2, he, min_div_div_right (by positivity)]

set_option maxHeartbeats 1600000 in
theorem dens_lower (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → ∀ M : Finset ℝ, M.card ≤ G →
      ∃ F : (Fin n → ℝ) → ℝ, Integrable F (iidLaw (densLaw f) n) ∧
        c*min (1/√(n*G)) (1/G) ≤ ∫ X, F X ∂iidLaw (densLaw f) n ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ K₀, (∀ Q, FreePartition Q → K₀ ≤ lossOf f X Q) →
          F X ≤ SharpRisk.knotLoss f X (M ∪ {0,1}) - K₀ := by
  have := hD.prob
  obtain ⟨a, lo, hi, w, R, H, K, ζ, μ, ε, η, κ, L, d, A, B, c₀, c₁, O, C, hA0, hB1, sp, hc, hc₀, hc₁,
    hins, hgood⟩ := many_good hD hne
  have ha := C.wide.slope
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hhi1 := C.wide.hi_one
  have hlohi : lo ≤ hi := (sp.lower A ⟨le_rfl, sp.lt.le⟩).trans (sp.upper A ⟨le_rfl, sp.lt.le⟩)
  have hμ := C.sizes.μ0
  have hH : 0 ≤ H := by have := C.H_eq; have := C.R2.2; linarith
  obtain ⟨Cn, T₀, hCn, hT₀, hnear⟩ := near_sample (ω := lo/(4*hi)) (B := slo a lo hi)
    (M := rise a lo H) (by positivity) (by unfold slo; positivity) (by unfold rise; positivity)
  obtain ⟨l, hl⟩ : ∃ l, l = tol a lo := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl, tol]; have : 0 ≤ |a|/lo^2 := by positivity
    linarith
  let k₀ := hi/μ+1
  have hk₀ : 1 ≤ k₀ := by have : 0 < hi/μ := by positivity
                          simp only [k₀]; linarith
  let K₃ := k₀+5
  let δ := min 1 (c₁/(16*K₃*Cn*l^2))
  have hK₃ : 0 < K₃ := by positivity
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let c₂ := a^2/hi^3/10^4
  have hc₂ : 0 < c₂ := by positivity
  let CD := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have hCD : 0 < CD := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold CD; positivity
  refine ⟨c₂*δ*c₁/4, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgood (1/4) (by norm_num), large_fine C sp, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop T₀, ht.eventually_ge_atTop (4*CD/c₀)] with n hE hlarge hT1 hTT hTC G hG M hM
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hG0 : (0:ℝ) < G := by linarith
  obtain ⟨E, hEm, hEp, hEX⟩ := hE
  let N := ⌈k₀*T⌉₊
  have hN1 : k₀*T ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) ≤ k₀*T+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hNT : T ≤ N := by nlinarith
  have hLg := hlarge M N (le_trans (by simp only [k₀]; nlinarith) hN1)
  let S := fine M N
  have hS : (S.card:ℝ) ≤ K₃*G := by
    have h1 : (S.card:ℝ) ≤ M.card + N + 3 := by exact_mod_cast fine_card M N
    have h2 : (M.card:ℝ) ≤ G := by exact_mod_cast hM
    have h3 : k₀*T ≤ k₀*G := by gcongr
    simp only [K₃]; nlinarith
  obtain ⟨D, hDm, hD0, hDi, hDe, hDc⟩ := GridH1.grid_cheap_all (n := n) (G := N) hD hT1 hn hNT
  let E' := E ∩ {X | D X < n*c₀}
  have hE'm : MeasurableSet E' := hEm.inter (measurableSet_lt hDm measurable_const)
  have hE'p : 1/2 ≤ (iidLaw (densLaw f) n).real E' := by
    have h1 : (iidLaw (densLaw f) n).real {X | n*c₀ ≤ D X} ≤ 1/4 := by
      have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (iidLaw (densLaw f) n) hD0) hDi (n*c₀)
      have h2 : CD*T ≤ (n*c₀)*(1/4) := by
        rw [div_le_iff₀ hc₀] at hTC
        rw [hn]
        have : T ≤ T^2 := by nlinarith
        calc CD*T ≤ (T*c₀/4)*T := by gcongr; linarith
          _ ≤ (T*c₀/4)*T^2 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left ((h1.trans hDe).trans h2) (by positivity)
    have h2 : E'ᶜ = Eᶜ ∪ {X | n*c₀ ≤ D X} := by
      ext X; simp only [E', mem_compl_iff, mem_inter_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt]
    have h3 := measureReal_union_le (μ := iidLaw (densLaw f) n) Eᶜ {X | n*c₀ ≤ D X}
    rw [← h2, probReal_compl_eq_one_sub hE'm] at h3
    linarith
  obtain ⟨e, he⟩ : ∃ e, e = min (√(T/G)) (T^2/G) := ⟨_, rfl⟩
  obtain ⟨he0, he1, he2, he3⟩ := scale_le hT1 hG he
  let h := δ*e
  have hh : 0 < h := by positivity
  let b := Cn*(l*h*(l*(h+1/T)+1/T))
  have hb : 0 ≤ b := by positivity
  have hch (y : ℝ) : ∃ F : Set (Fin n → ℝ), MeasurableSet F ∧ (iidLaw (densLaw f) n).real F ≤ b ∧
      (1 ≤ T*prim f y → T*prim f y ≤ T-1 → ∀ X, NearLow (batchZ n T (times f X)) (T*prim f y)
        (tol a lo*h) (tol a lo*(h+1/T)) (slo a lo hi) (lo/(4*hi)) (rise a lo H) → X ∈ F) := by
    by_cases hy : 1 ≤ T*prim f y ∧ T*prim f y ≤ T-1
    · have hω : lo/(4*hi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      obtain ⟨F, h1, h2, h3⟩ := hnear f g hD n T (T*prim f y) (l*h) (l*(h+1/T)) hTT hn
        (by linarith [hy.1]) (by linarith [hy.2]) (by positivity) (by positivity)
      exact ⟨F, h1, h2, fun _ _ => hl ▸ h3⟩
    · exact ⟨∅, MeasurableSet.empty, by simpa using hb, fun h1 h2 => (hy ⟨h1, h2⟩).elim⟩
  choose Ey hy1 hy2 hy3 using hch
  let u := c₂*h/n
  have hu : 0 < u := by positivity
  let F (X : Fin n → ℝ) : ℝ := u*(c₁*T*E'.indicator (fun _ => 1) X -
    ∑ y ∈ S, (Ey y).indicator (fun _ => 1) X)
  have i1 : Integrable (E'.indicator fun _ => (1:ℝ)) (iidLaw (densLaw f) n) :=
    (integrable_const 1).indicator hE'm
  have i2 (y : ℝ) : Integrable ((Ey y).indicator fun _ => (1:ℝ)) (iidLaw (densLaw f) n) :=
    (integrable_const 1).indicator (hy1 y)
  have i3 : Integrable (fun X => ∑ y ∈ S, (Ey y).indicator (fun _ => (1:ℝ)) X)
      (iidLaw (densLaw f) n) := integrable_finsetSum _ fun y _ => i2 y
  refine ⟨F, ((i1.const_mul (c₁*T)).sub i3).const_mul u, ?_, ?_⟩
  · have e1 : ∫ X, F X ∂iidLaw (densLaw f) n = u*(c₁*T*(iidLaw (densLaw f) n).real E' -
        ∑ y ∈ S, (iidLaw (densLaw f) n).real (Ey y)) := by
      simp only [F]
      rw [integral_const_mul, integral_sub (i1.const_mul _) i3, integral_const_mul,
        integral_finsetSum _ fun y _ => i2 y, integral_indicator_const _ hE'm, smul_eq_mul, mul_one]
      congr 2
      exact Finset.sum_congr rfl fun y _ => by
        rw [integral_indicator_const _ (hy1 y), smul_eq_mul, mul_one]
    have e2 : ∑ y ∈ S, (iidLaw (densLaw f) n).real (Ey y) ≤ c₁*T/4 := by
      have h1 := Finset.sum_le_sum fun y (_ : y ∈ S) => hy2 y
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      refine h1.trans ?_
      have hb2 : b ≤ 2*Cn*l^2*(h^2+h/T) := by
        have h3 : 0 ≤ 1/T := by positivity
        have h4 : l*(h+1/T)+1/T ≤ 2*l*(h+1/T) := by nlinarith
        calc b ≤ Cn*(l*h*(2*l*(h+1/T))) := by simp only [b]; gcongr
          _ = _ := by ring
      have h5 : G*(h^2+h/T) ≤ 2*δ*T := by
        have h6 : G*(h^2+h/T) = δ^2*(G*e^2) + δ*(G*(e/T)) := by simp only [h]; ring
        rw [h6]
        have h7 : δ^2 ≤ δ := by nlinarith [min_le_left 1 (c₁/(16*K₃*Cn*l^2))]
        have := mul_le_mul h7 he1 (by positivity) hδ.le
        have := mul_le_mul_of_nonneg_left he2 hδ.le
        linarith
      calc (S.card:ℝ)*b ≤ K₃*G*(2*Cn*l^2*(h^2+h/T)) := by gcongr
        _ = 2*K₃*Cn*l^2*(G*(h^2+h/T)) := by ring
        _ ≤ 2*K₃*Cn*l^2*(2*δ*T) := by gcongr
        _ = 4*K₃*Cn*l^2*T*δ := by ring
        _ ≤ 4*K₃*Cn*l^2*T*(c₁/(16*K₃*Cn*l^2)) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp; norm_num
    rw [e1, hn, he3]
    have h1 : c₁*T/4 ≤ c₁*T*(iidLaw (densLaw f) n).real E' -
        ∑ y ∈ S, (iidLaw (densLaw f) n).real (Ey y) := by
      have := mul_le_mul_of_nonneg_left hE'p (by positivity : 0 ≤ c₁*T)
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hu.le)
    simp only [u, h]; rw [hn]; field_simp
  · have hoff : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ y ∈ S, ∀ i, X i ≠ y :=
      (ae_ball_iff S.countable_toSet).2 fun y _ => ne_place hD n y
    filter_upwards [hoff] with X hX K₀ hK₀
    have hpart : PartitionOn (· ∈ (M ∪ {0,1} : Set ℝ)) {((0:ℝ),(1:ℝ))} := by
      have hs := Patch.singleton (allowed := (· ∈ (M ∪ {0,1} : Set ℝ))) zero_lt_one
        (by simp) (by simp)
      exact ⟨hs.proper, hs.knots, hs.sep, hs.covers⟩
    have : Nonempty {C : Bins // PartitionOn (· ∈ (M ∪ {0,1} : Set ℝ)) C} := ⟨⟨_, hpart⟩⟩
    have hsum : 0 ≤ ∑ y ∈ S, (Ey y).indicator (fun _ => (1:ℝ)) X :=
      Finset.sum_nonneg fun y _ => indicator_nonneg (fun _ _ => zero_le_one) X
    by_cases hXE : X ∈ E'
    · obtain ⟨hreg, Q, s, h1, h2, h3⟩ := hEX X hXE.1
      obtain ⟨C', hC', hl'⟩ := hDc X
      obtain ⟨P, hP⟩ := best_exists f X S (part_mono hC' fun x hx => fine_grid hx)
      have hloss : lossOf f X P < c₀ := by
        have h5 := mul_le_mul_of_nonneg_left (hP.bound C' (part_mono hC' fun x hx => fine_grid hx))
          hn0.le
        exact lt_of_mul_lt_mul_left ((h5.trans hl').trans_lt hXE.2) hn0.le
      have key := sample_excess (h := h) (U := nearPts S Ey X) C hD hreg hn sp hLg hc hP
        (hins n X P hP.valid.free hloss) (fun i hi => hX _ hi i rfl) hh h2 h3
        (fun y hy _ hy1' hy2' hlow => Finset.mem_filter.2 ⟨hy, hy3 y hy1' hy2' X hlow⟩) hK₀
      have hmin : lossOf f X P ≤ SharpRisk.knotLoss f X (M ∪ {0,1}) := by
        refine le_ciInf fun C => ?_
        rw [C.2.histLoss_cont X hD.cont]
        exact hP.bound _ (part_mono C.2 fun x hx => fine_sub M N hx)
      have hU : ∑ y ∈ S, (Ey y).indicator (fun _ => (1:ℝ)) X = (nearPts S Ey X).card := by
        rw [nearPts, Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun y _ => by simp [indicator_apply]
      simp only [F, hU, indicator_of_mem hXE, mul_one]
      have h6 : c₂*h*(c₁*T - (nearPts S Ey X).card) ≤ n*(lossOf f X P - K₀) := by
        refine le_trans ?_ key
        have e3 : a^2/hi^3*(h/10^4) = c₂*h := by simp only [c₂]; ring
        rw [e3]
        gcongr
      have h7 : u*(c₁*T - (nearPts S Ey X).card) = c₂*h*(c₁*T - (nearPts S Ey X).card)/n := by
        simp only [u]; ring
      rw [h7, div_le_iff₀ hn0]
      refine h6.trans ?_
      rw [mul_comm]
      gcongr
    · have h8 : K₀ ≤ SharpRisk.knotLoss f X (M ∪ {0,1}) := le_ciInf fun C => by
        rw [C.2.histLoss_cont X hD.cont]; exact hK₀ _ C.2.free
      have h9 : F X ≤ 0 := by
        simp only [F, indicator_of_notMem hXE, mul_zero, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)
      linarith

end OracleCount.MenuOrder
