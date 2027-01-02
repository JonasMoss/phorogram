module

public import GridH1.GoodSpot
public import GridH1.StripSample

/-! # Every minimizer is close to the empirical process often enough

For every density that is not constant there is an interval such that, with high probability, every
minimizer on every grid with D T ≤ G has at least c b T² observations with drift at most b in the
interval, for all b between D and T = n^{1/3}. The long bins around them have slope close to a ≠ 0.
The density may vanish outside the interval. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ}

/-- The least loss on the grid is small with high probability. -/
theorem cheap_event (hD : Dens f g) {c₀ : ℝ} (hc₀ : 0 < c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 2*(n:ℝ)^(1/3:ℝ) ≤ G → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, ∀ P, GridFit f X G P → lossOf f X P < c₀ := by
  have := hD.prob
  let C := 4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4
  have hC : 0 < C := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one' ℝ)
      fun x => sq_nonneg (g x)
    unfold C; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (C/(c₀*δ))] with n hT1 hT2 G hG
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨Y, hY, hY0, hYi, hYm, hYc⟩ := grid_cheap (n := n) (G := G) hD hT1 hn hG
  refine ⟨{X | Y X < n*c₀}, measurableSet_lt hY measurable_const, ?_, fun X hX P hP => ?_⟩
  · have e : {X | Y X < n*c₀}ᶜ = {X | n*c₀ ≤ Y X} := by ext X; simp
    rw [e]
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (iidLaw (densLaw f) n) hY0) hYi (n*c₀)
    have h2 : C*T ≤ (n*c₀)*δ := by
      rw [div_le_iff₀ (by positivity)] at hT2
      rw [hn]
      calc C*T ≤ (T*(c₀*δ))*T := by gcongr
        _ = T^2*(c₀*δ)*1 := by ring
        _ ≤ T^2*(c₀*δ)*T := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left ((h1.trans hYm).trans h2) (by positivity)
  · obtain ⟨C', hC', hl⟩ := hYc X
    have h1 := mul_le_mul_of_nonneg_left (gridFit_lossOf hD.cont hP hC') hn'.le
    exact lt_of_mul_lt_mul_left ((h1.trans hl).trans_lt hX) hn'.le

set_option maxHeartbeats 400000 in
theorem strip_spot_full (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a lo hi A B : ℝ) (O : Set ℝ) (c D β η₀ α : ℝ), 0 < β ∧ 0 < α ∧ Calm g a A B O ∧
      a ≠ 0 ∧ 0 < A ∧ B < 1 ∧ 1 ≤ hi ∧
      Spot f lo hi A B ∧ 0 < c ∧ 1 ≤ D ∧ ∀ δ' > 0, ∀ᶠ n : ℕ in atTop,
      ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∀ P, GridFit f X G P →
        (∀ l r e Q : ℕ, ((l:ℝ)/G, (r:ℝ)/G) ∈ P → SpotAt A B O G e → 2 ≤ Q → l+Q ≤ e → e+Q ≤ r →
          (A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B) ∧ NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G)) ∧
        ∀ b : ℝ, D ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) →
          RobustSupply f X P G A B lo η₀ β (α*((n:ℝ)^(1/3:ℝ))^2) O ∧
          c*b*((n:ℝ)^(1/3:ℝ))^2 ≤
          ((Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧
            |drift X P (X i)| ≤ b).card:ℝ) := by
  obtain ⟨a, lo, hi, ha, hlo, hhi1, hspot⟩ := inner_spot hD hne
  have hhi : 0 < hi := by linarith
  obtain ⟨A₀, η, β, δ₁, hA₀, hη, hβ, hδ₁, hblock⟩ := block_off
  obtain ⟨L₁, hw₁, hL₁⟩ := exists_wide (H := A₀+130+2) ha hhi1 (by linarith)
  have hL11 := hw₁.one
  let L := 2*L₁
  have hL : 0 < L := by unfold L; linarith
  let V := 2*(2*a^2*((8*L+2)/lo) + 2)
  have hV : 0 ≤ V := by positivity
  obtain ⟨d, ρ, γ, κ₀, hpar, hκ₀⟩ := exists_par (V := V) (H := A₀+130) (L := L)
    (wide_mono hw₁ (by linarith) (by linarith) (by unfold L; linarith)) hlo
    (by unfold L; linarith) (half_pos hη) hV
  have hd := hpar.hd
  have hγ := hpar.hγ
  have hρ := hpar.hρ
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock L d (γ/4) hL hd hpar.hd1 (by positivity)
  let q := min q₀ 1
  let δ := min δ₁ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by positivity
  obtain ⟨A, B, c₀, O, ⟨hA0, hB1⟩, sp, hO, hcalm, hc₀, hins, hdisc⟩ := hspot (hi/(δ*d)) (q/(128*W))
    (by positivity) (by positivity)
  let σ := prim f (B-(B-A)/4) - prim f (A+(B-A)/4)
  have hAB := sp.lt
  have hσ : 0 < σ := by
    have h1 := hD.prim_lt (show A+(B-A)/4 < B-(B-A)/4 by linarith)
      (.inl (sp.fpos ⟨by linarith, by linarith⟩))
    unfold σ; linarith
  have S : Blocks f g a lo hi A B A₀ L d ρ γ V κ₀ η δ c₀ O :=
    ⟨sp, hcalm, hpar, hκ₀.le, by unfold L; rwa [mul_div_cancel_left₀ _ two_ne_zero],
      by unfold L; linarith,
      rfl, hA₀, min_le_right _ _, hins⟩
  let κ := min (1/2) (η*√d/2)
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨C, hC, hfail⟩ := failure_transfer
  have hC0 : 0 < C := by linarith
  have := hD.prob
  let D := max 2 (max hi (max (4/ρ) (2/κ)))
  have hD2 : 2 ≤ D := le_max_left _ _
  have hDhi : hi ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDρ : 4/ρ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDκ : 2/κ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, lo, hi, A, B, O, q*σ/(128*W)*(κ/2)*β*√d, D, β, η/2, q*σ/(128*W)*β*√d,
    hβ, by have := sqrt_pos.mpr hd; positivity, hcalm, ha, hA0, hB1, hhi1, sp,
    by have := sqrt_pos.mpr hd; positivity, by linarith, fun δ' hδ' => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [pack_scale_sub hW hq hC0 (half_pos hδ') hσ, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop N₀, ht.eventually_ge_atTop (1/d), ht.eventually_ge_atTop (8/γ),
    cheap_event hD hc₀ (half_pos hδ'), eventually_gt_atTop 0]
    with n hs hT1 hTN hTd hTγ hch hn0 G hG
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := hs
  obtain ⟨-, hn, -⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hG' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have hG0 : 0 < G := by exact_mod_cast hG'
  obtain ⟨E₀, hE₀, hp₀, hE₀'⟩ := hch G ((mul_le_mul_of_nonneg_right hD2 hT.le).trans hG)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let R := W*(m:ℝ)^3/4
  have hR : 0 < R := by positivity
  let u := T*prim f (A+(B-A)/4)
  have hu0 : 0 ≤ u := mul_nonneg hT.le (by
    have := hD.mono (show 0 ≤ A+(B-A)/4 by linarith [sp.left]); rwa [prim_zero] at this)
  have huS : u + σ*T = T*prim f (B-(B-A)/4) := by unfold u σ; ring
  have huT : u + σ*T ≤ T := by
    rw [huS]
    have := hD.mono (show B-(B-A)/4 ≤ 1 by linarith [sp.right])
    rw [hD.prim_one] at this
    nlinarith
  have hAu := mul_le_mul_of_nonneg_left (hD.mono (show A ≤ A+(B-A)/4 by linarith)) hT.le
  have hBu := mul_le_mul_of_nonneg_left (hD.mono (show B-(B-A)/4 ≤ B by linarith)) hT.le
  obtain ⟨E₁, hE₁, hp₁, hE₁'⟩ := pack_in (n := n) (u := u) (S := σ*T) (T := T)
    (K := Keep f g a A B hi O T L d δ)
    (P := fun p w => LocalBlock n T A₀ L d (γ/4) η β R p w ∧
      CoreOff n T p d η β (badTimes f T A B O p d (T*lo/(d*G))) w)
    hL hd rfl hm h1 hT hq (min_le_right _ _)
    (fun p hp hp' hk => by
      rw [huS] at hp'
      have hsm := badTimes_small (h := T*lo/(d*G)) hD sp hT hd hL hO hk (by positivity)
        (by change u ≤ p-4*L-R at hp; change T*prim f (A+(B-A)/4) ≤ _ at hp; linarith)
        (by change p+2*d+4*L+R ≤ _ at hp'; linarith)
      rw [← huS] at hp'
      obtain ⟨E, e1, e2, e3⟩ := hlaw n T R p hT1 hTN hn hR (hu0.trans hp) (hp'.trans huT) _
        ⟨hsm.meas, hsm.weight, hsm.small.trans (min_le_left _ _)⟩
      exact ⟨E, e1, (min_le_left _ _).trans e2, e3⟩)
    (fun I hI hdis => by
      refine (few_discarded (a := a) hD hAB.le hT hhi hd hδ hO I
        (fun p hp => (hI p hp).2.2) hdis).trans ?_
      refine (mul_le_mul_of_nonneg_left hdisc hT.le).trans ?_
      have : T*(q/(128*W)*σ) = q/(128*W)*(σ*T) := by ring
      change T*(q/(128*W)*σ) ≤ _
      rw [this]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp; norm_num)
  obtain ⟨E₂, hE₂, hp₂, hE₂'⟩ := zone_max hT hn le_rfl hT le_rfl (by positivity : (0:ℝ) < m)
  have hE₂m : MeasurableSet E₂ := region_le measurableSet_Ioc _ hE₂
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hD.reg n))
  refine ⟨times f ⁻¹' (E₂ ∩ E₁) ∩ Zᶜ ∩ E₀,
    ((hD.measurable_times n (hE₂m.inter hE₁)).inter hZm.compl).inter hE₀, ?_, ?_⟩
  · rw [compl_inter, compl_inter, compl_compl, ← preimage_compl]
    refine (measureReal_union_le _ _).trans ?_
    have hz : (iidLaw (densLaw f) n).real Z = 0 := by rw [measureReal_def, hZ0]; rfl
    have h5 := measureReal_union_le (μ := iidLaw (densLaw f) n) (times f ⁻¹' (E₂ ∩ E₁)ᶜ) Z
    have h6 : (iidLaw (densLaw f) n).real (times f ⁻¹' (E₂ ∩ E₁)ᶜ) ≤ δ'/2 := by
      refine (hfail hD n hn0 _ (hE₂m.inter hE₁).compl).trans (le_trans ?_ h4)
      rw [compl_inter]
      exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans (add_le_add hp₂ hp₁))
        (by positivity)
    linarith
  rintro X ⟨⟨⟨hX₂, hX₁⟩, hXZ⟩, hX₀⟩ P hP
  have hX : Reg f X := by
    by_contra hno; exact hXZ (hZ hno)
  have hloss := hE₀' X hX₀ P hP
  refine ⟨fun l r e Q he hp hQ hl hr =>
    ⟨hp.inside hG0 (hins n X P hP.1.free hloss) he hQ hl hr,
      hp.near hD hcalm hG0 (hins n X P hP.1.free hloss) he hQ hl hr⟩, fun b hb hbT => ?_⟩
  have hosc := hE₂' _ hX₂
  rw [sub_zero] at hosc
  have hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      |batchZ n T (times f X) s - batchZ n T (times f X) t| ≤ R := by
    intro s hs t ht'
    refine (abs_sub_le _ (batchZ n T (times f X) 0) _).trans ?_
    rw [abs_sub_comm (batchZ n T (times f X) 0)]
    exact (add_le_add (hosc s hs) (hosc t ht')).trans (by rw [← two_mul]; exact h3)
  obtain ⟨s, hcard, hsP, hdis⟩ := hE₁' _ hX₁
  have hTG {x : ℝ} (hx : x ≤ D) : x*T ≤ G := (mul_le_mul_of_nonneg_right hx hT.le).trans hG
  have hcount := strip_sample S hD hT hn hX hG0 hβ (by
      have h5 : 1 ≤ T*d := (div_le_iff₀ hd).mp hTd
      nlinarith) (by
      rw [div_le_iff₀ hγ] at hTγ; rw [div_le_iff₀ hT]; linarith) (by
      rw [mul_div_assoc', div_le_one hG']; exact hTG hDhi) (by
      rw [div_le_iff₀ hG']
      have := mul_le_mul_of_nonneg_left (hTG hDρ) hρ.le
      have e : ρ*(4/ρ*T) = 4*T := by field_simp
      linarith) hg s
      (fun p hp => by
        obtain ⟨g1, g2, g3, g4, g5⟩ := hsP p hp
        rw [huS] at g2
        exact ⟨g1, g2, g3, g4, g5⟩) hdis hP hloss hκ (min_le_left _ _) (min_le_right _ _)
      (by rw [div_le_iff₀ hκ] at hDκ; nlinarith) hbT
  have h5 : q*σ/(128*W)*T ≤ (s.card:ℝ) := by
    refine le_trans ?_ hcard
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q/(128*W))
    refine (le_of_eq_of_le (by ring) this).trans_eq ?_
    field_simp; norm_num
  constructor
  · obtain ⟨U,hU,hu⟩ := hcount.1
    refine ⟨U,le_trans ?_ hU,hu⟩
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h5
      (by positivity : 0 ≤ β*T*√d))
  refine le_trans ?_ hcount.2
  have hb0 : 0 < b := by linarith
  have h6 : 0 ≤ (κ*b/2)*(β*T*√d) := by positivity
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h5 h6)

theorem strip_spot (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a lo hi A B : ℝ) (O : Set ℝ) (c D : ℝ), a ≠ 0 ∧ 0 < A ∧ B < 1 ∧ 1 ≤ hi ∧
      Spot f lo hi A B ∧ 0 < c ∧ 1 ≤ D ∧ ∀ δ' > 0, ∀ᶠ n : ℕ in atTop,
      ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∀ P, GridFit f X G P →
        (∀ l r e Q : ℕ, ((l:ℝ)/G, (r:ℝ)/G) ∈ P → SpotAt A B O G e → 2 ≤ Q → l+Q ≤ e → e+Q ≤ r →
          (A ≤ (l:ℝ)/G ∧ (r:ℝ)/G ≤ B) ∧ NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G)) ∧
        ∀ b : ℝ, D ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) → c*b*((n:ℝ)^(1/3:ℝ))^2 ≤
          ((Finset.univ.filter fun i : Fin n => SpotAt A B O G ⌊X i*G⌋₊ ∧
            |drift X P (X i)| ≤ b).card:ℝ) := by
  obtain ⟨a,lo,hi,A,B,O,c,D,_,_,_,_,_,_,ha,hA,hB,hhi,sp,hc,hD1,h⟩ :=
    strip_spot_full hD hne
  refine ⟨a,lo,hi,A,B,O,c,D,ha,hA,hB,hhi,sp,hc,hD1,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  intro G hG
  obtain ⟨E,hm,hp,hX⟩ := hn G hG
  exact ⟨E,hm,hp,fun X hx P hP =>
    ⟨(hX X hx P hP).1,fun b hb ht => ((hX X hx P hP).2 b hb ht).2⟩⟩


theorem strip_event (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (a : ℝ) (p : ℕ → ℕ → Prop) (c D : ℝ), a ≠ 0 ∧ 0 < c ∧ 1 ≤ D ∧ ∀ δ' > 0, ∀ᶠ n : ℕ in atTop,
      ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∀ P, GridFit f X G P →
        (∀ l r e Q : ℕ, ((l:ℝ)/G, (r:ℝ)/G) ∈ P → p G e → 2 ≤ Q → l+Q ≤ e → e+Q ≤ r →
          NearSlope g a ((l:ℝ)/G) ((r:ℝ)/G)) ∧
        ∀ b : ℝ, D ≤ b → b ≤ (n:ℝ)^(1/3:ℝ) → c*b*((n:ℝ)^(1/3:ℝ))^2 ≤
          ((Finset.univ.filter fun i : Fin n => p G ⌊X i*G⌋₊ ∧ |drift X P (X i)| ≤ b).card:ℝ) := by
  obtain ⟨a, _, _, A, B, O, c, D, ha, _, _, _, _, hc, hD1, h⟩ := strip_spot hD hne
  refine ⟨a, SpotAt A B O, c, D, ha, hc, hD1, fun δ' hδ' => ?_⟩
  filter_upwards [h δ' hδ'] with n hn G hG
  obtain ⟨E, h1, h2, h3⟩ := hn G hG
  exact ⟨E, h1, h2, fun X hX P hP => ⟨fun l r e Q he hp hQ hl hr =>
    ((h3 X hX P hP).1 l r e Q he hp hQ hl hr).2, (h3 X hX P hP).2⟩⟩

end OracleCount.GridH1
