module

public import GridH1.Energy
public import GridH1.StopCell
public import Count.UpperScale

/-! # Visited cells when f' is bounded

For bounded f' all stopped cells have length at least a constant times w, so the bound for visited
cells of equal length gives `VisitBound`. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam A : ℝ} {n G N M : ℕ} {T : ℝ}

theorem posKnots_mem {B : Bins} {allowed : ℝ → Prop} (h : PartitionOn allowed B) {x : ℝ}
    (hx : x ∈ posKnots B) : 0 < x ∧ x ≤ 1 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨he, h0⟩ := Finset.mem_filter.mp he
  obtain ⟨-, h1, h2⟩ := h.proper e he
  exact ⟨h0, h1.le.trans h2⟩

/-- There are 2^N cells of depth N. -/
theorem uniform_trivial {P : Finset ℝ} (hP : ∀ x ∈ P, 0 < x ∧ x ≤ 1) (N : ℕ) :
    ((P.image (cellOf N)).card:ℝ) ≤ 1/width N := by
  have h : P.image (cellOf N) ⊆ Finset.range (2^N) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (cellOf_lt (hP x hx).1 (hP x hx).2)
  have h1 := (Finset.card_le_card h).trans (Finset.card_range _).le
  rw [← eq_div_of_mul_eq (width_pos N).ne' (width_mul N)]
  exact_mod_cast h1

/-- Cells of depth N in space against cells of depth M in probability time. -/
theorem uniform_cells (hf : PosDens f g lam) {P : Finset ℝ} (hP : ∀ x ∈ P, 0 < x ∧ x ≤ 1)
    (hw : width M ≤ lam*width N) :
    (P.image (cellOf N)).card ≤ 2*((P.image (prim f)).image (cellOf M)).card := by
  have hlam := hf.pos
  have hpos {x} (hx : x ∈ P) : 0 < prim f x := by
    have := hf.strict (hP x hx).1; rwa [prim_zero] at this
  let τ (x : ℝ) : ℕ := cellOf M (prim f x)
  have hsub : P.image (cellOf N) ⊆ ((P.image (prim f)).image (cellOf M)).biUnion fun h =>
      (P.filter fun x => τ x = h).image (cellOf N) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_biUnion.mpr ⟨τ x, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  have hclose {x y} (hx : x ∈ P) (hy : y ∈ P) (he : τ x = τ y) : y - x < width N := by
    by_contra! hlt
    have h1 := cellOf_mem (N := M) (hpos hx)
    have h2 := cellOf_mem (N := M) (hpos hy)
    change cellOf M (prim f x) = cellOf M (prim f y) at he
    rw [he] at h1
    have h3 := right_sub_left M (cellOf M (prim f y))
    have h4 := hf.mass_ge (show x ≤ y by linarith [width_pos N])
    have h5 := mul_le_mul_of_nonneg_left hlt hlam.le
    linarith [h1.1, h2.2]
  have htwo (h : ℕ) : ((P.filter fun x => τ x = h).image (cellOf N)).card ≤ 2 := by
    by_cases hF : ((P.filter fun x => τ x = h).image (cellOf N)).Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ id hF
      have hs : (P.filter fun x => τ x = h).image (cellOf N) ⊆ {a, a+1} := by
        intro b hb
        have h1 : a ≤ b := hmin b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        have h2 := hclose hx1 hy1 (hx2.trans hy2.symm)
        have h3 := (cellOf_spec (N := N) (hP x hx1).1).2
        have h4 := (cellOf_spec (N := N) (hP y hy1).1).1
        have h5 : (y-x)*2^N < 1 := by
          have h6 := mul_lt_mul_of_pos_right h2 (show (0:ℝ) < 2^N by positivity)
          have h7 := width_mul N
          push_cast at h7
          linarith
        have h8 : (cellOf N y:ℝ) < cellOf N x+2 := by linarith
        have h9 : cellOf N y < cellOf N x+2 := by exact_mod_cast h8
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul _ _ 2 fun h _ => htwo h).trans (by rw [smul_eq_mul, mul_comm])))

/-- Visited cells of equal length. -/
theorem visited_uniform (hf : PosDens f g lam) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ G : ℕ, 2*T ≤ (G:ℝ) → ∀ N : ℕ, 2 ≤ n*(lam*width N) →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√(T/width N) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B →
        (((posKnots B).image (cellOf N)).card:ℝ) ≤ V X := by
  have := hf.prob
  have hlam := hf.pos
  have hlam1 := hf.lam_le_one
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨A, hA, hvis⟩ := curve_cells ((4*Γ+4)/lam) (by positivity)
  let L := √(1/lam)
  have hL : 1 ≤ L := one_le_sqrt.mpr (by rw [le_div_iff₀ hlam]; linarith)
  refine ⟨(4*A+2)*L, by positivity, ?_⟩
  intro n T hT hn G hG N hN
  have hT' : 0 < T := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hu := width_pos N
  set u := width N
  obtain ⟨d, J, hd, hJ, hj⟩ := upper_scales hT hn
  have hs : Scales n T d J := ⟨hn, hd, fun j h => (hj j h).1, fun j h => (hj j h).2.1⟩
  have hwd := width_pos d
  have hd1 : width d ≤ 1/T := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero, pow_zero, sqrt_one, div_one, sqrt_le_left hT'.le, hn] at h
    rw [le_div_iff₀ hT']
    have : T^2*(width d*T) ≤ T^2*1 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hd2 : 1/(2*T) ≤ width d := by
    have h := width_mul d
    push_cast at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hLs (y : ℝ) : √(y/lam) = L*√y := by
    rw [← sqrt_mul (by positivity)]; congr 1; ring
  by_cases hcase : width d ≤ lam*u
  · refine ⟨fun _ => 2*(L*√(T/u)), integrable_const _, fun _ => by positivity, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have : 0 ≤ 4*A*L*√(T/u) := by positivity
      linarith
    · refine ae_of_all _ fun X B hB =>
        (uniform_trivial (fun x hx => posKnots_mem hB.1 hx) N).trans ?_
      have h1 : 1/u ≤ 2*T/lam := by
        have h2 := hd2.trans hcase
        rw [div_le_iff₀ (by positivity)] at h2
        rw [div_le_div_iff₀ hu hlam]
        nlinarith [mul_pos hT' hu]
      rw [← hLs]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (by positivity)]
      calc (1/u)^2 = 1/u*(1/u) := sq _
        _ ≤ 2*T/lam*(1/u) := by gcongr
        _ ≤ 2*(2*T/lam*(1/u)) := by linarith [show 0 ≤ 2*T/lam*(1/u) by positivity]
        _ = _ := by ring
  · push Not at hcase
    obtain ⟨Δ, hΔ, hΔ0, hΔi, hΔm, hΔa⟩ := grid_cheap hf.toDens (by linarith) hn hG
    have hJ' : width (d+J) ≤ lam*u := by
      refine le_of_mul_le_mul_left (hJ.trans hN) hn0
    have hex : ∃ μ, width (d+μ) ≤ lam*u := ⟨J, hJ'⟩
    let μ := Nat.find hex
    have hμ : width (d+μ) ≤ lam*u := Nat.find_spec hex
    have hμJ : μ ≤ J := Nat.find_min' hex hJ'
    have hμ0 : μ ≠ 0 := fun h0 => by
      rw [h0, Nat.add_zero] at hμ
      linarith
    have hμ1 : lam*u < width (d+(μ-1)) := not_le.mp (Nat.find_min hex (by omega : μ-1 < μ))
    obtain ⟨V, hV, hV0, hVm, hVa⟩ := hvis n T d J (by linarith) hs hf (fun X => Δ X/lam)
      (hΔ.div_const _) (fun X => div_nonneg (hΔ0 X) hlam.le) (hΔi.div_const _)
      (by rw [integral_div, div_mul_eq_mul_div]; gcongr) μ hμJ
    have hbound : T*√((2:ℝ)^μ) ≤ 2*(L*√(T/u)) := by
      have e : (2:ℝ)^μ*width (d+(μ-1)) = 2*width d := by
        unfold width
        rw [pow_add, show μ = (μ-1)+1 by omega, pow_succ (2:ℝ), Nat.add_sub_cancel]
        calc _ = 2*(1/2:ℝ)^d*((2:ℝ)^(μ-1)*(1/2:ℝ)^(μ-1)) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      have h2 : (2:ℝ)^μ*(lam*u) ≤ 2*(1/T) := by
        have hp : (0:ℝ) < 2^μ := by positivity
        nlinarith
      rw [← hLs]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      have h3 : (2:ℝ)^μ ≤ 2*(1/T)/(lam*u) := (le_div_iff₀ (by positivity)).mpr h2
      calc T^2*2^μ ≤ T^2*(2*(1/T)/(lam*u)) := by gcongr
        _ = 2*(T/u/lam) := by field_simp
        _ ≤ _ := by linarith [show 0 ≤ T/u/lam by positivity]
    refine ⟨fun X => 2*V X, hV.const_mul 2, fun X => by have := hV0 X; positivity, ?_, ?_⟩
    · rw [integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hbound hA
      have h3 : 0 ≤ L*√(T/u) := by positivity
      linarith
    · filter_upwards [hVa, hf.reg n] with X hX hR B hB
      obtain ⟨C, hC, hCL⟩ := hΔa X
      have hL' : (n:ℝ)*lossOf f X B ≤ Δ X :=
        (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont hB hC) hn0.le).trans hCL
      obtain ⟨v, hv, hk⟩ := fit_curve hf hR.mem hT' hn hB.1
      have hv' : HasEnergyOn v 0 1 (2*(Δ X/lam)) := hv.mono le_rfl le_rfl (by
        have h1 := div_le_div_of_nonneg_right hL' hlam.le
        have h2 := div_nonneg (hΔ0 X) hlam.le
        linarith)
      have h1 := hX v hv' ((posKnots B).image (prim f)) fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨h0, h2⟩ := posKnots_mem hB.1 hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have h3 := hf.strict h0
        have h4 := hf.mono h2
        rw [prim_zero] at h3
        rw [hf.prim_one] at h4
        exact ⟨⟨h3, h4⟩, hk e (Finset.mem_filter.mp he).1⟩
      have h2 : (((posKnots B).image (cellOf N)).card:ℝ) ≤
          2*((((posKnots B).image (prim f)).image (cellOf (d+μ))).card:ℝ) := by
        exact_mod_cast uniform_cells hf (fun x hx => posKnots_mem hB.1 hx) hμ
      linarith

/-- **`VisitBound` for bounded f'.** -/
theorem visitBound_of_bounded (hf : PosDens f g lam) (hg : ∀ x, |g x| ≤ A) : VisitBound f g := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨A₁, hA₁, h⟩ := visited_uniform hf
  let c : ℝ := 1/(A^2+1)
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg A])
  have hcA : c*A^2 ≤ 1 := by
    unfold c; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  refine ⟨(A₁+4/c)*√(2/c), by positivity, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, max 2 (4/(lam*c)) ≤ (n:ℝ)^(1/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 8] with n hn4 hn8 G hG hGn w hwG hw1
  obtain ⟨hT0, hn, _⟩ := cube_scale n
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn8
  have hT2 : 2 ≤ (n:ℝ)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hT0 ?_
    rw [← hn]; linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hwG
  have hex : ∃ N, width N ≤ c*w := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < c*w by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨N, hN.le⟩
  let N := Nat.find hex
  have hN : width N ≤ c*w := Nat.find_spec hex
  have hu := width_pos N
  have hN2 : c*w/2 ≤ width N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; unfold width; rw [pow_zero]; nlinarith
    · have h1 := not_le.mp (Nat.find_min hex (show N-1 < N by omega))
      have h2 := width_succ (N-1)
      rw [Nat.sub_add_cancel h0] at h2
      linarith
  have hfine (j : ℕ) : Fine g w N j := by
    have hcw : c*w ≤ w := by nlinarith
    refine ⟨hN.trans hcw, ?_⟩
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (left_lt_right N j).le (hf.sq _ _)
      (intervalIntegrable_const (c := A^2)) fun x _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, right_sub_left] at h1
    calc _ ≤ width N^4*(width N*A^2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = width N^5*A^2 := by ring
      _ ≤ (c*w)^5*A^2 := by gcongr
      _ = c^4*(c*A^2)*w^5 := by ring
      _ ≤ 1*1*w^5 := by
        gcongr; exact pow_le_one₀ hc.le hc1
      _ = _ := by ring
  have hcard (B : Bins) {al : ℝ → Prop} (hB : PartitionOn al B) :
      ((posKnots B).image (stopCell g w)).card ≤ ((posKnots B).image (cellOf N)).card := by
    let P := posKnots B
    have h1 : ∀ x ∈ P, ∀ y ∈ P, cellOf N x = cellOf N y → stopCell g w x = stopCell g w y :=
      fun x hx y hy he => stop_congr (posKnots_mem hB hx).1 (posKnots_mem hB hy).1 (hfine _) he
    let ψ (k : ℕ) : ℕ × ℕ := if hk : ∃ x ∈ P, cellOf N x = k then stopCell g w hk.choose else (0,0)
    have h2 : P.image (stopCell g w) ⊆ (P.image (cellOf N)).image ψ := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
      have hk : ∃ y ∈ P, cellOf N y = cellOf N x := ⟨x, hx, rfl⟩
      simp only [ψ, dite_eq_left hk]
      exact h1 _ hk.choose_spec.1 _ hx hk.choose_spec.2
    exact (Finset.card_le_card h2).trans Finset.card_image_le
  have hroot : √(T/width N) ≤ √(2/c)*√(T/w) := by
    rw [← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    calc T/width N ≤ T/(c*w/2) := by gcongr
      _ = _ := by field_simp
  have hA0 : 0 ≤ 4/c*√(2/c)*√(T/w) := by positivity
  have hA0' : 0 ≤ A₁*√(2/c)*√(T/w) := by positivity
  rcases le_or_gt (2*T) G with hG2 | hG2
  · have hcond : 2 ≤ n*(lam*width N) := by
      have h1 : 1/(G:ℝ)*(c/2) ≤ width N := by
        refine le_trans ?_ hN2
        calc _ ≤ w*(c/2) := by gcongr
          _ = _ := by ring
      have h2 : 4/(lam*c) ≤ (n:ℝ)^(1/4:ℝ) := (le_max_right _ _).trans hn4
      have h3 : (n:ℝ) = (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) := by
        rw [← rpow_add (by linarith)]; norm_num
      have h4 : 4/(lam*c)*G ≤ n := by
        rw [h3, mul_comm]; gcongr
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
      calc (2:ℝ) = (4*G)*(1/G/2) := by field_simp; norm_num
        _ ≤ (n*(lam*c))*(1/G/2) := by gcongr
        _ = n*(lam*(1/G*(c/2))) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨V, h1, h2, h3, h4⟩ := h n T hT2 hn G hG2 N hcond
    refine ⟨V, h1, h2, h3.trans ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hroot hA₁
      linarith
    · filter_upwards [h4] with X hX B hB
      exact (Nat.cast_le.mpr (hcard B hB.1)).trans (hX B hB)
  · refine ⟨fun _ => 4/c*√(2/c)*√(T/w), integrable_const _, fun _ => hA0, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]; linarith
    · refine ae_of_all _ fun X B hB => (Nat.cast_le.mpr (hcard B hB.1)).trans
        ((uniform_trivial (fun x hx => posKnots_mem hB.1 hx) N).trans ?_)
      have h1 : 1/width N ≤ 4/c*T := by
        have h2 : c/(4*T) ≤ width N := by
          refine le_trans ?_ hN2
          have h3 : 1/(2*T) ≤ w := (one_div_le_one_div_of_le hG' hG2.le).trans hwG
          calc c/(4*T) = c*(1/(2*T))/2 := by field_simp; norm_num
            _ ≤ _ := by gcongr
        calc 1/width N ≤ 1/(c/(4*T)) := one_div_le_one_div_of_le (by positivity) h2
          _ = _ := by field_simp
      have h4 : 1 ≤ 4/c := by rw [le_div_iff₀ hc]; linarith
      have h5 : 1/width N ≤ 4/c*√(T/width N) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, sq_sqrt (by positivity)]
        calc (1/width N)^2 = 1/width N*(1/width N) := sq _
          _ ≤ 4/c*T*(1/width N) := by gcongr
          _ = 1*(4/c)*(T/width N) := by ring
          _ ≤ 4/c*(4/c)*(T/width N) := by gcongr
          _ = _ := by ring
      refine h5.trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hroot (by positivity)

end OracleCount.GridH1
