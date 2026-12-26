module

public import GridH1.SiteSupply

/-! A small occupied count forces a large aggregate excess in bins of
controlled slope. All constants are chosen before the failure probability. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {A B a c D K L : ℝ} {t : ℕ → ℕ}

/-- Count only the sites beyond the allowance Kq in each occupied bin. -/
def slopeExcess (X : Fin n → ℝ) (P : Bins) (g : ℝ → ℝ) (A B a : ℝ)
    (G m : ℕ) (t : ℕ → ℕ) (Q : ℕ) (r K : ℝ) : ℝ :=
  ∑ i ∈ fullIndices X G m t, max 0
    (((slopeSites X P g A B a G (t i) (t (i+1)) Q r).card:ℝ) - K*criticalSize n G)

theorem count_le_excess (s : GridSeq P G m t) (hn : 0 < n) (hG : 0 < G)
    (hk : 0 ≤ K) (Q : ℕ) (r : ℝ) :
    slopeCount X P g A B a G m t Q r ≤
      K*criticalSize n G*occupied X P + slopeExcess X P g A B a G m t Q r K := by
  have hq := criticalSize_pos hn hG
  let J := fullIndices X G m t
  have h : (∑ _i ∈ J, K*criticalSize n G) ≤ K*criticalSize n G*occupied X P := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fullIndices_le s hG)) (by positivity)
  refine le_trans ?_ (add_le_add h le_rfl)
  unfold slopeExcess slopeCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (sub_le_iff_le_add'.mp (le_max_right _ _))

/-- Each bin contributing positive excess satisfies the split exclusion
used by the H¹ walk, for any compatible choice of walk parameters. -/
theorem excess_safe {d : Walker} {X : Fin d.n → ℝ} {l u : ℕ} {r : ℝ}
    (hf : Dens f g) (hp : GridFit f X d.G P) (hn : 0 < d.n) (hq : 0 < d.Q)
    (ha : a ≠ 0) (hs : d.σ = if 0 < a then 1 else -1)
    (hh : d.h ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2))
    (he : ((l:ℝ)/d.G,(u:ℝ)/d.G) ∈ P) (hk : 0 ≤ K)
    (hex : K*criticalSize d.n d.G < (slopeSites X P g A B a d.G l u d.Q r).card) :
    A ≤ (l:ℝ)/d.G ∧ (u:ℝ)/d.G ≤ B ∧ SafeBin d X l u := by
  have hG := gridFit_pos hp
  have h0 := lt_of_le_of_lt (mul_nonneg hk (criticalSize_pos hn hG).le) hex
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h0)
  obtain ⟨_,_,h1,h2,h3⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨h1,h2,safe_of_slope hf hp hn hG hq ha hs hh he h3⟩

theorem SlopeSupply.excess (h : SlopeSupply X f g G A B a c D)
    (hd : 1 ≤ D) (hn : 0 < n) (large : D^4 ≤ (n:ℝ)^(1/3:ℝ))
    (lo : n^3 ≤ G^4) (up : G ≤ n^2) (hp : GridFit f X G P) (s : GridSeq P G m t)
    (hk : 0 ≤ K) (Q : ℕ) (hq : (Q:ℝ) ≤ L*criticalSize n G) :
    let q := criticalSize n G
    let H := √((n:ℝ)/G*q)
    c*D*q*gridOrder n G ≤ (16*D+2*L+K)*q*occupied X P +
      slopeExcess X P g A B a G m t Q (4*(D*H)) K := by
  intro q H
  have h1 := h.critical hd hn large lo up P hp s Q
  have h2 := count_le_excess (X := X) (g := g) (A := A) (B := B) (a := a)
    s hn (gridFit_pos hp) hk Q (4*(D*H))
  refine h1.trans ((add_le_add le_rfl h2).trans ?_)
  rw [← add_assoc,← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by unfold q; linarith)
    (Nat.cast_nonneg _)) le_rfl

/-- Every least-count fit with too few bins must carry this much excess,
even after removing Q cells at each end of each bin. -/
def ExcessAlternative (X : Fin n → ℝ) (f : ℝ → ℝ) (G : ℕ) (A B a D η : ℝ) : Prop :=
  let q := criticalSize n G
  let H := √((n:ℝ)/G*q)
  ∀ K L : ℝ, 0 ≤ K → 0 ≤ L → ∀ Q : ℕ, (Q:ℝ) ≤ L*q →
    η/(16*D+2*L+K)*gridOrder n G ≤ gridMinOf f G X ∨
      ∀ P, GridFit f X G P → gridMinOf f G X = (occupied X P:ℝ) →
        ∀ m t, GridSeq P G m t →
        η*q*gridOrder n G ≤ slopeExcess X P ((Ioc (0:ℝ) 1).indicator (deriv f))
          A B a G m t Q (4*(D*H)) K

theorem grid_min_or_excess (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ A B a D η : ℝ, a ≠ 0 ∧ 0 < A ∧ A < B ∧ B < 1 ∧ (∀ x ∈ Icc A B, 0 < f x) ∧
      1 ≤ D ∧ 0 < η ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
        (iidLaw (densLaw f) n).real {X | ¬ExcessAlternative X f G A B a D η} ≤ δ := by
  have := hf.prob
  obtain ⟨A,B,a,c,D,ha,hA,hab,hB,hpos,hc,hd,h⟩ := grid_slope_supply hf hne
  have hd0 : 0 < D := by linarith
  refine ⟨A,B,a,D,c*D/2,ha,hA,hab,hB,hpos,hd,by positivity,?_⟩
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h δ hδ,ht.eventually_ge_atTop (D^4),eventually_ge_atTop 1] with n hs large hn G lo up
  let T := (n:ℝ)^(1/3:ℝ)
  have ht1 : 1 ≤ T := (one_le_pow₀ hd).trans large
  have hg : D*T ≤ G := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.cast_nonneg _)
    have h3 : (n:ℝ) = T^3 := (cube_scale n).2.1
    rw [mul_pow]
    calc D^4*T^4 ≤ T*T^4 := mul_le_mul_of_nonneg_right large (by positivity)
      _ = T^5 := by ring
      _ ≤ T^9 := pow_le_pow_right₀ ht1 (by decide)
      _ = (n:ℝ)^3 := by rw [h3]; ring
      _ ≤ (G:ℝ)^4 := by exact_mod_cast lo
  refine le_trans ?_ (hs G hg)
  refine measureReal_mono ?_
  intro X hbad good
  apply hbad
  intro K L hk hl Q hQ
  refine or_iff_not_imp_left.mpr ?_
  intro small P hp he m t s
  have ht' : 0 < 16*D+2*L+K := by positivity
  have hs' := good.excess hd hn large lo up hp s hk Q hQ
  have hq := criticalSize_pos hn (gridFit_pos hp)
  rw [he,div_mul_eq_mul_div] at small
  have hm := mul_lt_mul_of_pos_right ((lt_div_iff₀ ht').mp (lt_of_not_ge small)) hq
  dsimp only at hs' ⊢
  linarith

end OracleCount.GridH1
