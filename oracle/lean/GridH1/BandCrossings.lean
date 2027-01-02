module

public import GridH1.EdgeLower
public import GridH1.BandCover

/-! A deficit at the critical scale forces many robust crossings in the
intermediate bins of one strict least-count fit. Rational bands are charged
simultaneously, with no restriction on how they were selected. -/
open Set MeasureTheory Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {α β L K : ℝ}

private theorem critical_width (hn : 0 < n) (hg : 0 < G) (up : G ≤ n^2) :
    1 ≤ (n:ℝ)*(criticalSize n G/G) ∧
    gridOrder n G * √((n:ℝ)*(criticalSize n G/G)) = (n:ℝ)^(2/3:ℝ) := by
  have hq := criticalSize_pos hn hg
  have hn' : (0:ℝ) < n := by positivity
  have hg' : (0:ℝ) < G := by positivity
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨_,hc,he⟩ := cube_scale n
  constructor
  · apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [one_pow,mul_pow,div_pow,criticalSize_pow]
    have h : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast up
    calc
      _ ≤ ((n:ℝ)^2/G)^2 := one_le_pow₀ ((one_le_div hg').mpr h)
      _ = _ := by field_simp
  · have hJ : 0 < gridOrder n G := by unfold gridOrder; positivity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),← he]
    calc
      _ = (gridOrder n G^2*criticalSize n G)*n/G := by ring
      _ = _ := by rw [gridOrder_sq hn hg ht hc]; field_simp; exact hc

/-- D = 1 tests the conjectured scale. Taking D = √(1+log n)
narrows the exceptional range at the cost of a weaker threshold. -/
def middleWidth (n G : ℕ) (D : ℝ) :=
  (criticalSize n G/G)*D^2/(1+log n)

private theorem middleWidth_eq {D : ℝ} (hn : 0 < n) (hg : 0 < G) (hd : 1 ≤ D) :
    √(1+log n)*√((n:ℝ)*middleWidth n G D) = D*√((n:ℝ)*(criticalSize n G/G)) := by
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hq := criticalSize_pos hn hg
  rw [← sqrt_mul (by positivity),show (1+log n)*((n:ℝ)*middleWidth n G D) =
    D^2*((n:ℝ)*(criticalSize n G/G)) by unfold middleWidth; field_simp,
    sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith)]

/-- All the witnesses are fixed before the family of windows is chosen. -/
def MiddleSupply (f g : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (α β L K D : ℝ) : Prop :=
  ∃ (P : Bins) (m : ℕ) (s : ℕ → ℕ) (U : Finset ℝ) (k : ℝ → ℝ × ℝ),
    GridFit f X G P ∧ gridMinOf f G X = (occupied X P:ℝ) ∧ Unmergeable f X P ∧
    GridSeq P G m s ∧ α*(n:ℝ)^(2/3:ℝ) ≤ U.card ∧
    (∀ x ∈ U, k x ∈ middleBins P X G L (middleWidth n G D) ∧ x ∈ Ico (k x).1 (k x).2 ∧
      RobustCrossing X (k x).1 (k x).2 (β/n) x) ∧
    ∀ W : Finset BandWindow, (∀ b ∈ W, b.Valid g n G) →
      let T := bandUnion W X G m s
      let cost := ∑ b ∈ W, b.cost f g n G
      ((U.filter fun x => k x ∈ T).card:ℝ) ≤ cost * visitCost K n (1/√G) ∧
      (U.card:ℝ) ≤ (cost + (((U.image k) \ T).card:ℝ)) * visitCost K n (1/√G)

theorem CrossingProfile.middle {D : ℝ} (p : CrossingProfile f X G α β L K (middleWidth n G D))
    (hf : Dens f g) (hn : 0 < n) (hg : 0 < G) (up : G ≤ n^2) (hk : 0 < K) (hd : 1 ≤ D)
    (small : gridMinOf f G X < α/(2*K)*gridOrder n G/D) :
    MiddleSupply f g X G (α/2) β L K D := by
  obtain ⟨P,U,k,fit,he,strict,card,mark,narrow,wide⟩ := p
  obtain ⟨m,s,seq⟩ := fit.1.gridSeq hg
  let S := middleBins P X G L (middleWidth n G D)
  let V := U.filter fun x => k x ∈ S
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hcost : 0 ≤ visitCost K n (1/√G) := by unfold visitCost; positivity
  have load (T : Bins) : ((V.filter fun x => k x ∈ T).card:ℝ) ≤
      T.card * visitCost K n (1/√G) := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (wide T)
    intro x hx
    obtain ⟨hx,ht⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,ht⟩
  refine ⟨P,m,s,V,k,fit,he,strict,seq,?_,?_,?_⟩
  · have h₁ : gridMinOf f G X * visitCost K n (middleWidth n G D) ≤
        α/2*(n:ℝ)^(2/3:ℝ) := by
      refine (mul_le_mul_of_nonneg_right small.le (by unfold visitCost; positivity)).trans_eq ?_
      have hd0 : 0 < D := by linarith
      rw [visitCost,middleWidth_eq hn hg hd,← (critical_width hn hg up).2]
      field_simp
    have h₂ : (V.card:ℝ) + ((U.filter fun x => k x ∉ S).card:ℝ) = U.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (fun x => k x ∈ S)
    unfold S at h₂
    linarith only [h₁,h₂,card,narrow]
  · intro x hx
    obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
    exact ⟨hm,(mark x hx).2⟩
  intro W hw
  let T := bandUnion W X G m s
  have hT := bandUnion_card seq fit strict hf hn hg W hw
  have h₃ := (load T).trans (mul_le_mul_of_nonneg_right hT hcost)
  refine ⟨h₃,?_⟩
  have h₄ : V ⊆ (V.filter fun x => k x ∈ T) ∪
      (V.filter fun x => k x ∈ (V.image k \ T)) := by
    intro x hx
    by_cases ht : k x ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,ht⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hx,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem k hx,ht⟩⟩)
  rw [add_mul]
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card h₄).trans (Finset.card_union_le _ _))) ?_
  rw [Nat.cast_add]
  exact add_le_add h₃ (load _)

/-- Uniform over deterministic grids. The rational windows in the second
alternative can depend on the sample. The outer probability bounds the event
that both alternatives fail, without measurability assumptions on selectors. -/
theorem grid_middle_alternative (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c α β L K C : ℝ, 0 < c ∧ 0 < α ∧ 0 < β ∧ 0 < L ∧ 0 < K ∧ 0 < C ∧
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G → G ≤ n^2 → ∀ D : ℝ, 1 ≤ D →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*gridOrder n G/D ∧
        ¬ MiddleSupply (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) X G α β L K D} ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨α,β,L,K,C,hα,hβ,hl,hk,hC,hp⟩ :=
    crossing_profile h.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  refine ⟨α/(2*K),α/2,β,L,K,C,by positivity,half_pos hα,hβ,hl,hk,hC,fun δ hδ => ?_⟩
  filter_upwards [hp δ hδ,eventually_gt_atTop 0] with n hn hn0 G hG up D hd
  have hg : 0 < G := by exact_mod_cast (show (0:ℝ) < G from
    lt_of_lt_of_le (by positivity : 0 < C*n) hG)
  have he := hn G hG up (middleWidth n G D) (by
    rw [middleWidth_eq hn0 hg hd]
    exact one_le_mul_of_one_le_of_one_le hd (Real.one_le_sqrt.mpr (critical_width hn0 hg up).1))
  rw [h.law_ext] at he
  have := h.prob
  refine (measureReal_mono ?_).trans he
  intro X hx hp
  exact hx.2 (hp.middle h.dens hn0 hg up hk hd (by rw [(ext_counts f _ _).1]; exact hx.1))

end OracleCount.GridH1
