module

public import GridMiddle.Band
public import GridMiddle.Visits
public import GridFine.VisitedFine

/-! A deterministic finite cover criterion for FewVisits. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

theorem block_margins {x y : ℝ} (hx : 13/100 ≤ x) (hx' : x ≤ 2/9)
    (hy : 3*x ≤ y) (hy' : y ≤ 68/100) :
    let a := max (5/2*x+1/200) (y-x)
    let b := min y (57/100)
    1/125 ≤ b-a ∧ 1/40 ≤ 1+x-2*a ∧ 1/100 ≤ 2*a-5*x ∧
      1/100 ≤ 1+x-a-b ∧ 1/10 ≤ 1/3-x ∧ 3/50 ≤ b/2-x := by
  dsimp only
  simp only [max_def,min_def]
  split_ifs <;> repeat' first | constructor | linarith

structure BandData where
  J : ℕ
  D : ℕ
  R : ℝ
  A : ℝ
  v : ℝ

def charge (C q : ℝ) (n G Q : ℕ) (H : ℝ) (b : BandData) : ℕ :=
  2*runBudget C n G Q b.D (trialBudget q n) (logBudget n) H

def Cover (n G Q : ℕ) (T H κ K L ε C q M : ℝ) : Prop :=
  ∃ d : ℕ, ∃ b : Fin d → BandData,
    (∀ i, BandScale n G Q (b i).J (b i).D (b i).R (b i).A H (L/T) (b i).v ∧
      4*G ≤ n*(b i).J) ∧
    (∀ u, residualHeight n G Q K u → u/((n:ℝ)/G) ≤ 3/2+L/T → ∃ i, band ((n:ℝ)/G) (b i).R (b i).v u) ∧
    ∑ i, (charge C q n G Q H (b i):ℝ) * (M*(√(T*G/(b i).J)+1)) ≤
      κ*(Q*√(T*G/Q))*(ε/2)

theorem fewVisits_of_cover :
    ∃ C q M : ℝ, 1 ≤ C ∧ 0 < q ∧ 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → G ≤ n^2 → ∀ l κ K L : ℝ,
    let T := (n:ℝ)^(1/3:ℝ)
    let Q := window n G l
    let H := √((n:ℝ)/G)*√(Q:ℝ)
    16 ≤ T → (n:ℝ) = T^3 → 4*T ≤ (G:ℝ) → 0 < Q → 128 ≤ H → 0 < κ →
    Cover n G Q T H κ K L ε C q M → FewVisits n G l κ K L ε := by
  obtain ⟨C,q,hC,hq,hp⟩ := band_high_prob
  obtain ⟨M,hM,hv⟩ := visited_grid_fine
  refine ⟨C,q,M,hC,hq,hM,?_⟩
  intro ε hε
  filter_upwards [hp (ε/2) (by positivity),eventually_gt_atTop 0] with n h hn0 G hg hg' l κ K L
  intro T Q H hT hn hG hQ hh hκ hc
  obtain ⟨d,b,scale,cover,cost⟩ := hc
  have he : H^2 = (n:ℝ)/G*Q := by unfold H; rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  obtain ⟨E,hem,hep,hs⟩ := h G Q hg hg' hQ H hh he
  choose V vi vn ve va using fun i => hv n T hT hn G hG (b i).J (scale i).1.block (scale i).2
  let c (i : Fin d) := charge C q n G Q H (b i)
  let W (X : Fin n → ℝ) := ∑ i, (c i:ℝ)*V i X
  let μ := iidLaw linearLaw n
  let t := κ*(Q*√(T*G/Q))
  have ht0 : 0 < T := by linarith
  have ht : 0 < t := by unfold t; positivity
  have wi : Integrable W μ := integrable_finsetSum _ fun i _ => (vi i).const_mul _
  have wn : ∀ X, 0 ≤ W X := fun X => Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (vn i X)
  have we : ∫ X, W X ∂μ ≤ t*(ε/2) := by
    unfold W
    rw [integral_finsetSum _ fun i _ => (vi i).const_mul _]
    refine le_trans ?_ cost
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ve i) (by positivity)
  let F := {X | t ≤ W X}
  have fp : μ.real F ≤ ε/2 := le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall wn) wi t).trans we) ht
  obtain ⟨Z,hZ,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr va))
  refine ⟨(Eᶜ ∪ toMeasurable μ F ∪ Z)ᶜ,
    ((hem.compl.union (measurableSet_toMeasurable _ _)).union hZm).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [show (iidLaw linearLaw n).real Z = 0 by simp [measureReal_def,hZ0],add_zero]
    refine (measureReal_union_le _ _).trans ?_
    have eq : μ.real (toMeasurable μ F) = μ.real F := by simp [measureReal_def]
    exact (add_le_add hep (eq.le.trans fp)).trans (by linarith)
  intro X hx B fit _ _ m g s _
  have he' : X ∈ E := by by_contra hh; exact hx (.inl (.inl hh))
  have hw : W X < t := lt_of_not_ge fun hh => hx (.inl (.inr (subset_toMeasurable μ F hh)))
  have hv' := not_not.mp (fun hh => hx (.inr (hZ (show X ∈ _ from hh))))
  let S (i : Fin d) := nearSites X B G m g (band ((n:ℝ)/G) (b i).R (b i).v) H (L/T)
  have sub : nearSites X B G m g (residualHeight n G Q K) H (L/T) ⊆ Finset.univ.biUnion S := by
    intro a ha
    obtain ⟨⟨hr,hd,j,hj,hl,hu,hb⟩,ht'⟩ := near_mem.mp ha
    have height : binHeight X G g j / ((n:ℝ)/G) ≤ 3/2+L/T := by
      have loc : (a:ℝ)/G ∈ Ico ((g j:ℝ)/G) ((g (j+1):ℝ)/G) :=
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity),
          (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<G)).mpr (by exact_mod_cast hu)⟩
      have ha1 : (a:ℝ)/G < 1 := (div_lt_one (by positivity : (0:ℝ)<G)).mpr
        (by exact_mod_cast Finset.mem_range.mp hr)
      rw [fit.valid.histogram_eq X (s.mem j hj) loc] at ht'
      change |seqHeight X G g j - (1/2+(a:ℝ)/G)| ≤ L/T at ht'
      rw [bin_density hn0 hg s X j hj]
      linarith [(abs_le.mp ht').2]
    obtain ⟨i,hi⟩ := cover _ hb height
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,near_mem.mpr
      ⟨⟨hr,hd,j,hj,hl,hu,hi⟩,ht'⟩⟩
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ hw.le
  apply Finset.sum_le_sum
  intro i _
  have hl : (S i).card ≤ visited g m (b i).J * c i :=
    hs X he' B fit m g s _ _ _ _ _ _ (scale i).1
  refine le_trans (Nat.cast_le.mpr hl) ?_
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hv' i B fit m g s) (by positivity)

/-- Retain only dyadic levels whose denominator interval can meet the
residual cutoffs. The band width is in density units. -/
theorem residual_dyadic {n G Q : ℕ} {K u : ℝ} (hn : 0 < n) (hg : 0 < G)
    (hq : 0 < Q) (hk : 0 ≤ K) (hu : residualHeight n G Q K u)
    (height : u/((n:ℝ)/G) ≤ 2) (wide : 64 ≤ strip n G Q*Q) :
    let ν := (n:ℝ)/G
    let h := strip n G Q
    ∃ j : ℕ, let R := (2:ℝ)^j
             1 ≤ 8*ν*R ∧ R ≤ 4/h ∧ 16*(n:ℝ)^(1/3:ℝ) < K*ν*(2*R)^2 ∧
             band ν R (64/(ν*R^2*(h*Q))) u := by
  intro ν h
  obtain ⟨r,p,hr,hr',hp,hu,hl⟩ := hu
  let j := Nat.log 2 r
  let R := (2:ℝ)^j
  have h1 : R ≤ r := by
    unfold R j
    exact_mod_cast Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  have h2 : (r:ℝ) < 2*R := by
    have ht := Nat.lt_pow_succ_log_self (b := 2) (by decide) r
    rw [pow_succ,mul_comm] at ht
    unfold R j
    exact_mod_cast ht
  have hv : 0 < ν := by unfold ν; positivity
  have hh : 0 < h := by unfold h strip; positivity
  have hR : 0 < R := by unfold R; positivity
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have cutoff : 1 ≤ 8*ν*R := by
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have err : 32/((r:ℝ)*(h*Q)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      have hw : 64 ≤ h*Q := wide
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ h*Q) hr1]
    have high := mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp height) hr0.le
    linarith only [hp1,high,(abs_lt.mp (hu.trans_le err)).1,
      mul_lt_mul_of_pos_left h2 hv]
  refine ⟨j,cutoff,h1.trans hr',hl.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr0.le h2.le 2) (by positivity)),r,p,hr,h1,h2,?_⟩
  change |u*r-p| < 32/(r*(h*Q)) at hu
  calc
    _ = |u*r-p|/(ν*r) := by
      rw [show u/ν-p/(ν*r) = (u*r-p)/(ν*r) by field_simp,abs_div,abs_of_pos (by positivity : 0 < ν*r)]
    _ ≤ 32/(r*(h*Q))/(ν*r) := div_le_div_of_nonneg_right hu.le (by positivity)
    _ = 64/(ν*(r:ℝ)^2*(h*Q))/2 := by field_simp; ring
    _ ≤ 64/(ν*R^2*(h*Q))/2 := by gcongr

end OracleCount.GridMiddle
