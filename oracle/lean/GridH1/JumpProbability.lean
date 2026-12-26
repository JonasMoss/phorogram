module

public import GridH1.JumpSplit

/-! Joint site and excursion bounds at two resolutions. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G N M Q k K m : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a D U W Y lo hi lam : ℝ} {O : Set ℝ} {S : Finset ℕ}

structure JumpVisits (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k K N M : ℕ) (w H D U W Y : ℝ) : Prop where
  band : BandVisits f g A B O X G Q k K N w H U
  coarse : ∀ P, GridFit f X G P →
    (((posKnots P).image (cellOf N) ∩ jumpCells g N M A B w D O).card:ℝ) ≤ W
  fine : ∀ P, GridFit f X G P → (((posKnots P).image (cellOf M)).card:ℝ) ≤ Y

theorem JumpVisits.sites (ev : JumpVisits f g A B O X G Q k K N M w H D U W Y)
    (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) (nm : N ≤ M) (hd : 0 < D)
    (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    (S.card:ℝ) ≤ (2*U + rankCap N a w η * (W + 48*D*width M/η^2*Y)) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  refine (ev.band.fitted_sites geom seq fit calm hg hA sites).trans
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)) le_rfl)
  have := width_pos M
  exact (fittedCharge_split geom seq fit hf calm hn hg hA nm hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add (ev.coarse P fit)
      (mul_le_mul_of_nonneg_left (ev.fine P fit) (by positivity))) (by unfold rankCap; positivity))

theorem jump_visits_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q T₀ C J F L Z : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T₀ ∧ 0 < C ∧ 0 < J ∧ 0 < F ∧ 0 < L ∧ 0 < Z ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ) (G N M Q : ℕ), 2 ≤ T → (n:ℝ) = T^3 →
    2*T ≤ (G:ℝ) → G ≤ n^2 → N ≤ M → Z ≤ n*width M → 0 < Q →
    ∀ w H : ℝ, 0 < w → 2*(Q:ℝ)/G ≤ w → T₀ ≤ H → H^2 = (n:ℝ)/G*Q →
    ∀ (O : Set ℝ) (D μ : ℝ), 0 < D → 0 < μ →
    ((jumpCells g N M A B w D O).card:ℝ) ≤ μ*2^N →
    (iidLaw (densLaw f) n).real {X | ¬ JumpVisits f g A B O X G Q (trialBudget q n)
      (edgeBudget C n G ⌈2*(2*w)*G⌉₊ (logBudget n) (2*H)) N M w H D
      (J/ε*√(T/width N)) (F/ε*sparseBudget n N T μ) (L/ε*√(T/width M))} ≤ ε := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨q,T₀,C,J,hq,hq',hT,hC,hJ,band⟩ := band_visits_probability hf spot hA hB
  obtain ⟨F,Z,hF,hZ,sparse⟩ := visited_sparse hf
  obtain ⟨L,hL,vis⟩ := visited_uniform hf
  refine ⟨q,T₀,C,3*J,3*F,3*(L+1),max Z (2/lam),hq,hq',hT,hC,by positivity,by positivity,
    by positivity,lt_max_of_lt_left hZ,fun ε hε => ?_⟩
  filter_upwards [band (ε/3) (by positivity)] with n ev T G N M Q ht he hg up nm hw hQ w H hw' span hh eq O D μ _ hμ size
  obtain ⟨hz,hl⟩ := max_le_iff.mp hw
  have fine : 2 ≤ n*(lam*width M) := by linarith only [(div_le_iff₀ hlam).mp hl]
  have coarse := mul_le_mul_of_nonneg_left (width_anti.antitone nm) (Nat.cast_nonneg (α := ℝ) n)
  have bad := ev T G N Q ht he hg up (fine.trans (by gcongr; exact width_anti.antitone nm)) hQ w H hw' span hh eq O
  rw [show J/(ε/3) = 3*J/ε by ring] at bad
  have valid (z) (h : z ∈ jumpCells g N M A B w D O) : z < 2^N := by
    rcases Finset.mem_union.mp h with h|h <;> exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  obtain ⟨V,int,nn,mean,all⟩ := sparse n T ht he G (by linarith) N (hz.trans coarse) _ μ hμ valid size
  obtain ⟨V',int',nn',mean',all'⟩ := vis n T ht he G hg M fine
  have ht' : 0 < T := by linarith
  let W := 3*F/ε*sparseBudget n N T μ
  let Y := 3*(L+1)/ε*√(T/width M)
  have pos : 0 < W := by
    have := log_natCast_nonneg n
    unfold W sparseBudget
    positivity
  have pos' : 0 < Y := by
    have := width_pos M
    unfold Y
    positivity
  have tail : (iidLaw (densLaw f) n).real {X | W ≤ V X} ≤ ε/3 := by
    apply le_of_mul_le_mul_left _ pos
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) int W).trans (mean.trans_eq ?_)
    unfold W
    field_simp
  have tail' : (iidLaw (densLaw f) n).real {X | Y ≤ V' X} ≤ ε/3 := by
    apply le_of_mul_le_mul_left _ pos'
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn') int' Y).trans (mean'.trans ?_)
    unfold Y
    rw [show 3*(L+1)/ε*√(T/width M)*(ε/3) = (L+1)*√(T/width M) by field_simp]
    gcongr
    linarith
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add bad ((measureReal_union_le _ _).trans (add_le_add tail tail'))).trans_eq (by ring)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all,all'] with X cnt cnt' h
  by_contra hnot
  obtain ⟨h1,h2⟩ := not_or.mp hnot
  obtain ⟨h3,h4⟩ := not_or.mp h2
  exact h ⟨not_not.mp h1,fun P fit => (cnt P fit).trans (not_le.mp h3).le,
    fun P fit => (cnt' P fit).trans (not_le.mp h4).le⟩

/-- Exponents of coarse width, window, fine width and energy inflation.
The final two inequalities compare the two extra costs to the run budget. -/
theorem jump_exponents {α : ℝ} (ha : 0 ≤ α) (ha' : α < 1) :
    ∃ b u t κ : ℝ, 3/5 < b ∧ b < u ∧ u < 2/3 ∧ u < t ∧ t < 1 ∧
      0 < κ ∧ κ < b ∧ α*t-b ≤ -κ ∧
      1/6+b/2-κ/8+(u-b) < 1/6+u/2 ∧
      1/6+t/2+(κ-b-t+2*u)+(u-b) < 1/6+u/2 := by
  let δ := (1-α)/100
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ ≤ 1/100 := by unfold δ; linarith
  have eq : 100*δ = 1-α := by unfold δ; ring
  refine ⟨5/8,5/8+δ,5/8+16*δ,5*δ,?_⟩
  have := mul_lt_mul_of_pos_right ha' hd
  constructor <;> norm_num
  repeat' first | constructor | linarith

end OracleCount.GridH1
