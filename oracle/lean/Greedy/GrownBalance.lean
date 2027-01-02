import Greedy.GrownFloor

/-!
# Balance instead of a floor

The corollary of Theorem 1 in section 2 of oracle/entries/fitted-trees.md: every cut leaves at least
a share η of the count of its bin on both sides. Stop each branch at the first bin with at most
n^(2/3) observations. The expected loss is of order n^(-2/3). Section 3 of oracle/note/cart-width.tex.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f g : ℝ → ℝ} {X : List ℝ} {l r c : Cut X} {η κ : ℝ}

/-- On the good event, a bin with mass above h has a midpoint cut close to the median. -/
theorem median_cut (hf : Dens f g) {h ε : ℝ} (hh : 0 < h) (hη : 0 < η) (hε : ε ≤ (1/2-η)/2)
    (hη' : η < 1/2) (hg : Good f X (ε*h)) (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1)
    (hm : h ≤ mass l r) : ∃ c : Cut X, shareRule η l c r := by
  have hn : (0:ℝ) < X.length := by
    rcases X.length.eq_zero_or_pos with h' | h'
    · rw [mass, h', Nat.cast_zero, div_zero] at hm; linarith
    · exact_mod_cast h'
  have hF := hf.mono hlr.le
  have hbig := (abs_le.mp (hg l r h0 hlr.le h1)).2
  rw [err] at hbig
  have hεh : ε*h ≤ (1/2-η)/2*h := mul_le_mul_of_nonneg_right hε hh.le
  have hηm : 0 < η * mass l r := mul_pos hη (hh.trans_le hm)
  have hk : (1/2-η)*h ≤ (1/2-η)*mass l r := mul_le_mul_of_nonneg_left hm (by linarith)
  have hk0 : 0 ≤ (1/2-η)*h := mul_nonneg (by linarith) hh.le
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hlr.le (prim_cont hf.cont).continuousOn
    (show (prim f l.x + prim f r.x)/2 ∈ Icc (prim f l.x) (prim f r.x) by
      constructor <;> linarith)
  have b1 := (abs_le.mp (hg l (cutAt X t) h0 ht.1 (ht.2.trans h1))).1
  have b2 := (abs_le.mp (hg (cutAt X t) r (h0.trans ht.1) ht.2 h1)).1
  rw [err] at b1 b2
  change -(ε*h) ≤ _ - (prim f t - prim f l.x) at b1
  change -(ε*h) ≤ _ - (prim f r.x - prim f t) at b2
  have c1 : η * mass l r ≤ mass l (cutAt X t) := by linarith
  have c2 : η * mass l r ≤ mass (cutAt X t) r := by linarith
  have pos {a b : Cut X} (h' : η * mass l r ≤ mass a b) : a.k < b.k := by
    by_contra hn
    have : (b.k:ℝ) ≤ a.k := by exact_mod_cast not_lt.mp hn
    have : mass a b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have share {a b : Cut X} (h' : η * mass l r ≤ mass a b) :
      η * ((r.k:ℝ) - l.k) ≤ (b.k:ℝ) - a.k := by
    rw [mass, mass, ← mul_div_assoc, div_le_div_iff_of_pos_right hn] at h'
    exact h'
  have p1 := pos c1
  have p2 := pos c2
  have hl : l.x < t := ht.1.lt_of_ne fun h' => by
    rw [← h'] at e
    linarith
  have hr : t < r.x := ht.2.lt_of_ne fun h' => by
    rw [h'] at e
    linarith
  obtain ⟨c, hc, hi, hk⟩ := exists_midpoint hl hr p1 p2
  exact ⟨c, hi, hc, hk ▸ p1, hk ▸ p2, hk ▸ share c1, hk ▸ share c2⟩

/-- **Balance.** Let f be a density in H^1[0,1] that is bounded away from zero, for example a
positive C^1 density, and let 0 < η < 1/2. Grow CART at midpoints, by least squares or likelihood,
with no floor except one observation, but let each part keep a share η of the observations of its
bin. Stop each branch at the first bin with at most n^(2/3) observations. The expected loss of this
tree, and of the best pruning, is at most K n^(-2/3). -/
theorem balance_rate (hf : H1Density f) (hpos : ∃ κ > 0, ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x)
    (hη : 0 < η) (hη' : η < 1/2) : ∃ (K : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      RiskLe f n (K * (n:ℝ)^(-(2/3):ℝ)) fun _ l P r => ∃ s, (s = lsScore ∨ s = logScore) ∧
        ∃ T, Grown (shareRule η) (scoreGain s) l T r ∧
          (P = T.stopAt ((n:ℝ)^(2/3:ℝ)) l r ∨ BestPruning f l P T r) := by
  obtain ⟨κ, hκ0, hκ⟩ := hpos
  have hκ' : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ ext f x := fun x hx => by rw [ext_eq hx]; exact hκ x hx
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set S := 2 + ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2
  have hS : 0 < S := by positivity
  set ε := η*(1/2-η)/2
  have hε : 0 < ε := by have := sub_pos.mpr hη'; positivity
  have hε1 : ε ≤ (1/2-η)/2 := by unfold ε; nlinarith
  have hε2 : ε ≤ η/2 := by unfold ε; nlinarith
  obtain ⟨K, N, hK, H⟩ := rule_rate hf (C := 2/κ) (c := 1) (lam := 0) one_pos
    (show 0 < 1/(2*S)*η by positivity) hε le_rfl
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 (4/η) ≤ (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hlarge
  refine ⟨K, max 1 (max N N'), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
  obtain ⟨t1, t2⟩ := max_le_iff.mp (hN' n hn.2.2)
  have ht3 := cube_root n
  have eb : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have eh : (n:ℝ)^(-(2/3):ℝ) = (((n:ℝ)^(1/3:ℝ))⁻¹)^2 := by
    rw [Real.rpow_neg hn0.le, eb, inv_pow]
  rw [eh, eb]
  have H' := H n hn.2.1
  clear H hN' hlarge
  generalize (n:ℝ)^(1/3:ℝ) = t at *
  have ht : 0 < t := by linarith
  have hb : t^2 / n = t⁻¹ := by rw [← ht3]; field_simp
  let A : ∀ X : List ℝ, Rule X := fun X l c r => t^2 < (r.k:ℝ) - l.k ∧ shareRule η l c r
  have hinside : ∀ (X : List ℝ) (l c r : Cut X), A X l c r → Inside l c r := fun _ _ _ _ h => h.2.1
  have h4 : 4 ≤ η*t^2 := by
    rw [div_le_iff₀ hη] at t2; nlinarith [mul_le_mul_of_nonneg_left t1 (mul_pos hη ht).le]
  have hcount : ∀ (X : List ℝ) (l r : Cut X) (G : Tree X), X.length = n → Root l r →
      Legal (A X) l G r → Leaves (fun l r => η*t^2 ≤ (r.k:ℝ) - l.k) l G r := by
    intro X l r G hX hR hG
    refine hG.leaves (S := fun l r => η*t^2 ≤ (r.k:ℝ) - l.k) (fun l c r h _ => ?_) ?_
    · have := mul_le_mul_of_nonneg_left h.1.le hη.le
      exact ⟨this.trans h.2.2.2.2.2.1, this.trans h.2.2.2.2.2.2⟩
    · rw [hR.none, hR.all, hX, ← ht3, Nat.cast_zero, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_right t1 (sq_nonneg t), sq_nonneg t]
  obtain ⟨B, b1, b2, b3⟩ := H' t⁻¹ (by rw [inv_mul_cancel₀ ht.ne'])
    (inv_le_one_of_one_le₀ t1) A hinside (by
      intro X l r G hX hR hG
      refine (hcount X l r G hX hR hG).mono fun l r h => .inr ?_
      have : (l.k:ℝ) + 4 ≤ r.k := by linarith
      exact_mod_cast this) (by
      intro X l r G hX hR hG hfull hg
      refine (((bins_in_unit (hinside X) hR hG).and (hcount X l r G hX hR hG)).and hfull).mono
        fun l r h => ?_
      obtain ⟨⟨⟨h2, h3, h5⟩, h6⟩, h7⟩ := h
      have hXn : (X.length:ℝ) = n := by rw [hX]
      have hti : 0 < t⁻¹ := inv_pos.mpr ht
      constructor
      · rw [mul_assoc]
        refine width_of_mass hf.dens (ε := ε/η) (by positivity) ?_ ?_ h2 h3.le h5 ?_
        · rw [div_le_iff₀ hη]; linarith
        · have e : ε/η*(η*t⁻¹) = ε*t⁻¹ := by field_simp
          rw [e]; exact hg
        · rw [mass, hXn, ← hb, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h6 hn0.le
      · have hle : (r.k:ℝ) - l.k ≤ t^2 := by
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨c, hc⟩ := median_cut hf.dens hti hη hε1 hη' hg h2 h3 h5 (by
            rw [mass, hXn, ← hb]
            exact div_le_div_of_nonneg_right hlt.le hn0.le)
          exact h7 c ⟨hlt, hc⟩
        have a1 : mass l r ≤ t⁻¹ := by
          rw [mass, hXn, ← hb]; exact div_le_div_of_nonneg_right hle hn0.le
        have a2 := (abs_le.mp (hg l r h2 h3.le h5)).1
        rw [err] at a2
        have a3 := prim_ge hf.dens.cont hκ' h2 h3.le h5
        have a4 : ε*t⁻¹ ≤ t⁻¹ := mul_le_of_le_one_left hti.le (by linarith)
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
        linarith)
  refine ⟨B, b1, b2, b3.mono fun Y h l r P hR hP => ?_⟩
  obtain ⟨s, hs, T, hT, hP⟩ := hP
  obtain ⟨q1, q2⟩ := hT.stopAt (t^2)
  have self : treeLoss f l (T.stopAt (t^2) l r) r ≤ B Y :=
    h l r _ hR ⟨_, s, hs, q2.legal, q2.full, .refl _, le_rfl⟩
  rcases hP with rfl | hP
  · exact self
  · exact (hP.2 _ q1).trans self

end GrownTree
