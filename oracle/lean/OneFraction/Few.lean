import OneFraction.Near
import OneFraction.CutUp
import Mathlib.Tactic

/-! # Above the critical price the best tree has few narrow bins

`few_bins` is the step for one sample, `total_mean` the mean over samples. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η l r τ : ℝ} {t : CutTree}

/-- The bias removed by the cuts of narrow bins. -/
theorem low_bias (hf : Dens f g) (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (hτ : 0 < τ) :
    lowSum τ (fun x c y => -change (fun e => bias f e.1 e.2) x c y) t l r ≤ τ^2*∫ x in l..r, g x^2 := by
  have nn (l r : ℝ) (h : l < r) : 0 ≤ ∫ x in l..r, g x^2 :=
    intervalIntegral.integral_nonneg_of_forall h.le fun _ => sq_nonneg _
  induction t generalizing l r with
  | leaf => exact mul_nonneg (sq_nonneg τ) (nn l r hlr)
  | node p t u iht ihu =>
    unfold lowSum; split_ifs with hc
    · have a := sum_bins hη ht hlr fun e => bias f e.1 e.2
      have b : 0 ≤ ∑ e ∈ (node p t u).bins l r, bias f e.1 e.2 :=
        Finset.sum_nonneg fun e he => bias_nonneg ((bins_facts hη ht hlr).1 e he).2.1.le
      have c := bias_le_energy hf hlr.le
      have d : nodeSum (fun x c y => -change (fun e => bias f e.1 e.2) x c y) (node p t u) l r =
          -nodeSum (change fun e => bias f e.1 e.2) (node p t u) l r := by
        have := nodeSum_add (φ := change fun e => bias f e.1 e.2) (ψ := fun _ _ _ => 0) (-1) 0 (node p t u) l r
        simpa using this
      have w := sub_pos.2 hlr
      have k : (r-l)^2 ≤ τ^2 := pow_le_pow_left₀ w.le hc 2
      have := mul_le_mul_of_nonneg_right k (nn l r hlr)
      rw [d]; simp only at a; linarith
    · obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
      have := intervalIntegral.integral_add_adjacent_intervals (hf.sq l (l+p*(r-l))) (hf.sq (l+p*(r-l)) r)
      rw [← this, mul_add]
      exact add_le_add (iht ht.2.1 h1) (ihu ht.2.2 h2)

theorem lowSum_smul (c τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (t : CutTree) (l r : ℝ) :
    lowSum τ (fun x y z => c*φ x y z) t l r = c*lowSum τ φ t l r := by
  have := lowSum_add (φ := φ) (ψ := fun _ _ _ => 0) c 0 τ t l r
  simpa using this

/-- The payment of a cut in the upper bound. -/
def payUp (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (δ κ : ℝ) (N₀ : ℕ) (l r : ℝ) (a b : ℕ) : ℝ :=
  upE δ κ N₀ (share f F l r) (a+b) a

theorem num_split (X : Fin n → ℝ) {c : ℝ} (h1 : l < c) (h2 : c < r) :
    num X (Ico l r) = num X (Ico l c) + num X (Ico c r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e (S : Set ℝ) : num X S = 0 := by
      unfold num; exact Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
    simp [e]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := mass_split X h1 h2
  rw [mass_num, mass_num, mass_num, ← add_div, div_left_inj₀ hn'] at this
  exact_mod_cast this

/-- **Few narrow bins.** Let A v < price. If every cut of a narrow bin gains at most A times its payment
plus B times the bias it removes, a nearly best tree has few bins. -/
theorem few_bins (s : Score) (hf : Dens f g) (hF : Away F η) {price w v A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : A*v < price) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hτ : 0 < τ) (hτ1 : η*τ ≤ 1)
    (ht : t.Uses (one F) 0 1) (hw : ∀ e ∈ t.bins 0 1, w ≤ e.2-e.1)
    (hb : NearBest s price (fun B => B.card) X (treeMenu (one F) w) (t.bins 0 1))
    {E : ℝ → ℝ → ℕ → ℕ → ℝ} (hcut : ∀ x y, Cell t 0 1 (x,y) → Cell t 0 1 (x,cut F x y) → Cell t 0 1 (cut F x y,y) →
      y-x ≤ τ → n*change (part s X) x (cut F x y) y ≤ A*E x y (num X (Ico x (cut F x y))) (num X (Ico (cut F x y) y)) +
        B*(n*-change (fun e => bias f e.1 e.2) x (cut F x y) y))
    {J k : ℕ} (hJ : depth t ≤ J) (hk : (1-η)^k ≤ τ) :
    ((t.bins 0 1).card:ℝ) ≤ 1/(η*τ) +
      (A*total F τ (fun x y => best F E v J x y (seen F X J x y)) k 0 1 + B*(n*τ^2*slopeEnergy g) + 1)/(price-A*v) := by
  have hη := hF.pos
  have hbal := ht.balanced hF.one
  have h01 : (0:ℝ) < 1 := one_pos
  have hpr := trim_prunes τ t 0 1
  have hP : (trim τ t 0 1).bins 0 1 ∈ treeMenu (one F) w := by
    refine ⟨_, hpr.uses ht, fun e he => ?_, rfl⟩
    obtain ⟨g, hg, k1, k2⟩ := hpr.covers hη hbal h01 e he
    linarith [hw g hg]
  have hopt := hb.2 _ hP
  rw [value_part s (bins_free hη (hpr.balanced hbal)) hn hX, value_part s (bins_free hη hbal) hn hX,
    sum_trim (τ := τ) hη hbal h01 (part s X)] at hopt
  have hcard := card_trim (τ := τ) hη hbal h01
  have hct := trim_card hη hbal h01 hτ (by rwa [sub_zero])
  set low := lowSum τ (fun _ _ _ => 1) t 0 1
  set L := lowSum τ (change (part s X)) t 0 1
  set P := lowSum τ (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y))) t 0 1
  set b := lowSum τ (fun x c y => -change (fun e => bias f e.1 e.2) x c y) t 0 1
  have h1 : n*L ≤ A*P + B*(n*b) := by
    have h := lowSum_mono (φ := fun x c y => n*change (part s X) x c y)
      (ψ := fun x c y => A*E x y (num X (Ico x c)) (num X (Ico c y)) + B*(n*-change (fun e => bias f e.1 e.2) x c y))
      (τ := τ) (S := one F) (t := t) (l := 0) (r := 1) (fun x p y a b c d e => by
        have hp : p = F x y := d
        subst hp
        exact hcut x y a b c e) hF.one hη ht h01
    rwa [lowSum_smul, lowSum_add (φ := fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)))
      (ψ := fun x c y => n*-change (fun e => bias f e.1 e.2) x c y), lowSum_smul] at h
  have h3 : b ≤ τ^2*slopeEnergy g := low_bias hf hη hbal h01 hτ
  have h4 : P - v*low ≤ total F τ (fun x y => best F E v J x y (seen F X J x y)) k 0 1 := by
    have h := lowSum_total (v := v) X hF E ht h01 hJ (by simpa using hk : (1-η)^k*(1-0) ≤ τ)
    have h5 := lowSum_add (φ := fun x c y => E x y (num X (Ico x c)) (num X (Ico c y))) (ψ := fun _ _ _ => 1) 1 (-v) τ t 0 1
    have e : (fun x c y => 1*E x y (num X (Ico x c)) (num X (Ico c y)) + -v*1) =
        fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v := by funext x c y; ring
    rw [e] at h5
    rw [h5] at h
    linarith
  set G := total F τ (fun x y => best F E v J x y (seen F X J x y)) k 0 1
  have h6 := mul_le_mul_of_nonneg_left h4 hA
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)) hB
  have h8 : low ≤ (A*G + B*(n*τ^2*slopeEnergy g) + 1)/(price-A*v) := by
    rw [le_div_iff₀ (by linarith)]
    beta_reduce at hopt
    rw [hcard] at hopt
    linarith
  rw [hcard]
  rw [sub_zero] at hct
  exact add_le_add hct h8
end OracleCount.OneFraction
