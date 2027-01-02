import OneFraction.Near
import OneFraction.Few
import OneFraction.Versus
import OneFraction.LowMean
import Mathlib.Tactic

/-! # Below the critical price a calm sample has a large loss

`gap` is the step for one sample: the best gains in the blocks bound the loss of every nearly best tree
from below. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η l r τ m M : ℝ} {t : CutTree}

theorem cell_bin {e : ℝ × ℝ} (h : e ∈ t.bins l r) : Cell t l r e := by
  induction t generalizing l r with
  | leaf => exact Finset.mem_singleton.1 h
  | node p t u iht ihu =>
    rcases Finset.mem_union.1 h with h | h
    · exact .inr (.inl (iht h))
    · exact .inr (.inr (ihu h))

/-- The loss of an even partition on a calm sample. -/
theorem even_loss {a K : ℝ} (hf : Dens f g) (hK : 0 ≤ K) (hη : 0 < η) (hη2 : η ≤ 1) (hn : 0 < n)
    (hc : AllowedBins.Calm f a M K X) (hτ : 0 < τ) (hs : a*log n/n ≤ η*τ) (ht : t.Balanced η)
    (h : ∀ e ∈ t.bins 0 1, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ) :
    n*ise f X (t.bins 0 1) ≤ n*τ^2*slopeEnergy g + K*((1+4*log (1/η))*(1/(η*τ)) + 1/τ + log n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfree := bins_free hη ht
  have hsτ : a*log n/n ≤ τ := hs.trans (mul_le_of_le_one_left hτ.le hη2)
  obtain ⟨R, h1, -, h3⟩ := hc τ _ _ hτ ⟨hfree, fun e he => hs.trans (h e he).1, hsτ, hfree,
    fun c hc => ⟨c, hc, ⟨le_rfl, le_rfl⟩, .inl rfl⟩⟩
  have h4 := mul_le_mul_of_nonneg_left (ise_le hf hfree h1 fun e he => (h e he).2) hn'.le
  have h5 := variation_le hη hη2 ht
  have h6 := wide_card hfree subset_rfl fun e he => (h e he).1
  rw [← le_div_iff₀ (by positivity)] at h6
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη2)
  have h7 : ((t.bins 0 1).card:ℝ) + variation (t.bins 0 1) + 1/τ + log n ≤
      (1+4*log (1/η))*(1/(η*τ)) + 1/τ + log n := by
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1+4*log (1/η) by linarith)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hK
  unfold noiseOf at h4
  linarith

/-- **A large loss.** Let price ≤ A v, where every cut of a narrow bin gains at least A times its payment
minus B times the bias it removes. -/
theorem gap (s : Score) {a K : ℝ} (hf : Dens f g) (hm0 : 0 < m) (hm : s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hF : Away F η) {price w v A B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : 0 ≤ price)
    (hv : price ≤ A*v) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hτ : 0 < τ) (hτ1 : η*τ ≤ 1)
    (hc : AllowedBins.Calm f a M K X) (ha : 0 < a*log n/n) (hθ : heightError a M ≤ m/2)
    {J k : ℕ} (hk : (1-η)^k ≤ τ) (hw : w ≤ η^J*(η*τ)) (haw : a*log n/n ≤ η^J*(η*τ))
    {E : ℝ → ℝ → ℕ → ℕ → ℝ} (hcut : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → a*log n/n ≤ y-x → y-x ≤ τ →
      Tidy f X (heightError a M) x y → Tidy f X (heightError a M) x (cut F x y) →
      Tidy f X (heightError a M) (cut F x y) y →
      A*E x y (num X (Ico x (cut F x y))) (num X (Ico (cut F x y) y)) -
        B*(n*-change (fun e => bias f e.1 e.2) x (cut F x y) y) ≤ n*change (part s X) x (cut F x y) y)
    {C : Bins} (hb : NearBest s price (fun B => B.card) X (treeMenu (one F) w) C) :
    A*total F τ (fun x y => best F E v J x y (seen F X J x y)) k 0 1 ≤
      B*(n*τ^2*slopeEnergy g) + price*(1/(η*τ)) + 1 + 2*(1+4/m)*(n*ise f X C +
        (n*τ^2*slopeEnergy g + K*((1+4*log (1/η))*(1/(η*τ)) + 1/τ + log n))) := by
  have hη := hF.pos
  have hη2 := hF.lt_one.le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h01 : (0:ℝ) < 1 := one_pos
  obtain ⟨⟨t, ht, htw, rfl⟩, hopt⟩ := hb
  obtain ⟨u, u1, u2, u3, u4⟩ := exists_blocks (l := 0) (r := 1) (τ := τ) (k := k) hF
    (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v) J
    (G := fun x y => best F E v J x y (seen F X J x y)) (fun x y _ hxy _ _ => exists_best X hF E v J hxy) h01
    (by simpa using hτ1) (by simpa using hk)
  have hbt := ht.balanced hF.one
  have hbu := u1.balanced hF.one
  have huw : ∀ e ∈ u.bins 0 1, w ≤ e.2-e.1 := fun e he => hw.trans (u2 e he)
  have hpr := trim_prunes τ u 0 1
  have hbP := hpr.balanced hbu
  have hηs : a*log n/n ≤ η*τ := haw.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hη.le hη2))
  have h1 := hopt _ ⟨u, u1, huw, rfl⟩
  rw [value_part s (bins_free hη hbu) hn hX, value_part s (bins_free hη hbt) hn hX,
    sum_trim (τ := τ) hη hbu h01 (part s X)] at h1
  beta_reduce at h1
  rw [card_trim (τ := τ) hη hbu h01] at h1
  have hcP := trim_card hη hbu h01 hτ (by simpa using hτ1)
  rw [sub_zero] at hcP
  set low := lowSum τ (fun _ _ _ => 1) u 0 1
  have low0 : 0 ≤ low := by
    have h := lowSum_mono (φ := fun _ _ _ => 0*1) (ψ := fun _ _ _ => 1) (τ := τ) (S := one F) (t := u) (l := 0) (r := 1)
      (fun _ _ _ _ _ _ _ _ => by norm_num) hF.one hη u1 h01
    rwa [lowSum_smul, zero_mul] at h
  set L := lowSum τ (change (part s X)) u 0 1
  set P := lowSum τ (fun x c y => E x y (num X (Ico x c)) (num X (Ico c y))) u 0 1
  set b := lowSum τ (fun x c y => -change (fun e => bias f e.1 e.2) x c y) u 0 1
  have h2 : A*P - B*(n*b) ≤ n*L := by
    have h := lowSum_mono (φ := fun x c y => A*E x y (num X (Ico x c)) (num X (Ico c y)) +
        (-B)*(n*-change (fun e => bias f e.1 e.2) x c y)) (ψ := fun x c y => n*change (part s X) x c y)
      (τ := τ) (S := one F) (t := u) (l := 0) (r := 1) (fun x p y a1 a2 a3 d e => by
        have hp : p = F x y := d
        subst hp
        have cell := fun x y (h : Cell u 0 1 (x,y)) => calm_cell hη hc ha hbu (fun e he => haw.trans (u2 e he)) h
        obtain ⟨x0, xy, y1, wxy, T0⟩ := cell _ _ a1
        have := hcut x y x0 xy y1 wxy e T0 (cell _ _ a2).2.2.2.2 (cell _ _ a3).2.2.2.2
        unfold cut at this
        linarith) hF.one hη u1 h01
    rw [lowSum_smul, lowSum_add (φ := fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)))
      (ψ := fun x c y => n*-change (fun e => bias f e.1 e.2) x c y), lowSum_smul] at h
    linarith
  have h3 : b ≤ τ^2*slopeEnergy g := low_bias hf hη hbu h01
  have h4 : P - v*low = total F τ (fun x y => best F E v J x y (seen F X J x y)) k 0 1 := by
    have h5 := lowSum_add (φ := fun x c y => E x y (num X (Ico x c)) (num X (Ico c y))) (ψ := fun _ _ _ => 1) 1 (-v) τ u 0 1
    have e : (fun x c y => 1*E x y (num X (Ico x c)) (num X (Ico c y)) + -v*1) =
        fun x c y => E x y (num X (Ico x c)) (num X (Ico c y)) - v := by funext x c y; ring
    rw [e, u4] at h5
    linarith
  have h5 : ∑ e ∈ t.bins 0 1, part s X e - ∑ e ∈ (trim τ u 0 1).bins 0 1, part s X e ≤
      2*(1+4/m)*(ise f X (t.bins 0 1) + ise f X ((trim τ u 0 1).bins 0 1)) :=
    versus s hf.cont hη hF.one hm0 ht (hpr.uses u1) h01 fun hs e he => by
      obtain ⟨x0, xy, y1, -, T⟩ := calm_cell hη hc ha hbP (fun e he => hηs.trans (u3 e he).1) (cell_bin he)
      have h1 := (abs_le.1 (tidy_height T xy)).1
      have h2 := (avg_range hf.cont (hm hs) (fun x hx => (le_refl (f x)).trans (?_ : f x ≤ sSup (f '' Icc 0 1))) x0 xy y1).1
      · linarith
      · exact le_csSup (isCompact_Icc.image hf.cont).bddAbove ⟨x, hx, rfl⟩
  have h6 := even_loss hf hK hη hη2 hn hc hτ hηs hbP u3
  have h7 := mul_le_mul_of_nonneg_left h5 hn'.le
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hn'.le) hB
  have h9 := mul_le_mul_of_nonneg_left hcP hp
  have h10 := mul_le_mul_of_nonneg_right hv low0
  have h11 : 0 ≤ price*((t.bins 0 1).card:ℝ) := by positivity
  have h12 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2*(1+4/m) by positivity)
  rw [← h4]
  linarith
end OracleCount.OneFraction
