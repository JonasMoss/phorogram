module

public import PhiFinite.KinkPeak

/-! # Peaks at the end of a run of short bins

Part A of stage 5 in `oracle/notes/phi-law-finite.md`: (5.4) and (5.5)(ii), for every path. The
larger the path is at t, the more knots of the run are dropped in the exchange. So the gap reaches
up to a constant, and small steps do not cross it.

* `run_key_left`, `run_key_right`: the estimate below the gap.
* `twin_of_run_left`, `twin_of_run_right`: the ends of the short bin next to p are twins. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {i j k m M : ℕ}

/-! ### Tools -/

/-- The last point of P with distance at least h from p, and its right neighbour. -/
theorem cut_left {P : Finset ℕ} {a₀ p : ℕ} {h : ℝ} (hδ : 0 < δ) (ha : a₀ ∈ P) (hp : p ∈ P)
    (hh : 0 < h) (h0 : h ≤ δ * ((p:ℝ) - a₀)) : ∃ a a', Next P a a' ∧ a₀ ≤ a ∧ a' ≤ p ∧
      h ≤ δ * ((p:ℝ) - a) ∧ δ * ((p:ℝ) - a') < h := by
  classical
  have hne : (P.filter fun a : ℕ => h ≤ δ * ((p:ℝ) - a)).Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha, h0⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  obtain ⟨a', h3, h4⟩ := exists_right h1 hp (lt_of_len hδ (hh.trans_le h2))
  refine ⟨_, a', h4, Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ha, h0⟩), h3, h2, ?_⟩
  by_contra! h5
  have h7 : a' ∈ P.filter fun a : ℕ => h ≤ δ * ((p:ℝ) - a) := Finset.mem_filter.2 ⟨h4.2.1, h5⟩
  have h6 := Finset.le_max' _ _ h7
  exact absurd h4.2.2.1 (not_lt.2 h6)

/-- The first point of P with distance at least h from p, and its left neighbour. -/
theorem cut_right {P : Finset ℕ} {a₀ p : ℕ} {h : ℝ} (hδ : 0 < δ) (ha : a₀ ∈ P) (hp : p ∈ P)
    (hh : 0 < h) (h0 : h ≤ δ * ((a₀:ℝ) - p)) : ∃ a' a, Next P a' a ∧ a ≤ a₀ ∧ p ≤ a' ∧
      h ≤ δ * ((a:ℝ) - p) ∧ δ * ((a':ℝ) - p) < h := by
  classical
  have hne : (P.filter fun a : ℕ => h ≤ δ * ((a:ℝ) - p)).Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha, h0⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  obtain ⟨a', h3, h4⟩ := exists_left h1 hp (lt_of_len hδ (hh.trans_le h2))
  refine ⟨a', _, h4, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ha, h0⟩), h3, h2, ?_⟩
  by_contra! h5
  have h7 : a' ∈ P.filter fun a : ℕ => h ≤ δ * ((a:ℝ) - p) := Finset.mem_filter.2 ⟨h4.1, h5⟩
  have h6 := Finset.min'_le _ _ h7
  exact absurd h4.2.2.1 (not_lt.2 h6)

/-- The slope of a chord, if all bins between its ends have a slope near s. -/
theorem chord_near (hδ : 0 < δ) {P : Finset ℕ} {s : ℝ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : x < y) (h : ∀ a b, Next P a b → x ≤ a → b ≤ y →
      |MeshExcess.slope g a b - s| ≤ 3 * (δ * √δ) * ((y:ℝ) - x)) :
    |MeshExcess.slope g x y / √δ - s / √δ| ≤ 3 * (δ * ((y:ℝ) - x)) := by
  have h1 := chord_slope hx hy hxy.le h
  have h2 := len_pos hxy
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have h3 : psum g y - psum g x - s * ((y:ℝ) - x) =
      (MeshExcess.slope g x y - s) * ((y:ℝ) - x) := by unfold MeshExcess.slope; field_simp
  rw [h3, abs_mul, abs_of_pos h2] at h1
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  calc _ ≤ 3 * (δ * √δ) * ((y:ℝ) - x) := le_of_mul_le_mul_right h1 h2
    _ = _ := by ring

theorem slope_real {Y : ℝ} (hδ : 0 < δ) (h : |MeshExcess.slope g i j| ≤ Y * √δ) :
    |MeshExcess.slope g i j / √δ| ≤ Y := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr]

theorem bin_rise {Y : ℝ} (hδ : 0 < δ) (h : i < j) (hs : |MeshExcess.slope g i j| ≤ Y * √δ) :
    √δ * |psum g j - psum g i| ≤ Y * (δ * ((j:ℝ) - i)) := by
  have h1 := len_pos h
  have h2 : √δ * |psum g j - psum g i| = |√δ * (psum g j - psum g i)| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg δ)]
  rw [h2, rise_eq hδ g h, abs_mul, abs_of_pos (mul_pos hδ h1)]
  gcongr; exact slope_real hδ hs

/-- The constant in (5.4). -/
def runK (e Y τ ρ : ℝ) : ℝ :=
  (3*(Y+τ)^2 + 3*Y^2 + τ^2 + (1/(√e/(2*Y)/2) + 1/(ρ/2) + 2*(Y+τ))) / τ

theorem runK_pos {e Y τ ρ : ℝ} (he : 0 < e) (hY : 0 < Y) (hτ : 0 < τ) (hρ : 0 < ρ) :
    0 < runK e Y τ ρ := by
  have := Real.sqrt_pos.2 he
  unfold runK; positivity

/-! ### The estimate below the gap -/

/-- **(5.4), the run on the left.** a₀ is a point of the chain at distance at least D from p. -/
theorem run_key_left {Y τ ρ D : ℝ} (hδ : 0 < δ) (hr1 : √δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (hY : 0 < Y) (hτ : 0 < τ) (hρ : 0 < ρ) (hD : 0 < D) (hDτ : D ≤ τ/32) (hDρ : D ≤ ρ)
    (hb : Site b) (g : ℕ → ℝ) {a₀ i p j t : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hN : ρ ≤ δ * ((j:ℝ) - p))
    (hNY : δ * ((j:ℝ) - p) ≤ Y) (hs : |MeshExcess.slope g i p| ≤ Y * √δ)
    (hs' : |MeshExcess.slope g p j| ≤ Y * √δ)
    (hκ : τ * √δ ≤ MeshExcess.slope g p j - MeshExcess.slope g i p)
    (ha₀ : a₀ ∈ pts (finCost δ e b g) M) (haD : D ≤ δ * ((p:ℝ) - a₀))
    (hrun : ∀ x y, Next (pts (finCost δ e b g) M) x y → a₀ ≤ x → y ≤ p → δ * ((y:ℝ) - x) < τ/32)
    (ht : Even t) (hu : 4 * (δ * |(t:ℝ) - p|) ≤ D) (hyD : √δ * (psum g t - psum g p) ≤ τ*D/64) :
    √δ * (psum g t - psum g p) ≤ runK e Y τ ρ * (0 + √δ + δ * |(t:ℝ) - p|) := by
  have hK := runK_pos he hY hτ hρ
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hse := Real.sqrt_pos.2 he
  rcases le_or_gt (√δ * (psum g t - psum g p)) 0 with hy | hy
  · exact hy.trans (by positivity)
  have hu' : |δ * ((t:ℝ) - p)| = δ * |(t:ℝ) - p| := by rw [abs_mul, abs_of_pos hδ]
  rw [← hu'] at hu ⊢
  obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |δ * ((t:ℝ) - p)|)
  -- the height h, and the point a
  obtain ⟨h, hh⟩ : ∃ h, h = max (2*|δ * ((t:ℝ) - p)|) (32*(√δ * (psum g t - psum g p))/τ) :=
    ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact lt_max_of_lt_right (by positivity)
  have hhu : 2*|δ * ((t:ℝ) - p)| ≤ h := by rw [hh]; exact le_max_left _ _
  have hhD : h ≤ D/2 := by
    rw [hh]; refine max_le (by linarith) ?_
    rw [div_le_iff₀ hτ]; linarith
  obtain ⟨a, a', ha, haa, hap, ha1, ha2⟩ :=
    cut_left hδ ha₀ h1.2.1 hh0 (by linarith : h ≤ δ * ((p:ℝ) - a₀))
  have hm := hrun a a' ha haa hap
  have hm0 := len_pos ha.2.2.1
  have hlt : a < p := ha.2.2.1.trans_le hap
  have hai : a ≤ i := (h1.2.2.2 a ha.1).resolve_right (by omega)
  have hai' : (a:ℝ) ≤ i := Nat.cast_le.2 hai
  -- the exchange
  have D0 : δ * ((p:ℝ) - a) / 2 ≤ δ * ((t:ℝ) - a) := by linarith
  have D1 : √e/(2*Y)/2 * √δ ≤ δ * ((t:ℝ) - a) := by
    have h3 := bin_ge_left hδ he he1 hb g h1 h2 hNY
    have h4 : δ * ((p:ℝ) - i) ≤ δ * ((p:ℝ) - a) := by gcongr
    linarith
  have D2 : ρ/2 ≤ δ * ((j:ℝ) - t) := by linarith
  have ex := exchange hδ he he1 hb g ha hap h1.2.1 le_rfl h1.2.1 le_rfl h2
    (lt_of_len hδ (by linarith : 0 < δ * ((t:ℝ) - a)))
    (lt_of_len hδ (by linarith : 0 < δ * ((j:ℝ) - t))) ht
  have fee := fee_le (L := δ * ((j:ℝ) - a)) (L' := Y+τ) hδ he he1 (by positivity) (half_pos hρ)
    D1 ((mul_le_of_le_one_right (by positivity) hr1).trans D2) (by linarith) (by positivity)
  have L1 : δ * ((t:ℝ) - a) = δ * ((p:ℝ) - a) + δ * ((t:ℝ) - p) := by ring
  have L2 : δ * ((j:ℝ) - t) = δ * ((j:ℝ) - p) + -(δ * ((t:ℝ) - p)) := by ring
  have E1 := rise_eq hδ g hlt
  have E2 := rise_eq hδ g h2.2.2.1
  have E3 : √δ * (psum g t - psum g a) = MeshExcess.slope g a p / √δ * (δ * ((p:ℝ) - a)) +
      √δ * (psum g t - psum g p) := by rw [← E1]; ring
  have E4 : √δ * (psum g j - psum g t) = MeshExcess.slope g p j / √δ * (δ * ((j:ℝ) - p)) +
      -(√δ * (psum g t - psum g p)) := by rw [← E2]; ring
  rw [add_assoc _ (_ + _) (2 * √(e*δ) * _), E1, E2, E3, E4] at ex
  rw [L1, L2] at ex fee
  have near := chord_near (g := g) (s := MeshExcess.slope g i p) hδ ha.1 h1.2.1 hlt
    fun x y h3 h4 h5 => by
      have hxi : x ≤ i := (h1.2.2.2 x h3.1).resolve_right (by have := h3.2.2.1; omega)
      rw [abs_sub_comm]
      refine (bins_slope hδ he he1 hb g h3 h1 hxi).trans ?_
      have : (a:ℝ) ≤ x := Nat.cast_le.2 h4
      gcongr
  have core := run_num hτ hD hDτ hDρ (slope_real hδ hs) (slope_real hδ hs')
    (by rw [← sub_div, le_div_iff₀ hr]; exact hκ) near (by positivity) hm.le
    (by rw [← hh]; exact ha1) (by rw [← hh]; linarith) hu hy hyD hN hNY ex
  rw [runK, div_mul_eq_mul_div, le_div_iff₀ hτ, mul_comm _ τ, zero_add]
  set K₁ := 3*(Y+τ)^2 + 3*Y^2 + τ^2
  set K₂ := 1/(√e/(2*Y)/2) + 1/(ρ/2) + 2*(Y+τ)
  have h3 : 0 ≤ K₁ * √δ := by positivity
  have h4 : 0 ≤ K₂ * |δ * ((t:ℝ) - p)| := by positivity
  linarith

/-- **(5.4), the run on the right.** -/
theorem run_key_right {Y τ ρ D : ℝ} (hδ : 0 < δ) (hr1 : √δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (hY : 0 < Y) (hτ : 0 < τ) (hρ : 0 < ρ) (hD : 0 < D) (hDτ : D ≤ τ/32) (hDρ : D ≤ ρ)
    (hb : Site b) (g : ℕ → ℝ) {a₀ i p j t : ℕ} (h1 : Next (pts (finCost δ e b g) M) i p)
    (h2 : Next (pts (finCost δ e b g) M) p j) (hN : ρ ≤ δ * ((p:ℝ) - i))
    (hNY : δ * ((p:ℝ) - i) ≤ Y) (hs : |MeshExcess.slope g i p| ≤ Y * √δ)
    (hs' : |MeshExcess.slope g p j| ≤ Y * √δ)
    (hκ : τ * √δ ≤ MeshExcess.slope g p j - MeshExcess.slope g i p)
    (ha₀ : a₀ ∈ pts (finCost δ e b g) M) (haD : D ≤ δ * ((a₀:ℝ) - p))
    (hrun : ∀ x y, Next (pts (finCost δ e b g) M) x y → p ≤ x → y ≤ a₀ → δ * ((y:ℝ) - x) < τ/32)
    (ht : Even t) (hu : 4 * (δ * |(t:ℝ) - p|) ≤ D) (hyD : √δ * (psum g t - psum g p) ≤ τ*D/64) :
    √δ * (psum g t - psum g p) ≤ runK e Y τ ρ * (0 + √δ + δ * |(t:ℝ) - p|) := by
  have hK := runK_pos he hY hτ hρ
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hse := Real.sqrt_pos.2 he
  rcases le_or_gt (√δ * (psum g t - psum g p)) 0 with hy | hy
  · exact hy.trans (by positivity)
  have hu' : |-(δ * ((t:ℝ) - p))| = δ * |(t:ℝ) - p| := by rw [abs_neg, abs_mul, abs_of_pos hδ]
  rw [← hu'] at hu ⊢
  obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |-(δ * ((t:ℝ) - p))|)
  obtain ⟨h, hh⟩ : ∃ h, h = max (2*|-(δ * ((t:ℝ) - p))|) (32*(√δ * (psum g t - psum g p))/τ) :=
    ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact lt_max_of_lt_right (by positivity)
  have hhu : 2*|-(δ * ((t:ℝ) - p))| ≤ h := by rw [hh]; exact le_max_left _ _
  have hhD : h ≤ D/2 := by
    rw [hh]; refine max_le (by linarith) ?_
    rw [div_le_iff₀ hτ]; linarith
  obtain ⟨a', a, ha, haa, hap, ha1, ha2⟩ :=
    cut_right hδ ha₀ h1.2.1 hh0 (by linarith : h ≤ δ * ((a₀:ℝ) - p))
  have hm := hrun a' a ha hap haa
  have hm0 := len_pos ha.2.2.1
  have hlt : p < a := hap.trans_lt ha.2.2.1
  have haj : j ≤ a := (h2.2.2.2 a ha.2.1).resolve_left (by omega)
  have haj' : (j:ℝ) ≤ a := Nat.cast_le.2 haj
  -- the exchange
  have D0 : δ * ((a:ℝ) - p) / 2 ≤ δ * ((a:ℝ) - t) := by linarith
  have D1 : √e/(2*Y)/2 * √δ ≤ δ * ((a:ℝ) - t) := by
    have h3 := bin_ge_right hδ he he1 hb g h1 h2 hNY
    have h4 : δ * ((j:ℝ) - p) ≤ δ * ((a:ℝ) - p) := by gcongr
    linarith
  have D2 : ρ/2 ≤ δ * ((t:ℝ) - i) := by linarith
  have ex := exchange hδ he he1 hb g h1 le_rfl h1.2.1 le_rfl h1.2.1 hap ha
    (lt_of_len hδ (by linarith : 0 < δ * ((t:ℝ) - i)))
    (lt_of_len hδ (by linarith : 0 < δ * ((a:ℝ) - t))) ht
  have fee := fee_le (L := δ * ((a:ℝ) - i)) (L' := Y+τ) hδ he he1 (by positivity) (half_pos hρ)
    D1 ((mul_le_of_le_one_right (by positivity) hr1).trans D2) (by linarith) (by positivity)
  have L1 : δ * ((a:ℝ) - t) = δ * ((a:ℝ) - p) + -(δ * ((t:ℝ) - p)) := by ring
  have L2 : δ * ((t:ℝ) - i) = δ * ((p:ℝ) - i) + - -(δ * ((t:ℝ) - p)) := by ring
  have E1 := rise_eq hδ g hlt
  have E2 := rise_eq hδ g h1.2.2.1
  have E3 : √δ * (psum g a - psum g t) = MeshExcess.slope g p a / √δ * (δ * ((a:ℝ) - p)) -
      √δ * (psum g t - psum g p) := by rw [← E1]; ring
  have E4 : √δ * (psum g t - psum g i) = MeshExcess.slope g i p / √δ * (δ * ((p:ℝ) - i)) +
      √δ * (psum g t - psum g p) := by rw [← E2]; ring
  rw [add_assoc _ (_ + _) (2 * √(e*δ) * _), E1, E2, E3, E4] at ex
  rw [L1, L2] at ex fee
  have near := chord_near (g := g) (s := MeshExcess.slope g p j) hδ h1.2.1 ha.2.1 hlt
    fun x y h3 h4 h5 => by
      refine (bins_slope hδ he he1 hb g h2 h3 h4).trans ?_
      have : (y:ℝ) ≤ a := Nat.cast_le.2 h5
      gcongr
  have S1 := slope_real hδ hs
  have S2 := slope_real hδ hs'
  have S3 : τ ≤ MeshExcess.slope g p j / √δ - MeshExcess.slope g i p / √δ := by
    rw [← sub_div, le_div_iff₀ hr]; exact hκ
  -- the mirror image
  have core := run_num (s := -(MeshExcess.slope g p a / √δ))
    (s₀ := -(MeshExcess.slope g p j / √δ)) (s' := -(MeshExcess.slope g i p / √δ))
    (n := δ * ((a:ℝ) - p)) (m := δ * ((a:ℝ) - a')) (N := δ * ((p:ℝ) - i))
    (u := -(δ * ((t:ℝ) - p))) (y := √δ * (psum g t - psum g p))
    (R := e * δ / (δ * ((a:ℝ) - p) + -(δ * ((t:ℝ) - p))) +
      e * δ / (δ * ((p:ℝ) - i) + - -(δ * ((t:ℝ) - p))) + 2 * √(e * δ) * (δ * ((a:ℝ) - i)))
    hτ hD hDτ hDρ (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)
    (by rw [← abs_neg, neg_sub_neg, neg_sub]; exact near) (by positivity) hm.le
    (by rw [← hh]; exact ha1) (by rw [← hh]; linarith) hu hy hyD hN hNY
    (by linear_combination ex)
  rw [runK, div_mul_eq_mul_div, le_div_iff₀ hτ, mul_comm _ τ, zero_add]
  set K₁ := 3*(Y+τ)^2 + 3*Y^2 + τ^2
  set K₂ := 1/(√e/(2*Y)/2) + 1/(ρ/2) + 2*(Y+τ)
  have h3 : 0 ≤ K₁ * √δ := by positivity
  have h4 : 0 ≤ K₂ * |-(δ * ((t:ℝ) - p))| := by positivity
  linarith

/-! ### The twins -/

/-- The constants for the runs. d₁ is the least length of the run. -/
theorem run_const {e Y τ ρ₁ d₁ : ℝ} (he : 0 < e) (hY : 0 < Y) (hτ : 0 < τ) (hρ : 0 < ρ₁)
    (hd : 0 < d₁) : ∃ D θ : ℝ, 0 < D ∧ D ≤ d₁ ∧ D ≤ τ/32 ∧ D ≤ ρ₁ ∧ 0 < θ ∧ θ ≤ 1 ∧ 4*θ ≤ D ∧
      runK e Y τ ρ₁ * (3*θ) ≤ τ*D/64/4 := by
  obtain ⟨D, hD⟩ : ∃ D, D = min d₁ (min (τ/32) ρ₁) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_range (runK_pos he hY hτ hρ)
    (show 0 < τ*D/64 by positivity) (show 0 < D/4 by positivity)
  exact ⟨D, θ, hD0, hD ▸ min_le_left _ _, hD ▸ (min_le_right _ _).trans (min_le_left _ _),
    hD ▸ (min_le_right _ _).trans (min_le_right _ _), h1, h2, by linarith, h4⟩

/-- **(5.4) and (5.5)(ii), the run on the left.** p has a right bin of length at least ρ₁, a kink
of at least τ, and all bins between a and p are shorter than ρ₂, where a is a point of the chain at
distance at least d₁. The left bin of p itself is at most w. ρ₂ does not depend on d₁. -/
theorem twin_of_run_left : ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (a i p j : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((j:ℝ) - p) → δ * ((j:ℝ) - p) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((p:ℝ) - a) → δ * ((p:ℝ) - i) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g i p := by
  intro e Y τ ρ₁ he he1 hY hτ hρ
  refine ⟨τ/32, by positivity, fun d₁ hd₁ => ?_⟩
  obtain ⟨D, θ, hD, hDd, hDτ, hDρ, hθ, hθ1, hθD, hθK⟩ := run_const he hY hτ hρ hd₁
  have hK := runK_pos he hY hτ hρ
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨c, hc⟩ : ∃ c, c = √e/(2*Y) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨runK e Y τ ρ₁*(1/c + 1) + Y, θ/2, τ*D/64/4, θ^2, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  -- a positive kink
  have pos (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (a i p j : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ θ^2) (hb : Site b)
      (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j)
      (hN : ρ₁ ≤ δ * ((j:ℝ) - p)) (hNY : δ * ((j:ℝ) - p) ≤ Y)
      (hs : |MeshExcess.slope g i p| ≤ Y * √δ) (hs' : |MeshExcess.slope g p j| ≤ Y * √δ)
      (hκ : τ * √δ ≤ MeshExcess.slope g p j - MeshExcess.slope g i p)
      (ha : a ∈ pts (finCost δ e b g) M) (had : d₁ ≤ δ * ((p:ℝ) - a))
      (hn : δ * ((p:ℝ) - i) ≤ θ/2) (hrun : ∀ x y, Next (pts (finCost δ e b g) M) x y → a ≤ x →
        y ≤ p → δ * ((y:ℝ) - x) < τ/32) (hcalm : Calm δ (τ*D/64/4) g p) :
      Twin δ (runK e Y τ ρ₁*(1/c + 1) + Y) (θ/2) g i p := by
    have hrθ : √δ ≤ θ := by rw [Real.sqrt_le_left hθ.le]; exact hδ'
    have hn0 := len_pos h1.2.2.1
    have ha0 : 0 ≤ δ * (a:ℝ) := by positivity
    have hdc : √δ ≤ 1/c * (δ * ((p:ℝ) - i)) := by
      have h4 := bin_ge_left hδ he he1 hb g h1 h2 hNY
      rw [← hc] at h4
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0]; linarith
    have hv : √δ * |psum g p - psum g i| ≤ Y * (δ * ((p:ℝ) - i)) :=
      bin_rise hδ h1.2.2.1 hs
    refine ⟨h1.2.2.1, by linarith, hv.trans ?_, fun t ht htw => ?_⟩
    · gcongr
      have : 0 < runK e Y τ ρ₁*(1/c + 1) := by positivity
      linarith
    · have htp : δ * |(t:ℝ) - p| ≤ δ * |(t:ℝ) - i| + δ * ((p:ℝ) - i) := by
        have := abs_sub_le (t:ℝ) i p
        rw [abs_sub_comm (i:ℝ) p, abs_of_pos hn0] at this
        rw [← mul_add]; gcongr
      have h3 := walk_bound (d := 0) hδ hK (by positivity) hθ hθ1 hθK hθ.le hrθ hcalm
        (fun t ht htw hy => run_key_left hδ (hrθ.trans hθ1) he he1 hY hτ hρ hD hDτ hDρ hb g h1 h2 hN
          hNY hs hs' hκ ha (hDd.trans had) hrun ht (by linarith) hy) t ht (by linarith)
      have h4 : √δ * (psum g p - psum g i) ≤ Y * (δ * ((p:ℝ) - i)) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg δ)).trans hv
      have h5 : 0 ≤ Y * (δ * |(t:ℝ) - i|) := by positivity
      have h6 : 0 ≤ runK e Y τ ρ₁ * (1/c) * (δ * |(t:ℝ) - i|) := by positivity
      calc √δ * (psum g t - psum g i) =
            √δ * (psum g t - psum g p) + √δ * (psum g p - psum g i) := by ring
        _ ≤ runK e Y τ ρ₁ * (0 + 1/c * (δ * ((p:ℝ) - i)) +
            (δ * |(t:ℝ) - i| + δ * ((p:ℝ) - i))) + Y * (δ * ((p:ℝ) - i)) :=
          add_le_add (h3.trans (by gcongr)) h4
        _ ≤ _ := by linarith
  intro δ M b g a i p j hδ hδ' hb h1 h2 hN hNY hs hs' hκ ha had hn hrun hcalm
  rcases le_abs.1 hκ with hκ | hκ
  · exact .inl (pos δ M b g a i p j hδ hδ' hb h1 h2 hN hNY hs hs' hκ ha had hn hrun hcalm)
  · refine .inr (pos δ M b _ a i p j hδ hδ' hb ?_ ?_ hN hNY ?_ ?_ ?_ ?_ had hn ?_ hcalm.minus)
    · rwa [fin_minus]
    · rwa [fin_minus]
    · rwa [slope_minus, abs_neg]
    · rwa [slope_minus, abs_neg]
    · rw [slope_minus, slope_minus]; linarith
    · rwa [fin_minus]
    · rwa [fin_minus]

/-- **(5.4) and (5.5)(ii), the run on the right.** -/
theorem twin_of_run_right : ∀ e Y τ ρ₁ : ℝ, 0 < e → e ≤ 1 → 0 < Y → 0 < τ → 0 < ρ₁ →
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ d₁ : ℝ, 0 < d₁ → ∃ K w s δ₀ : ℝ, 0 < K ∧ 0 < w ∧ 0 < s ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j a : ℕ), 0 < δ → δ ≤ δ₀ → Site b →
        Next (pts (finCost δ e b g) M) i p → Next (pts (finCost δ e b g) M) p j →
        ρ₁ ≤ δ * ((p:ℝ) - i) → δ * ((p:ℝ) - i) ≤ Y →
        |MeshExcess.slope g i p| ≤ Y * √δ → |MeshExcess.slope g p j| ≤ Y * √δ →
        τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| →
        a ∈ pts (finCost δ e b g) M → d₁ ≤ δ * ((a:ℝ) - p) → δ * ((j:ℝ) - p) ≤ w →
        (∀ x y, Next (pts (finCost δ e b g) M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ₂) →
        Calm δ s g p → Twins δ K w g p j := by
  intro e Y τ ρ₁ he he1 hY hτ hρ
  refine ⟨τ/32, by positivity, fun d₁ hd₁ => ?_⟩
  obtain ⟨D, θ, hD, hDd, hDτ, hDρ, hθ, hθ1, hθD, hθK⟩ := run_const he hY hτ hρ hd₁
  have hK := runK_pos he hY hτ hρ
  have hse : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨c, hc⟩ : ∃ c, c = √e/(2*Y) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨runK e Y τ ρ₁*(1/c + 1) + Y, θ, τ*D/64/4, θ^2, by positivity, hθ,
    by positivity, by positivity, ?_⟩
  -- a positive kink
  have pos (δ : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j a : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ θ^2) (hb : Site b)
      (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j)
      (hN : ρ₁ ≤ δ * ((p:ℝ) - i)) (hNY : δ * ((p:ℝ) - i) ≤ Y)
      (hs : |MeshExcess.slope g i p| ≤ Y * √δ) (hs' : |MeshExcess.slope g p j| ≤ Y * √δ)
      (hκ : τ * √δ ≤ MeshExcess.slope g p j - MeshExcess.slope g i p)
      (ha : a ∈ pts (finCost δ e b g) M) (had : d₁ ≤ δ * ((a:ℝ) - p))
      (hrun : ∀ x y, Next (pts (finCost δ e b g) M) x y → p ≤ x →
        y ≤ a → δ * ((y:ℝ) - x) < τ/32) (hcalm : Calm δ (τ*D/64/4) g p) :
      Twin δ (runK e Y τ ρ₁*(1/c + 1) + Y) θ g p j := by
    have hrθ : √δ ≤ θ := by rw [Real.sqrt_le_left hθ.le]; exact hδ'
    have hn0 := len_pos h2.2.2.1
    have hi0 : 0 ≤ δ * (i:ℝ) := by positivity
    have hdc : √δ ≤ 1/c * (δ * ((j:ℝ) - p)) := by
      have h4 := bin_ge_right hδ he he1 hb g h1 h2 hNY
      rw [← hc] at h4
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0]; linarith
    have hv : √δ * |psum g j - psum g p| ≤ Y * (δ * ((j:ℝ) - p)) :=
      bin_rise hδ h2.2.2.1 hs'
    refine ⟨h2.2.2.1, by linarith, hv.trans ?_, fun t ht htw => ?_⟩
    · gcongr
      have : 0 < runK e Y τ ρ₁*(1/c + 1) := by positivity
      linarith
    · have h3 := walk_bound (d := 0) hδ hK (by positivity) hθ hθ1 hθK hθ.le hrθ hcalm
        (fun t ht htw hy => run_key_right hδ (hrθ.trans hθ1) he he1 hY hτ hρ hD hDτ hDρ hb g h1 h2
          hN hNY hs hs' hκ ha (hDd.trans had) hrun ht (by linarith) hy) t ht htw
      have h5 : 0 ≤ Y * (δ * ((j:ℝ) - p) + δ * |(t:ℝ) - p|) := by positivity
      have h6 : 0 ≤ runK e Y τ ρ₁ * (1/c) * (δ * |(t:ℝ) - p|) := by positivity
      have h7 : 0 ≤ runK e Y τ ρ₁ * (δ * ((j:ℝ) - p)) := by positivity
      calc _ ≤ runK e Y τ ρ₁ * (0 + 1/c * (δ * ((j:ℝ) - p)) + δ * |(t:ℝ) - p|) :=
            h3.trans (by gcongr)
        _ ≤ _ := by linarith
  intro δ M b g i p j a hδ hδ' hb h1 h2 hN hNY hs hs' hκ ha had _ hrun hcalm
  rcases le_abs.1 hκ with hκ | hκ
  · exact .inl (pos δ M b g i p j a hδ hδ' hb h1 h2 hN hNY hs hs' hκ ha had hrun hcalm)
  · refine .inr (pos δ M b _ i p j a hδ hδ' hb ?_ ?_ hN hNY ?_ ?_ ?_ ?_ had ?_ hcalm.minus)
    · rwa [fin_minus]
    · rwa [fin_minus]
    · rwa [slope_minus, abs_neg]
    · rwa [slope_minus, abs_neg]
    · rw [slope_minus, slope_minus]; linarith
    · rwa [fin_minus]
    · rwa [fin_minus]

end OracleCount.PhiFinite
