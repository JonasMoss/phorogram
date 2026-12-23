module

public import PhiFinite.FirmMain
public import PhiFinite.CellsKink
public import PhiFinite.CorollaryCases

/-! # One firm window without a mild knot

Section 9.9 of `oracle/notes/phi-law-finite.md`, on one path.

* `cells_jump`: the difference of two mean slopes is at most the sum of the kinks between them.
* `one_window`: if a window is firm at some u although the optimal chain has no mild knot there,
  then the chain has a knot in the window with a dear bin, or one of two cells next to the window
  is tied, or the size of the set of these u is at most the sum of the kinks near the window at
  knots with a short bin. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path Slp cellSlope same_bin)
variable {δ e ρ Y : ℝ} {g : ℕ → ℝ} {π P : Finset ℕ} {m H : ℕ}

theorem kinkSum_sub {Q Q' : ℕ → ℕ → ℕ → Prop}
    (h : ∀ i p j, Next P i p → Next P p j → Q i p j → Q' i p j) :
    kinkSum δ g P Q ≤ kinkSum δ g P Q' := by
  classical
  rw [kinkSum_knots, kinkSum_knots]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => by positivity
  obtain ⟨h1, h2, h3⟩ := mem_knots.1 hx
  exact mem_knots.2 ⟨h1, h2, h _ _ _ h1 h2 h3⟩

/-- The jumps of the slope between two cells. -/
theorem jumps_near (hδ : 0 < δ) (g : ℕ → ℝ) (h : Part π m) {A B : ℕ} (hB : B < m) :
    ∑ x ∈ Finset.Ico A B, |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| ≤
      kinkSum δ g π fun _ p _ => A < p ∧ p ≤ B := by
  classical
  obtain ⟨h0, hm, hle⟩ := h
  have h1 : ∑ x ∈ (Finset.Ico A B).filter (fun x => x+1 ∈ π),
      |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| = ∑ x ∈ Finset.Ico A B,
        |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
    have h2 : x+1 ∉ π := fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)
    have h3 := same_bin (π := π) (x := x) (y := x+1) (by omega) fun k hk h => by
      rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · exact absurd hk (h' ▸ h2)
      · exact h'
    rw [Slp, Slp, h3.1, h3.2, sub_self, abs_zero]
  rw [← h1, kinkSum_knots]
  have hex : ∀ x ∈ (Finset.Ico A B).filter (fun x => x+1 ∈ π), ∃ y ∈ knots π fun _ p _ =>
      A < p ∧ p ≤ B, y.2.1 = x+1 ∧ |MeshExcess.slope g y.2.1 y.2.2 - MeshExcess.slope g y.1 y.2.1| /
        √δ = |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| := fun x hx => by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    rw [Finset.mem_Ico] at h2
    obtain ⟨i, -, hi⟩ := exists_left h3 h0 (by omega)
    obtain ⟨j, -, hj⟩ := exists_right h3 hm (by omega)
    have a1 := hi.2.2.1
    refine ⟨(i, x+1, j), mem_knots.2 ⟨hi, hj, by dsimp only; omega, by dsimp only; omega⟩, rfl, ?_⟩
    dsimp only
    rw [hj.slope_at hδ le_rfl hj.2.2.1, hi.slope_at hδ (by omega) (by omega), ← sub_div, abs_div,
      abs_of_pos (Real.sqrt_pos.2 hδ)]
  choose! F hF hF1 hF2 using hex
  rw [← Finset.sum_congr rfl hF2]
  rw [← Finset.sum_image (f := fun y : ℕ × ℕ × ℕ =>
    |MeshExcess.slope g y.2.1 y.2.2 - MeshExcess.slope g y.1 y.2.1| / √δ) (g := F)
    fun x hx y hy hxy => by
      have h2 := hF1 x hx
      rw [hxy, hF1 y hy] at h2
      omega]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => by positivity
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact hF x hx

/-- Two mean slopes, from the cells y and z on. -/
theorem cells_jump (hδ : 0 < δ) (g : ℕ → ℝ) (hH : 0 < H) (h : Part π m) {y z : ℕ} (hyz : y + H ≤ z)
    (hz : z + H ≤ m) :
    cellSlope δ (path δ g) π z H / (H*δ) - cellSlope δ (path δ g) π y H / (H*δ) ≤
      kinkSum δ g π fun _ p _ => y < p ∧ p < z + H := by
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have h0 : 0 < H*δ := by positivity
  set s := Slp δ (path δ g) π
  set J := fun a b => ∑ x ∈ Finset.Ico a b, |s (x+1) - s x|
  have hJ {a b : ℕ} (hab : a ≤ b) : |s b - s a| ≤ J a b := by
    rw [← Finset.sum_Ico_sub s hab]
    exact Finset.abs_sum_le_sum_abs _ _
  have mono {a b c d : ℕ} (h1 : a ≤ c) (h2 : d ≤ b) : J c d ≤ J a b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun _ _ _ => abs_nonneg _
  have b1 : cellSlope δ (path δ g) π z H / (H*δ) ≤ s z + J z (z+H-1) := by
    rw [div_le_iff₀ h0]
    calc cellSlope δ (path δ g) π z H ≤ ∑ _x ∈ Finset.Ico z (z+H), δ * (s z + J z (z+H-1)) := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ hδ.le
          rw [Finset.mem_Ico] at hx
          have h1 := (le_abs_self _).trans (hJ hx.1)
          have h2 : J z x ≤ J z (z+H-1) := mono le_rfl (by omega)
          linarith
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring
  have b2 : s z - J y z ≤ cellSlope δ (path δ g) π y H / (H*δ) := by
    rw [le_div_iff₀ h0]
    calc _ = ∑ _x ∈ Finset.Ico y (y+H), δ * (s z - J y z) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring
      _ ≤ cellSlope δ (path δ g) π y H := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ hδ.le
          rw [Finset.mem_Ico] at hx
          have h1 := (le_abs_self _).trans (hJ (show x ≤ z by omega))
          have h2 : J x z ≤ J y z := mono hx.1 le_rfl
          linarith
  have b3 : J y z + J z (z+H-1) = J y (z+H-1) :=
    Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have b4 := jumps_near hδ g h (A := y) (B := z+H-1) (by omega)
  have b5 : kinkSum δ g π (fun _ p _ => y < p ∧ p ≤ z+H-1) ≤
      kinkSum δ g π fun _ p _ => y < p ∧ p < z + H :=
    kinkSum_sub fun _ p _ _ _ h => ⟨h.1, by omega⟩
  linarith

/-! ### One window -/

/-- The set of the u at which the window is firm although P has no mild knot there. -/
def missSet (δ e ρ s U Y h : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : Set ℝ :=
  {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S a N M u g ∧
    ¬ ∃ i p j, Mild δ ρ Y (chain δ e S M g) a N g i p j}

/-- The bin (i, p) is long, or steep and not short. -/
def DearBin (δ ρ Y : ℝ) (g : ℕ → ℝ) (i p : ℕ) : Prop :=
  Y/2 < δ * ((p:ℝ) - i) ∨ ρ ≤ δ * ((p:ℝ) - i) ∧ Y * √δ < |MeshExcess.slope g i p|

/-- The kinks near the window at knots with a short bin. -/
def nearShort (δ ρ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (a N H : ℕ) : ℝ :=
  kinkSum δ g P fun i p j => (δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ) ∧
    a < p + 2*H ∧ p < a + N + 2*H

/-- A knot at a distance less than ρ from another knot has a short bin. -/
theorem short_near {i p j q : ℕ} (hδ : 0 < δ) (h1 : Next P i p) (h2 : Next P p j) (hq : q ∈ P)
    (hpq : p ≠ q) (h3 : δ * |(p:ℝ) - q| < ρ) : δ * ((p:ℝ) - i) < ρ ∨ δ * ((j:ℝ) - p) < ρ := by
  rcases lt_or_gt_of_ne hpq with h | h
  · refine .inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) h3)
    have h4 : (j:ℝ) ≤ q := by exact_mod_cast (h2.2.2.2 q hq).resolve_left (by omega)
    rw [abs_sub_comm]
    exact (by linarith : _ ≤ (q:ℝ) - p).trans (le_abs_self _)
  · refine .inl (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) h3)
    have h4 : (q:ℝ) ≤ i := by exact_mod_cast (h1.2.2.2 q hq).resolve_right (by omega)
    exact (by linarith : _ ≤ (p:ℝ) - q).trans (le_abs_self _)

theorem one_window {s U h γ : ℝ} {S : Set ℕ} {a N M : ℕ} (hδ : 0 < δ) (hs : 0 < s) (hN : 0 < N)
    (hH : 0 < H) (hr : δ * (N + 4*H) < ρ/4) (haM : a + N ≤ M)
    (hF : FirmChain δ e ρ s U Y h γ (s/4) S a N M g) :
    missSet δ e ρ s U Y h S a N M g = ∅ ∨
    (∃ i p, Next (chain δ e S M g) i p ∧ a < p ∧ p < a + N ∧ DearBin δ ρ Y g i p) ∨
    (∃ p j, Next (chain δ e S M g) p j ∧ a < p ∧ p < a + N ∧ DearBin δ ρ Y g p j) ∨
    (a/H - 1 < M/H ∧ H ≤ a ∧ Tied δ e S M H γ (s/4) g (a/H - 1)) ∨
    ((a+N)/H + 1 < M/H ∧ Tied δ e S M H γ (s/4) g ((a+N)/H + 1)) ∨
    volume (missSet δ e ρ s U Y h S a N M g) ≤
      ENNReal.ofReal (nearShort δ ρ g (chain δ e S M g) a N H) := by
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have hrs := Real.sqrt_pos.2 hδ
  set P := chain δ e S M g with hPdef
  have hP : Part P M := chain_part δ e S (by omega) g
  rcases (missSet δ e ρ s U Y h S a N M g).eq_empty_or_nonempty with h0 | ⟨u, hu, hfu, hno⟩
  · exact .inl h0
  refine .inr ?_
  obtain ⟨⟨p₀, hp₀, p1, p2⟩, hQ⟩ := hF ⟨u, hu, hfu⟩
  -- the neighbours of the knot
  obtain ⟨i₀, -, n1⟩ := exists_left hp₀ hP.1 (by omega)
  obtain ⟨j₀, -, n2⟩ := exists_right hp₀ hP.2.1 (by omega)
  by_cases d1 : ∃ i p, Next P i p ∧ a < p ∧ p < a + N ∧ DearBin δ ρ Y g i p
  · exact .inl d1
  by_cases d2 : ∃ p j, Next P p j ∧ a < p ∧ p < a + N ∧ DearBin δ ρ Y g p j
  · exact .inr (.inl d2)
  refine .inr (.inr ?_)
  have e1 : ∀ i p, Next P i p → a < p → p < a + N → ¬ DearBin δ ρ Y g i p :=
    fun i p h1 h2 h3 h4 => d1 ⟨i, p, h1, h2, h3, h4⟩
  have e2 : ∀ p j, Next P p j → a < p → p < a + N → ¬ DearBin δ ρ Y g p j :=
    fun p j h1 h2 h3 h4 => d2 ⟨p, j, h1, h2, h3, h4⟩
  have hlen : ∀ i p j, Next P i p → Next P p j → a < p → p < a + N → δ * ((j:ℝ) - i) ≤ Y := by
    intro i p j h1 h2 h3 h4
    have k1 := not_lt.1 fun h => e1 i p h1 h3 h4 (.inl h)
    have k2 := not_lt.1 fun h => e2 p j h2 h3 h4 (.inl h)
    have : δ * ((j:ℝ) - i) = δ * ((p:ℝ) - i) + δ * ((j:ℝ) - p) := by ring
    linarith
  obtain ⟨Q, q1, q2, q3, i, p, j, q4, q5, q6, q7, q8, q9, q10⟩ := hQ hlen
  -- the two cells
  have m1 := Nat.div_mul_le_self a H
  have m2 := Nat.lt_div_mul_add (a := a) hH
  have m3 := Nat.div_mul_le_self (a+N) H
  have m4 := Nat.lt_div_mul_add (a := a+N) hH
  have far {x y : ℕ} (h : ρ/4 ≤ δ * ((y:ℝ) - x)) : x + N + 4*H < y := by
    have h1 := lt_of_mul_lt_mul_left (hr.trans_le h) hδ.le
    have : ((x + N + 4*H : ℕ):ℝ) < y := by push_cast; linarith
    exact_mod_cast this
  have f1 := far q8
  have f2 := far q9
  have f3 := q1.2.2 j q5.2.1
  have ha1 : 1 ≤ a/H := (Nat.one_le_div_iff hH).2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha1
  obtain ⟨l, hl⟩ : ∃ l, l = (a+N)/H + 1 := ⟨_, rfl⟩
  have m5 : (k+1)*H = k*H + H := by ring
  have m6 : l*H = (a+N)/H*H + H := by rw [hl]; ring
  rw [hk] at m1 m2
  have hkM : k < M/H := (Nat.le_div_iff_mul_le hH).2 (by rw [Nat.succ_mul]; omega)
  have hlM : l < M/H := (Nat.le_div_iff_mul_le hH).2 (by rw [Nat.succ_mul]; omega)
  rw [hk, Nat.add_sub_cancel, ← hl]
  by_cases t1 : Tied δ e S M H γ (s/4) g k
  · exact .inl ⟨hkM, by omega, t1⟩
  by_cases t2 : Tied δ e S M H γ (s/4) g l
  · exact .inr (.inl ⟨hlM, t2⟩)
  refine .inr (.inr ?_)
  -- the slopes of both chains agree on the two cells
  have hHδ : 0 < H*δ := by positivity
  have untie : ∀ x, ¬ Tied δ e S M H γ (s/4) g x →
      |cellSlope δ (path δ g) Q (x*H) H / (H*δ) - cellSlope δ (path δ g) P (x*H) H / (H*δ)| ≤
        s/4 := by
    intro x hx
    rw [← sub_div, abs_div, abs_of_pos hHδ, div_le_iff₀ hHδ]
    by_contra hc
    exact hx ⟨Q, q1, q2, q3, not_le.1 hc⟩
  have v1 := abs_le.1 (untie k t1)
  have v2 := abs_le.1 (untie l t2)
  have w1 := q4.cell (g := g) (y := k*H) hδ hH (by omega) (by omega)
  have w2 := q5.cell (g := g) (y := l*H) hδ hH (by omega) (by omega)
  rw [w1] at v1
  rw [w2] at v2
  have hkQ : kink δ g i p j = MeshExcess.slope g p j / √δ - MeshExcess.slope g i p / √δ := by
    rw [kink, sub_div]
  -- a bound for all u at which the window is firm
  have bound : ∀ v ∈ Ioo s U, Firm δ e ρ Y h S a N M v g → v ≤ 3*(s/4) +
      (cellSlope δ (path δ g) P (l*H) H / (H*δ) - cellSlope δ (path δ g) P (k*H) H / (H*δ)) := by
    intro v hv hf
    have := q10 v hv hf
    rw [hkQ] at this
    linarith [v1.2, v2.1]
  have short : δ * ((p₀:ℝ) - i₀) < ρ ∨ δ * ((j₀:ℝ) - p₀) < ρ := by
    by_contra hc
    push Not at hc
    refine hno ⟨i₀, p₀, j₀, n1, n2, p1, p2, hc.1, hc.2, hlen _ _ _ n1 n2 p1 p2,
      not_lt.1 fun h => e1 _ _ n1 p1 p2 (.inr ⟨hc.1, h⟩),
      not_lt.1 fun h => e2 _ _ n2 p1 p2 (.inr ⟨hc.2, h⟩), ?_⟩
    have g0 : 0 < δ*(N+4*H) := by positivity
    have g1 := far (show ρ/4 ≤ δ * ((p₀:ℝ) - i₀) by linarith [hc.1])
    have g2 := far (show ρ/4 ≤ δ * ((j₀:ℝ) - p₀) by linarith [hc.2])
    have b := bound u hu hfu
    rw [n1.cell (g := g) (y := k*H) hδ hH (by omega) (by omega),
      n2.cell (g := g) (y := l*H) hδ hH (by omega) (by omega)] at b
    rw [kink, sub_div]
    linarith [hu.1]
  have near : kinkSum δ g P (fun _ q _ => k*H < q ∧ q < l*H + H) ≤ nearShort δ ρ g P a N H := by
    refine kinkSum_sub fun i' q j' h1 h2 h3 => ⟨?_, by omega, by omega⟩
    rcases eq_or_ne q p₀ with rfl | hne
    · rw [h1.left_eq n1, h2.right_eq n2]; exact short
    · refine short_near hδ h1 h2 hp₀ hne ?_
      have x1 : q < p₀ + N + 4*H := by omega
      have x2 : p₀ < q + N + 4*H := by omega
      have x1' : (q:ℝ) < p₀ + N + 4*H := by exact_mod_cast x1
      have x2' : (p₀:ℝ) < q + N + 4*H := by exact_mod_cast x2
      have x3 : |(q:ℝ) - p₀| ≤ N + 4*H := abs_le.2 ⟨by linarith, by linarith⟩
      have x4 := mul_le_mul_of_nonneg_left x3 hδ.le
      linarith [(show 0 < δ*(N+4*H) by positivity)]
  have jump := (cells_jump hδ g hH hP (y := k*H) (z := l*H) (by omega) (by omega)).trans near
  have sub : missSet δ e ρ s U Y h S a N M g ⊆ Ioc s (s + nearShort δ ρ g P a N H) := by
    rintro v ⟨hv, hf, -⟩
    have := bound v hv hf
    exact ⟨hv.1, by linarith⟩
  refine (measure_mono sub).trans (le_of_eq ?_)
  rw [Real.volume_Ioc, add_sub_cancel_left]

end OracleCount.PhiFinite
