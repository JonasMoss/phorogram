module

public import PhiFinite.MissingWindow
public import PhiFinite.ClusterSum

/-! # All firm windows without a mild knot

Section 9.9 of `oracle/notes/phi-law-finite.md`, on one path: `miss_sum` adds `one_window` over all
windows. The windows of the sum are separated. So a tied cell, a dear bin and a knot with a short
bin occur for at most one window on each side. -/

open MeasureTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ s U Y h γ κ : ℝ} {S : Set ℕ} {N H M m : ℕ} {g : ℕ → ℝ}

theorem dearBin_cost (hδ : 0 < δ) (he : 0 < e) (hY : 0 < Y) {b : ℕ → ℝ} (hb : Site b) {i p : ℕ}
    (hip : i < p) (h1 : κ ≤ Y^3/96) (h2 : κ ≤ ρ*Y^2) (h : DearBin δ ρ Y g i p) :
    κ ≤ finCost δ e b g i p := by
  rcases h with h | ⟨h3, h4⟩
  · have h5 := fin_slope hδ he hb g hip
    have h6 : (Y/2)^3 ≤ (δ * ((p:ℝ) - i))^3 := pow_le_pow_left₀ (by positivity) h.le 3
    have h7 : 0 ≤ (MeshExcess.slope g i p / √δ)^2 * (δ * ((p:ℝ) - i)) :=
      mul_nonneg (sq_nonneg _) (mul_pos hδ (len_pos hip)).le
    have h8 : (Y/2)^3 = Y^3/8 := by ring
    linarith
  · exact h2.trans (steep_cost hδ he hY hb g hip h3 h4)

theorem div_near {a b H : ℕ} (hH : 0 < H) (hab : a ≤ b) (h : a/H = b/H) : b - a < H := by
  have h1 := Nat.div_mul_le_self a H
  have h2 := Nat.lt_div_mul_add (a := b) hH
  rw [← h] at h2
  omega

theorem miss_sum (hδ : 0 < δ) (he : 0 < e) (hs : 0 < s) (hY : 0 < Y) (hN : 0 < N)
    (hH : 0 < H) (hr : δ * (N + 4*H) < ρ/4) (hS : ∀ k ∈ S, Odd k) (hκ : 0 < κ)
    (hκ1 : κ ≤ Y^3/96) (hκ2 : κ ≤ ρ*Y^2) (hM : M = N*m)
    (hF : ∀ c < m, Quiet δ Y (c*N) g → FirmChain δ e ρ s U Y h γ (s/4) S (c*N) N M g)
    (hA : ∀ c c' : ℕ, c < c' → c' < m → Quiet δ Y (c*N) g → Quiet δ Y (c'*N) g →
      ∀ u ∈ Ioo s U, ∀ v ∈ Ioo s U, Firm δ e ρ Y h S (c*N) N M u g →
      Firm δ e ρ Y h S (c'*N) N M v g → ρ/4 ≤ δ * ((c':ℝ)*N - c*N)) :
    ∑ c ∈ Finset.range m, volume (missSet δ e ρ s U Y h S (c*N) N M g) ≤
      ∑ c ∈ Finset.range m, {g | ¬ Quiet δ Y (c*N) g}.indicator (fun _ => ENNReal.ofReal U) g +
      ENNReal.ofReal (2*U/κ * cost δ e S M g) + ENNReal.ofReal (shortKink δ ρ g (chain δ e S M g)) +
      2 * ENNReal.ofReal U *
        ∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ (s/4) g k}.indicator 1 g := by
  classical
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  set P := chain δ e S M g with hPdef
  set b := wall δ e S M g with hbdef
  have hb : Site b := wall_site hδ he hS M g
  set cc := finCost δ e b g with hcc
  set V := fun c => missSet δ e ρ s U Y h S (c*N) N M g with hV
  have hVU (c : ℕ) : volume (V c) ≤ ENNReal.ofReal U := by
    refine (measure_mono (fun u hu => hu.1 : V c ⊆ Ioo s U)).trans ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set A := (Finset.range m).filter fun c => Quiet δ Y (c*N) g ∧ (V c).Nonempty with hAdef
  have memA {c : ℕ} : c ∈ A ↔ c < m ∧ Quiet δ Y (c*N) g ∧ (V c).Nonempty := by
    rw [hAdef, Finset.mem_filter, Finset.mem_range]
  -- the windows in A are separated
  have apart {c c' : ℕ} (hc : c ∈ A) (hc' : c' ∈ A) (h : c < c') : N + 4*H < c'*N - c*N := by
    obtain ⟨h1, h2, u, hu⟩ := memA.1 hc
    obtain ⟨h3, h4, v, hv⟩ := memA.1 hc'
    have h5 := hA c c' h h3 h2 h4 u hu.1 v hv.1 hu.2.1 hv.2.1
    have h6 := lt_of_mul_lt_mul_left (hr.trans_le h5) hδ.le
    have h7 : c*N ≤ c'*N := Nat.mul_le_mul_right N h.le
    have : ((N + 4*H : ℕ):ℝ) < ((c'*N - c*N : ℕ):ℝ) := by
      rw [Nat.cast_sub h7]; push_cast; exact h6
    exact_mod_cast this
  have uniq {c c' : ℕ} (hc : c ∈ A) (hc' : c' ∈ A) (h1 : c*N - c'*N ≤ N + 4*H)
      (h2 : c'*N - c*N ≤ N + 4*H) : c = c' := by
    rcases lt_trichotomy c c' with h | h | h
    · have := apart hc hc' h; omega
    · exact h
    · have := apart hc' hc h; omega
  have inwin {c p : ℕ} (h1 : c*N < p) (h2 : p < c*N + N) : p / N = c :=
    Nat.div_eq_of_lt_le h1.le (by rw [Nat.succ_mul]; exact h2)
  -- the four classes
  set A₁ := A.filter fun c => ∃ i p, Next P i p ∧ c*N < p ∧ p < c*N + N ∧ DearBin δ ρ Y g i p
  set A₂ := A.filter fun c => ∃ p j, Next P p j ∧ c*N < p ∧ p < c*N + N ∧ DearBin δ ρ Y g p j
  set A₃ := A.filter fun c => c*N/H - 1 < M/H ∧ H ≤ c*N ∧ Tied δ e S M H γ (s/4) g (c*N/H - 1)
  set A₄ := A.filter fun c => (c*N+N)/H + 1 < M/H ∧ Tied δ e S M H γ (s/4) g ((c*N+N)/H + 1)
  set T := (Finset.range (M/H)).filter fun k => Tied δ e S M H γ (s/4) g k
  have hdear {i p : ℕ} (h1 : Next P i p) (h2 : DearBin δ ρ Y g i p) : p ∈ dear cc κ M := by
    refine Finset.mem_filter.2 ⟨h1.2.1, by have := h1.2.2.1; omega, ?_⟩
    have h3 : i = prev cc p := next_prev h1
    rw [← h3]
    exact dearBin_cost hδ he hY hb h1.2.2.1 hκ1 hκ2 h2
  have c1 : A₁.card ≤ (dear cc κ M).card := by
    have ex : ∀ c ∈ A₁, ∃ p ∈ dear cc κ M, p / N = c := fun c hc => by
      obtain ⟨-, i, p, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hc
      exact ⟨p, hdear h1 h4, inwin h2 h3⟩
    choose! f hf hf' using ex
    refine Finset.card_le_card_of_injOn f hf fun x hx y hy hxy => ?_
    rw [← hf' x hx, hxy, hf' y hy]
  have c2 : A₂.card ≤ (dear cc κ M).card := by
    have ex : ∀ c ∈ A₂, ∃ p ∈ dear cc κ M, prev cc p / N = c := fun c hc => by
      obtain ⟨-, p, j, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hc
      have h5 : p = prev cc j := next_prev h1
      exact ⟨j, hdear h1 h4, h5 ▸ inwin h2 h3⟩
    choose! f hf hf' using ex
    refine Finset.card_le_card_of_injOn f hf fun x hx y hy hxy => ?_
    rw [← hf' x hx, hxy, hf' y hy]
  have c3 : A₃.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun c => c*N/H - 1) (fun c hc => ?_)
      fun x hx y hy hxy => ?_
    · obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h3⟩
    · obtain ⟨hx1, -, h2, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy1, -, h2', -⟩ := Finset.mem_filter.1 hy
      have a1 := (Nat.one_le_div_iff hH).2 h2
      have a2 := (Nat.one_le_div_iff hH).2 h2'
      dsimp only at hxy
      have a3 : x*N/H = y*N/H := by omega
      rcases le_total (x*N) (y*N) with h | h
      · have := div_near hH h a3; exact uniq hx1 hy1 (by omega) (by omega)
      · have := div_near hH h a3.symm; exact uniq hx1 hy1 (by omega) (by omega)
  have c4 : A₄.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun c => (c*N+N)/H + 1) (fun c hc => ?_)
      fun x hx y hy hxy => ?_
    · obtain ⟨-, h1, h3⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h3⟩
    · have hx1 := (Finset.mem_filter.1 hx).1
      have hy1 := (Finset.mem_filter.1 hy).1
      dsimp only at hxy
      have a3 : (x*N+N)/H = (y*N+N)/H := by omega
      rcases le_total (x*N) (y*N) with h | h
      · have := div_near hH (Nat.add_le_add_right h N) a3; exact uniq hx1 hy1 (by omega) (by omega)
      · have := div_near hH (Nat.add_le_add_right h N) a3.symm
        exact uniq hx1 hy1 (by omega) (by omega)
  -- the short kinks
  have c5 : ∑ c ∈ A, nearShort δ ρ g P (c*N) N H ≤ shortKink δ ρ g P := by
    simp only [nearShort, shortKink, kinkSum_knots]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => by positivity
      obtain ⟨c, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨h1, h2, h3, -⟩ := mem_knots.1 hx
      exact mem_knots.2 ⟨h1, h2, h3⟩
    · intro c hc c' hc' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨-, -, -, h1, h2⟩ := mem_knots.1 hx
      obtain ⟨-, -, -, h3, h4⟩ := mem_knots.1 hx'
      exact hne (uniq hc hc' (by omega) (by omega))
  have near0 (c : ℕ) : 0 ≤ nearShort δ ρ g P (c*N) N H := by
    unfold nearShort kinkSum; exact Finset.sum_nonneg fun x _ => by positivity
  -- one window of A
  have one : ∀ c ∈ A, volume (V c) ≤ ((if c ∈ A₁ then ENNReal.ofReal U else 0) +
      (if c ∈ A₂ then ENNReal.ofReal U else 0) + (if c ∈ A₃ then ENNReal.ofReal U else 0) +
      (if c ∈ A₄ then ENNReal.ofReal U else 0)) +
      ENNReal.ofReal (nearShort δ ρ g P (c*N) N H) := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := memA.1 hc
    have hcM : c*N + N ≤ M := by
      rw [hM, ← Nat.succ_mul, mul_comm N m]; exact Nat.mul_le_mul_right N h1
    rcases one_window hδ hs hN hH hr hcM (hF c h1 h2) with h | h | h | h | h | h
    · exact absurd h h3.ne_empty
    · rw [ite_eq_left (show c ∈ A₁ from Finset.mem_filter.2 ⟨hc, h⟩)]
      refine (hVU c).trans ?_
      rw [add_assoc, add_assoc, add_assoc]; exact le_self_add
    · rw [ite_eq_left (show c ∈ A₂ from Finset.mem_filter.2 ⟨hc, h⟩)]
      refine (hVU c).trans ?_
      rw [add_assoc, add_assoc, add_assoc]; exact le_self_add.trans le_add_self
    · rw [ite_eq_left (show c ∈ A₃ from Finset.mem_filter.2 ⟨hc, h⟩)]
      refine (hVU c).trans ?_
      rw [add_assoc, add_assoc]; exact le_self_add.trans le_add_self
    · rw [ite_eq_left (show c ∈ A₄ from Finset.mem_filter.2 ⟨hc, h⟩)]
      refine (hVU c).trans ?_
      rw [add_assoc]; exact le_self_add.trans le_add_self
    · exact h.trans le_add_self
  have cnt {B : Finset ℕ} (hB : B ⊆ A) : ∑ c ∈ A, (if c ∈ B then ENNReal.ofReal U else 0) =
      B.card * ENNReal.ofReal U := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hB, Finset.sum_const, nsmul_eq_mul]
  have sumA := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, cnt (Finset.filter_subset _ _), cnt (Finset.filter_subset _ _),
    cnt (Finset.filter_subset _ _), cnt (Finset.filter_subset _ _),
    ← ENNReal.ofReal_sum_of_nonneg fun c _ => near0 c] at sumA
  -- all windows
  have all : ∑ c ∈ Finset.range m, volume (V c) ≤ ∑ c ∈ Finset.range m,
      {g | ¬ Quiet δ Y (c*N) g}.indicator (fun _ => ENNReal.ofReal U) g +
        ∑ c ∈ A, volume (V c) := by
    rw [hAdef, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases h1 : Quiet δ Y (c*N) g
    · rcases (V c).eq_empty_or_nonempty with h2 | h2
      · rw [h2, measure_empty]; exact zero_le
      · rw [ite_eq_left ⟨h1, h2⟩]; exact le_add_self
    · rw [Set.indicator_of_mem (show g ∈ {g | ¬ Quiet δ Y (c*N) g} from h1)]
      exact (hVU c).trans le_self_add
  -- the counts
  have hnn (i j : ℕ) (h : i < j) : 0 ≤ cc i j := finCost_nonneg hδ he (hb.1 j) g h
  have d1 : ((dear cc κ M).card : ℝ) ≤ cost δ e S M g / κ := by
    rw [le_div_iff₀ hκ]; exact dear_card hκ.le fun i j h _ => hnn i j h
  have d2 : (A₁.card : ℝ≥0∞) * ENNReal.ofReal U + A₂.card * ENNReal.ofReal U ≤
      ENNReal.ofReal (2*U/κ * cost δ e S M g) := by
    rcases le_total U 0 with hU | hU
    · rw [ENNReal.ofReal_of_nonpos hU]; simp
    rw [← add_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have x1 : (A₁.card : ℝ) ≤ (dear cc κ M).card := by exact_mod_cast c1
    have x2 : (A₂.card : ℝ) ≤ (dear cc κ M).card := by exact_mod_cast c2
    calc _ ≤ (cost δ e S M g / κ + cost δ e S M g / κ) * U := by gcongr <;> linarith
      _ = _ := by ring
  have d3 : ∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ (s/4) g k}.indicator
      (1 : (ℕ → ℝ) → ℝ≥0∞) g = T.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : Tied δ e S M H γ (s/4) g k
    · rw [Set.indicator_of_mem (show g ∈ {g | Tied δ e S M H γ (s/4) g k} from h1), ite_eq_left h1]
      simp
    · rw [Set.indicator_of_notMem (show g ∉ {g | Tied δ e S M H γ (s/4) g k} from h1),
        ite_eq_right h1]
      simp
  have d4 : (A₃.card : ℝ≥0∞) * ENNReal.ofReal U + A₄.card * ENNReal.ofReal U ≤
      2 * ENNReal.ofReal U * T.card := by
    have x1 : (A₃.card : ℝ≥0∞) ≤ T.card := by exact_mod_cast c3
    have x2 : (A₄.card : ℝ≥0∞) ≤ T.card := by exact_mod_cast c4
    calc _ ≤ (T.card : ℝ≥0∞) * ENNReal.ofReal U + T.card * ENNReal.ofReal U := by gcongr
      _ = _ := by ring
  rw [d3]
  refine all.trans ?_
  calc _ ≤ ∑ c ∈ Finset.range m, {g | ¬ Quiet δ Y (c*N) g}.indicator
        (fun _ => ENNReal.ofReal U) g + ((A₁.card * ENNReal.ofReal U + A₂.card * ENNReal.ofReal U +
          (A₃.card * ENNReal.ofReal U + A₄.card * ENNReal.ofReal U)) +
          ENNReal.ofReal (shortKink δ ρ g P)) := by
        refine add_le_add le_rfl (sumA.trans (add_le_add (le_of_eq (add_assoc _ _ _)) ?_))
        exact ENNReal.ofReal_le_ofReal c5
    _ ≤ ∑ c ∈ Finset.range m, {g | ¬ Quiet δ Y (c*N) g}.indicator
        (fun _ => ENNReal.ofReal U) g + ((ENNReal.ofReal (2*U/κ * cost δ e S M g) +
          2 * ENNReal.ofReal U * T.card) + ENNReal.ofReal (shortKink δ ρ g P)) := by gcongr
    _ = _ := by ring

end OracleCount.PhiFinite
