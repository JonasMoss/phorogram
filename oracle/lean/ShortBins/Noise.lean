import ShortBins.Counts
import ShortBins.Steps
import ClosePair.Mean
import Mathlib.Tactic

/-! # What short bins can earn

Let Λ = 4/(n² w). On a calm sample a short bin adds at most about Λ to the squared error, and two
neighbours together also at most about Λ, up to a charge for observations with two others very
close by (`short_noise`). The mean charge is small (`crowded_mean`). -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk ClosePair

variable {n : ℕ} {f g : ℝ → ℝ} {w v β F ε a b r : ℝ} {t₀ : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-! ### Observations with two others close by -/

/-- The number of ordered pairs of other observations within distance s of observation i. -/
def partners (s : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, ∑ m ∈ (univ.erase i).erase j, near s (X i - X j) * near s (X i - X m)

theorem partners_nonneg (s : ℝ) (X : Fin n → ℝ) (i : Fin n) : 0 ≤ partners s X i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (near_nonneg _ _) (near_nonneg _ _)

theorem one_le_partners {s : ℝ} (h : b - a ≤ s) (h3 : 3 ≤ pts X a b) {i : Fin n}
    (hi : i ∈ inside X a b) : 1 ≤ partners s X i := by
  have h1 : 2 ≤ #((inside X a b).erase i) := by rw [card_erase_of_mem hi]; unfold pts at h3; omega
  obtain ⟨j, hj, m, hm, hjm⟩ := one_lt_card.mp h1
  have hn {k : Fin n} (hk : k ∈ (inside X a b).erase i) : near s (X i - X k) = 1 := by
    rw [near, ite_eq_left ((inside_dist hi (mem_of_mem_erase hk)).trans_le h)]
  have h2 : near s (X i - X j) * near s (X i - X m) = 1 := by rw [hn hj, hn hm, one_mul]
  rw [← h2]
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ m ∈ (univ.erase i).erase j,
    near s (X i - X j) * near s (X i - X m)) (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (near_nonneg _ _) (near_nonneg _ _)) (mem_erase.mpr ⟨ne_of_mem_erase hj, mem_univ j⟩))
  exact single_le_sum (f := fun m => near s (X i - X j) * near s (X i - X m))
    (fun _ _ => mul_nonneg (near_nonneg _ _) (near_nonneg _ _))
    (mem_erase.mpr ⟨hjm.symm, mem_erase.mpr ⟨ne_of_mem_erase hm, mem_univ m⟩⟩)

/-- The charge of a bin. -/
def charge (s : ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := ∑ i ∈ inside X e.1 e.2, partners s X i

theorem charge_nonneg (s : ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : 0 ≤ charge s X e :=
  sum_nonneg fun _ _ => partners_nonneg _ _ _

theorem pts_le_charge {s a' b' : ℝ} (h : b' - a' ≤ s) (h3 : 3 ≤ pts X a' b') (h1 : a' ≤ a) (h2 : b ≤ b') :
    (pts X a b : ℝ) ≤ charge s X (a, b) := by
  have := card_nsmul_le_sum (inside X a b) (partners s X) 1 fun i hi =>
    one_le_partners h h3 (by
      simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi ⊢
      exact ⟨by linarith, by linarith⟩)
  rwa [nsmul_eq_mul, mul_one] at this

theorem inside_split (h1 : a ≤ r) (h2 : r ≤ b) :
    inside X a b = inside X a r ∪ inside X r b ∧ Disjoint (inside X a r) (inside X r b) := by
  constructor
  · ext i
    simp only [inside, Finset.mem_union, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      rcases lt_or_ge (X i) r with h | h
      · exact .inl ⟨h3, h⟩
      · exact .inr ⟨h, h4⟩
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact ⟨h3, by linarith⟩
      · exact ⟨by linarith, h4⟩
  · rw [Finset.disjoint_left]
    simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
    intro i h3 h4; linarith [h3.2, h4.1]

theorem pts_split (h1 : a ≤ r) (h2 : r ≤ b) : pts X a b = pts X a r + pts X r b := by
  obtain ⟨h3, h4⟩ := inside_split (X := X) h1 h2
  rw [pts, h3, card_union_of_disjoint h4]; rfl

theorem Chain.charge_le (h : Chain w a b l) (hw : 0 ≤ w) (s : ℝ) :
    total (charge s X) l ≤ ∑ i, partners s X i := by
  have : total (charge s X) l = charge s X (a, b) := by
    induction h with
    | nil a => simp [charge, inside]
    | @cons a r b l h t ih =>
      obtain ⟨h3, h4⟩ := inside_split (X := X) (show a ≤ r by linarith) (t.le hw)
      rw [total_cons, ih]
      simp only [charge]
      rw [h3, sum_union h4]
  rw [this]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => partners_nonneg _ _ _

theorem crowded_mean (hD : Dens f g) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun X : Fin n → ℝ => ∑ i, partners s X i) (sampleLaw f n) ∧
      ∫ X, ∑ i, partners s X i ∂sampleLaw f n ≤ n*(n*(n*(F*(2*s)*(F*(2*s))))) := by
  have := hD.prob
  exact sum_int' _ (by positivity) fun i _ => sum_int' _ (by positivity) fun j hj =>
    sum_int' _ (by positivity) fun m hm => two_terms (φ := fun X => X i) (near_meas s) (near_nonneg s)
      (by positivity) (near_law hF0 hF) (measurable_pi_apply i) (ne_of_mem_erase hm).symm
      (fun X y => Function.update_of_ne (ne_of_mem_erase hj).symm _ _)
      fun X y => Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hm)).symm _ _

/-! ### One bin and two bins -/

theorem noise_le_gain (hD : Dens f g) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (h0 : 0 ≤ a)
    (h : a < b) (h1 : b ≤ 1) : noise f X (a, b) ≤ gain X (a, b) + F^2*(b-a) := by
  have h2 := sub_pos.mpr h
  obtain ⟨p0, p1⟩ := avg_mem hD.cont h hD.nonneg fun x hx => hF x ⟨h0.trans hx.1, hx.2.trans h1⟩
  rw [div_le_iff₀ h2] at p1
  rw [le_div_iff₀ h2, zero_mul] at p0
  have hm : 0 ≤ sampleMass X a b := by rw [mass_pts]; positivity
  simp only [noise, gain, massErr]
  rw [div_add' _ _ _ h2.ne']
  gcongr
  have h3 := mul_nonneg hm p0
  have h4 := pow_le_pow_left₀ p0 p1 2
  nlinarith

theorem gain_pts : gain X (a, b) = (pts X a b:ℝ)^2/(n^2*(b-a)) := by
  simp only [gain, mass_pts]; rw [div_pow, div_div]

/-- The gain of a short bin; a long bin counts zero. -/
def short (β : ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := if β < e.2 - e.1 then 0 else gain X e

/-- The two kinds of short bins. The first earns at most ε Λ. -/
theorem kinds (hn : 0 < n) (hw : 0 < w) (hε : 0 < ε) (hv : v = w/(4*ε)) (hX : Calm v β t₀ X)
    (h0 : 0 ≤ a) (h : w ≤ b - a) (h1 : b ≤ 1) :
    short β X (a, b) ≤ ε*(4/(n^2*w)) ∨ (b-a ≤ (t₀:ℝ)^2*v ∧ pts X a b < t₀ ∧
      short β X (a, b) ≤ (pts X a b:ℝ)^2/(n^2*w)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < b - a := by linarith
  have hv0 : 0 < v := by rw [hv]; positivity
  have e1 : ε*(4/((n:ℝ)^2*w)) = 1/(n^2*v) := by rw [hv]; field_simp
  unfold short
  split_ifs with h2
  · exact .inl (by positivity)
  rw [gain_pts, e1]
  simp only [not_lt] at h2
  have key {c : ℝ} (hc : c^2*v ≤ b-a) : c^2/((n:ℝ)^2*(b-a)) ≤ 1/(n^2*v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (n:ℝ)^2*(c^2*v) := by ring
      _ ≤ n^2*(b-a) := by gcongr
      _ = _ := by ring
  by_cases h3 : t₀ ≤ pts X a b
  · exact .inl (key (hX a b h0 (by linarith) h1 h2 h3))
  · push Not at h3
    have h3' : (pts X a b:ℝ) ≤ t₀ := by exact_mod_cast h3.le
    by_cases h4 : (t₀:ℝ)^2*v ≤ b-a
    · refine .inl (key (le_trans ?_ h4)); gcongr
    · exact .inr ⟨(not_le.mp h4).le, h3, by gcongr⟩

theorem kind_one (hn : 0 < n) (hw : 0 < w) {s : ℝ} {t₀ : ℕ} (h : b - a ≤ s) (h2 : pts X a b < t₀) :
    (pts X a b:ℝ)^2/(n^2*w) ≤ 4/(n^2*w) + (t₀:ℝ)^2/(n^2*w)*charge s X (a, b) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc := charge_nonneg s X (a, b)
  rcases Nat.lt_or_ge (pts X a b) 3 with h3 | h3
  · have : (pts X a b:ℝ) ≤ 2 := by exact_mod_cast (show pts X a b ≤ 2 by omega)
    have h4 : (pts X a b:ℝ)^2/(n^2*w) ≤ 4/(n^2*w) := by
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) (pts X a b)]
    have : 0 ≤ (t₀:ℝ)^2/(n^2*w)*charge s X (a, b) := by positivity
    linarith
  · have h4 := pts_le_charge h h3 le_rfl le_rfl
    have h5 : (1:ℝ) ≤ pts X a b := by exact_mod_cast (show 1 ≤ pts X a b by omega)
    have h6 : (pts X a b:ℝ) ≤ t₀ := by exact_mod_cast h2.le
    have h7 : (pts X a b:ℝ)^2/(n^2*w) ≤ (t₀:ℝ)^2/(n^2*w)*1 := by rw [mul_one]; gcongr
    have h8 : (t₀:ℝ)^2/(n^2*w)*1 ≤ (t₀:ℝ)^2/(n^2*w)*charge s X (a, b) := by gcongr; linarith
    have : 0 ≤ 4/((n:ℝ)^2*w) := by positivity
    linarith

theorem kind_two (hn : 0 < n) (hw : 0 < w) {s : ℝ} {t₀ : ℕ} (har : a ≤ r) (hrb : r ≤ b)
    (h : b - a ≤ s) (h1 : pts X a r < t₀) (h2 : pts X r b < t₀) :
    (pts X a r:ℝ)^2/(n^2*w) + (pts X r b:ℝ)^2/(n^2*w) ≤
      4/(n^2*w) + (t₀:ℝ)^2/(n^2*w)*(charge s X (a, r) + charge s X (r, b)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have c1 := charge_nonneg s X (a, r)
  have c2 := charge_nonneg s X (r, b)
  have hs := pts_split (X := X) har hrb
  rcases Nat.lt_or_ge (pts X a b) 3 with h3 | h3
  · have h4 : (pts X a r:ℝ) + pts X r b ≤ 2 := by exact_mod_cast (show pts X a r + pts X r b ≤ 2 by omega)
    have h5 : (pts X a r:ℝ)^2/(n^2*w) + (pts X r b:ℝ)^2/(n^2*w) ≤ 4/(n^2*w) := by
      rw [← add_div]; gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) (pts X a r), Nat.cast_nonneg (α := ℝ) (pts X r b)]
    have : 0 ≤ (t₀:ℝ)^2/(n^2*w)*(charge s X (a, r) + charge s X (r, b)) := by positivity
    linarith
  · have key {c : ℕ} {q : ℝ} (hc : c < t₀) (hq : (c:ℝ) ≤ q) (hq0 : 0 ≤ q) :
        (c:ℝ)^2/(n^2*w) ≤ (t₀:ℝ)^2/(n^2*w)*q := by
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · simp; positivity
      · have h5 : (1:ℝ) ≤ c := by exact_mod_cast h0
        have h6 : (c:ℝ) ≤ t₀ := by exact_mod_cast hc.le
        have h7 : (c:ℝ)^2/(n^2*w) ≤ (t₀:ℝ)^2/(n^2*w)*1 := by rw [mul_one]; gcongr
        exact h7.trans (by gcongr; linarith)
    have k1 := key h1 (pts_le_charge h h3 le_rfl hrb) c1
    have k2 := key h2 (pts_le_charge h h3 har le_rfl) c2
    have : 0 ≤ 4/((n:ℝ)^2*w) := by positivity
    rw [mul_add]; linarith

end OracleCount.ShortBins
