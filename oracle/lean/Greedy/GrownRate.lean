import Greedy.GrownPairs
import SharpRisk.MassVar

/-!
# Trees whose bins have the right size have the usual rate

`core`: let h be at least of order n^(-1/3). Suppose that on the event `Good`, where all empirical
masses are within εh of the true ones, the bins of a tree G have widths of order h. Suppose also that
every bin of the pruning P always has width at least h or holds four observations. Then the expected
loss of P is of order h^2, for all such trees at once, if P has at least the priced score of G.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ}

/-- All empirical masses of bins are within η of the true ones. -/
def Good (f : ℝ → ℝ) (X : List ℝ) (η : ℝ) : Prop :=
  ∀ l r : Cut X, 0 ≤ l.x → l.x ≤ r.x → r.x ≤ 1 → |err f l r| ≤ η

/-- P is a pruning of G, and its score minus lam per bin is at least that of G. -/
def Near {X : List ℝ} (s : Cut X → Cut X → ℝ) (lam : ℝ) (l : Cut X) (P G : Tree X) (r : Cut X) :
    Prop :=
  Prunes P G ∧ G.sum s l r - lam * G.leaves ≤ P.sum s l r - lam * P.leaves

theorem good_of_dkw (hf : Dens f g) [NeZero n] (hY : Function.Injective Y) {η : ℝ}
    (h : discrepancy (densLaw f) Y ≤ η/4) (hn : 1/(n:ℝ) ≤ η/2) : Good f (List.ofFn Y) η := by
  have := hf.prob
  intro l r h0 hlr h1
  have a1 := sampleMass_sub_le_discrepancy (densLaw f) Y hlr
  rw [SharpRisk.densLaw_Ico hf h0 hlr h1, sampleMass_eq Y hlr] at a1
  have a2 := cut_count hY l
  have a3 := cut_count hY r
  have a4 := abs_le.mp a1
  rw [err, mass_eq, abs_le]
  constructor <;> linarith [a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

section
variable {X : List ℝ} {l r : Cut X} {T P G : Tree X} {s : Cut X → Cut X → ℝ}

theorem Leaves.prune_lt (h : Leaves (fun l r => l.x < r.x) l G r) (hP : Prunes P G) :
    Leaves (fun l r => l.x < r.x) l P r := by
  induction hP generalizing l r with
  | stop => exact sum_lt h
  | keep c _ _ hL hR => exact ⟨hL h.1, hR h.2⟩

theorem sum_mass (hX : X ≠ []) (hR : Root l r) : T.sum mass l r = 1 := by
  have h2 : (X.length:ℝ) ≠ 0 := by simpa using hX
  have e : (mass : Cut X → Cut X → ℝ) = fun l r => (r.k:ℝ)/X.length - (l.k:ℝ)/X.length := by
    ext l r; simp [mass, sub_div]
  rw [e, sum_tele fun c => (c.k:ℝ)/X.length, hR.none, hR.all]
  simp [h2]

/-- A bound that always holds. -/
theorem crude (hf : Continuous f) (hX : X ≠ []) (hR : Root l r) {Z : ℝ}
    (h : Leaves (fun l r => l.x < r.x) l T r) (hZ : Leaves (fun l r => 1/(r.x - l.x) ≤ Z) l T r) :
    T.sum (fun l r => loss f l [] r) l r ≤ 2 * Z + 2 * ∫ x in (0:ℝ)..1, f x ^ 2 := by
  have i1 (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have i2 (a b : ℝ) : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable _ _
  let q (c : Cut X) : ℝ := ∫ x in (0:ℝ)..c.x, f x ^ 2
  have hq (l r : Cut X) : ∫ x in l.x..r.x, f x ^ 2 = q r - q l :=
    (intervalIntegral.integral_interval_sub_left (i2 _ _) (i2 _ _)).symm
  have hm (l r : Cut X) (h : l.x < r.x) : 0 ≤ mass l r := by
    rw [← height_mul h]; exact mul_nonneg (height_nonneg h) (sub_pos.mpr h).le
  have hone : Leaves (fun l r => mass l r ≤ 1) l T r := by
    refine h.mono fun l r h => ?_
    have h2 : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
    rw [mass, div_le_one h2]
    have : r.k ≤ X.length := r.above.trans List.countP_le_length
    have : (r.k:ℝ) ≤ X.length := by exact_mod_cast this
    linarith [(Nat.cast_nonneg l.k : (0:ℝ) ≤ l.k)]
  have h1 : T.sum (fun l r => loss f l [] r) l r ≤
      T.sum (fun l r => 2 * Z * mass l r + 2 * (q r - q l)) l r := by
    refine sum_le (((h.and hZ).and hone).mono fun l r h => ?_)
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h0 : 0 ≤ ∫ x in l.x..r.x, ((-height l r) - f x)^2 :=
      intervalIntegral.integral_nonneg_of_forall h1.le fun _ => sq_nonneg _
    rw [bin_eq (i1 _ _) (i2 _ _)] at h0
    simp only [loss, hist]
    rw [bin_eq (i1 _ _) (i2 _ _), ← hq]
    have hw := sub_pos.mpr h1
    have h4 : height l r ^ 2 * (r.x - l.x) ≤ Z * mass l r := by
      have e : height l r ^ 2 * (r.x - l.x) = mass l r * (mass l r * (1/(r.x - l.x))) := by
        rw [← height_mul h1]; field_simp
      rw [e]
      have a0 := hm l r h1
      have a1 : 0 ≤ 1/(r.x - l.x) := by positivity
      calc _ ≤ mass l r * (1 * Z) := by gcongr
        _ = _ := by ring
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [sum_add, sum_mul, sum_mul, sum_mass hX hR, sum_tele q]
  simp [q, hR.left, hR.right]

/-- On the good event a tree with bins of width at least w has bounded heights. -/
theorem heights {w η : ℝ} (hw : 0 < w) (hg : Good f X η) {S : ℝ}
    (hS : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → prim f b - prim f a ≤ S * (b - a)) (h0 : 0 ≤ l.x)
    (h1 : r.x ≤ 1) (h : Leaves (fun l r => w ≤ r.x - l.x) l T r) :
    Leaves (fun l r => l.x < r.x ∧ height l r ≤ S + η/w) l T r := by
  induction T generalizing l r with
  | leaf =>
    have h' : w ≤ r.x - l.x := h
    have hl : l.x < r.x := by linarith
    have hp := sub_pos.mpr hl
    refine ⟨hl, le_of_mul_le_mul_right ?_ hp⟩
    rw [height_mul hl]
    have a1 := hg l r h0 hl.le h1
    have a2 := (abs_le.mp a1).2
    have a3 := hS _ _ h0 hl.le h1
    have a4 : η ≤ η/w * (r.x - l.x) := by
      have : 0 ≤ η := (abs_nonneg _).trans a1
      calc η = η/w * w := by field_simp
        _ ≤ _ := by gcongr
    rw [err] at a2
    linarith
  | node c L R hL hR =>
    have hlt := h.mono (U := fun l r => l.x < r.x) fun l r h => by linarith
    have b1 := sum_lt hlt.1
    have b2 := sum_lt hlt.2
    exact ⟨hL h0 (by linarith) h.1, hR (by linarith) h1 h.2⟩

/-- Bias and noise of a tree with bins of width at most W. -/
theorem fine_loss (hf : Dens f g) {l r : Cut (List.ofFn Y)} {T : Tree (List.ofFn Y)} {W : ℝ}
    (hR : Root l r) (h : Leaves (fun l r => l.x < r.x ∧ r.x - l.x ≤ W) l T r) :
    T.sum (fun l r => loss f l [] r) l r ≤ W^2 * (∫ x in (0:ℝ)..1, g x ^ 2) +
      T.sum (fun l r => err f l r ^ 2 / (r.x - l.x)) l r := by
  let q (c : Cut (List.ofFn Y)) : ℝ := ∫ x in (0:ℝ)..c.x, g x ^ 2
  have hq (l r : Cut (List.ofFn Y)) : ∫ x in l.x..r.x, g x ^ 2 = q r - q l :=
    (intervalIntegral.integral_interval_sub_left (hf.sq _ _) (hf.sq _ _)).symm
  have h1 : T.sum (fun l r => loss f l [] r) l r ≤
      T.sum (fun l r => W^2 * (q r - q l) + err f l r ^ 2 / (r.x - l.x)) l r := by
    refine sum_le (h.mono fun l r h => (bin_loss hf h.1).trans (add_le_add_left ?_ _))
    rw [← hq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_pos.mpr h.1).le h.2 2)
      (intervalIntegral.integral_nonneg_of_forall h.1.le fun _ => sq_nonneg _)
  refine h1.trans (le_of_eq ?_)
  rw [sum_add, sum_mul, sum_tele q]
  simp [q, hR.left, hR.right]

/-- What the price can cost if the heights are bounded. -/
theorem price_loss (hf : Continuous f) (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore)
    {M lam w : ℝ} (hM : 1 ≤ M) (hlam : 0 ≤ lam) (hw : 0 < w) (hR : Root l r)
    (hP : Near s lam l P G r) (hG : Leaves (fun l r => l.x < r.x ∧ height l r ≤ M) l G r)
    (hG' : Leaves (fun l r => w ≤ r.x - l.x) l G r) :
    P.sum (fun l r => loss f l [] r) l r ≤ 2 * G.sum (fun l r => loss f l [] r) l r +
      4 * M * lam / (X.length * w) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  have h1 := prune_loss hf hP.1 (hG.mono fun _ _ h => h.1)
  have h2 := score_drop hX hs hM hP.1 hG
  have h3 := leaves_le hG'
  rw [hR.left, hR.right, sub_zero] at h3
  have h4 : G.sum s l r - P.sum s l r ≤ lam * (1/w) := by
    have a1 : (G.leaves:ℝ) ≤ 1/w := (le_div_iff₀ hw).mpr h3
    have a2 : 0 ≤ lam * (P.leaves:ℝ) := by positivity
    linarith [hP.2, mul_le_mul_of_nonneg_left a1 hlam]
  have h5 : G.sum sq l r - P.sum sq l r ≤ 2 * M * lam / (X.length * w) := by
    rw [le_div_iff₀ (by positivity)]
    have a1 := h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2*M))
    calc _ = (X.length * (G.sum sq l r - P.sum sq l r)) * w := by ring
      _ ≤ (2 * M * (lam * (1/w))) * w := by gcongr
      _ = _ := by field_simp
  have e : 4 * M * lam / (X.length * w) = 2 * (2 * M * lam / (X.length * w)) := by ring
  linarith
end

end GrownTree
