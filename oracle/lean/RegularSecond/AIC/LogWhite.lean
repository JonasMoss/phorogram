module
public import RegularSecond.AIC.LogTransfer

/-! # Removing the Gaussian bridge constraint from likelihood rankings
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

def white (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) (k : ℕ) :=
  ∑ i : Fin M, √n * √(pr f M i) * (if (i:ℕ) < k then 1 else 0) * w i

private theorem decompose (w : Fin M → ℝ) (k : ℕ) :
    gcum f n M w k = white f n M w k - cdfAt f M (min k M)*white f n M w M := by
  rw [gcum,white,white,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [ite_eq_left i.isLt]; ring

theorem remove_bridge (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m)
    (hM : 0 < M) (hd : m ∣ M) (n : ℕ) (w : Fin M → ℝ) :
    let W := white f n M w
    let G := gcum f n M w
    let z := W M / n
    bridgeLoss f n M m W = bridgeLoss f n M m G + z^2/2 ∧
    bridgeScore f n M m W = bridgeScore f n M m G + z*base f m - z^2/2 := by
  intro W G z
  let r := M/m
  have eq : m*r = M := Nat.mul_div_cancel' hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left (eq.symm ▸ hM : 0 < m*r)
  have endpt (j) (hj : j ≤ m) :
      G (j*r) = W (j*r) - cdfAt f m j * W M := by
    have e : cdfAt f M (j*r) = cdfAt f m j := by
      exact (congrArg (fun k => cdfAt f k (j*r)) eq.symm).trans (cdfAt_coarse hf hm hr hj)
    have le : j*r ≤ M := (Nat.mul_le_mul_right r hj).trans_eq eq
    unfold G W
    rw [decompose,min_eq_left le,e]
  let p := pr f m
  let a := grid f n M m W
  let b := grid f n M m G
  have shift (j) (hj : j ∈ range m) : a j = b j + p j*z := by
    have h := mem_range.mp hj
    change p j + (W ((j+1)*r)-W (j*r))/n =
      p j + (G ((j+1)*r)-G (j*r))/n + p j*z
    rw [endpt _ h,endpt _ h.le,cdfAt,sum_range_succ,cdfAt]
    unfold p z
    ring
  have tot : ∑ j ∈ range m, (b j-p j) = 0 := by
    have e (j) : b j-p j = (G ((j+1)*r)-G (j*r))/n := add_sub_cancel_left _ _
    simp_rw [e]
    rw [← sum_div,sum_range_sub (fun j => G (j*r)),endpt m le_rfl,endpt 0 (Nat.zero_le _),
      eq,cdfAt,hf.sum_pr hm,cdfAt]
    simp [W,white]
  have quad : bridgeZ f n M m W = bridgeZ f n M m G + z^2/2 := by
    have cell (j) (hj : j ∈ range m) : pearson (p j) (a j) =
        pearson (p j) (b j) + (b j-p j)*z + p j*(z^2/2) := by
      have : 0 < p j := lt_of_lt_of_le (by positivity : 0 < c/m) (pr_lower hf hb hm hj)
      rw [shift j hj,pearson,pearson]
      field_simp
      ring
    unfold bridgeZ
    rw [sum_congr rfl cell,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,tot,
      show ∑ j ∈ range m, p j = 1 from hf.sum_pr hm,zero_mul,add_zero,one_mul]
  have lin : empirical m a p = empirical m b p + z*empirical m p p := by
    rw [empirical,empirical,empirical,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [shift j hj]; ring
  unfold bridgeLoss bridgeScore base
  rw [quad,lin]
  constructor <;> ring

def bias (f : ℝ → ℝ) (m : ℕ) :=
  (∫ x in (0:ℝ)..1, f x * log (f x)) + base f m

def tiltedGap (f : ℝ → ℝ) (n M m k : ℕ) (t : ℝ) (H : ℕ → ℝ) :=
  bridgeScore f n M m H - bridgeScore f n M k H -
    t*(bridgeLoss f n M m H - bridgeLoss f n M k H)

/-- The bridge changes a pairwise tilted comparison only through the bias gap. -/
theorem tilted_gap_white (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hM : 0 < M) (hd : m ∣ M) (he : k ∣ M)
    (n : ℕ) (w : Fin M → ℝ) (t : ℝ) :
    tiltedGap f n M m k t (white f n M w) =
      tiltedGap f n M m k t (gcum f n M w) + white f n M w M / n * (bias f m - bias f k) := by
  obtain ⟨a,b⟩ := remove_bridge hf hc hb hm hM hd n w
  obtain ⟨u,v⟩ := remove_bridge hf hc hb hk hM he n w
  unfold tiltedGap bias
  rw [a,b,u,v]
  ring

end OracleCount.RegularSecond.AIC.LogScore
