import Mathlib

/-! # One block in standard units

Bins are pairs u < v in [-R,R]. The cost of a bin is its bias b u v, which is close to (v-u)³/12,
plus the square of the increment of the noise W over v - u. On a block with a bump, `Tent`, W is
nearly 0 at distance 1 to R from the centre, high between, and 1/1000 at the centre. K is the set of
knots of a histogram with least loss among those with knots in T.

This file has the definitions, their reflections, and the bound for the least cost of the block
(`Fit.total`). -/

open Set
noncomputable section
namespace OracleCount.MenuOrder

/-- The cost of a bin. -/
def cost (b : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (u v : ℝ) : ℝ := b u v + (W v - W u)^2/(v-u)

/-- What the bias of a density with slope near 1 satisfies. G is its total variation. -/
structure Bias (b : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (R ε : ℝ) : Prop where
  self : ∀ u, b u u = 0
  nonneg : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → 0 ≤ b u v
  mono : ∀ u u' v' v, -R ≤ u → u ≤ u' → u' ≤ v' → v' ≤ v → v ≤ R → b u' v' ≤ b u v
  low : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → v-u ≤ 2 → (v-u)^3/12 - ε ≤ b u v
  up : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → v-u ≤ 2 → b u v ≤ (v-u)^3/12 + ε
  right : ∀ u v v', -R ≤ u → u ≤ v → v ≤ v' → v' ≤ R → b u v' ≤ b u v + (v'-v)*(v'-u+ε)^2
  left : ∀ u' u v, -R ≤ u' → u' ≤ u → u ≤ v → v ≤ R → b u' v ≤ b u v + (u-u')*(v-u'+ε)^2
  merge : ∀ u v w, -R ≤ u → u < v → v < w → w ≤ R →
    b u w ≤ b u v + b v w + (v-u)*(w-v)/(w-u)*(G w - G u)^2
  incr : ∀ x y, -R ≤ x → x ≤ y → y ≤ R → 0 ≤ G y - G x ∧ G y - G x ≤ y - x + ε

/-- The noise has a bump at 0. -/
structure Tent (W : ℝ → ℝ) (R ζ μ : ℝ) : Prop where
  flat : ∀ s, 1 ≤ |s| → |s| ≤ R → |W s| ≤ ζ
  floor : ∀ s, |s| ≤ R → -ζ ≤ W s
  wall : ∀ s, 1/10^8 ≤ |s| → |s| ≤ 1-1/10^8 → 2*R+1 ≤ W s
  high : ∀ s, |s| ≤ 1-1/10^8 → 1/1000-ζ ≤ W s
  core : ∀ s, |s| ≤ μ → W s ≤ 1/1000+ζ

/-- The sizes of the parameters. -/
structure Sizes (R ζ μ ε : ℝ) : Prop where
  two : 2 ≤ R
  μ0 : 0 < μ
  μ1 : μ ≤ 1/10^10
  μR : 16*R*μ^2 ≤ 1/10^9
  ζ0 : 0 < ζ
  ζ1 : ζ ≤ 1/10^10
  ζR : 4*R*ζ^2 ≤ 1/10^9*μ^2
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1/10^10
  εμ : ε ≤ μ

/-- There is a chain of bins from u to v with knots in T and total cost x. -/
inductive Can (T : Set ℝ) (c : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | bin {u v : ℝ} : u ∈ T → v ∈ T → u < v → Can T c u v (c u v)
  | join {u v w x y : ℝ} : Can T c u v x → Can T c v w y → Can T c u w (x+y)

/-- K is the set of knots of an optimal histogram in the block, and E u v its cost between the
knots u and v. -/
structure Fit (b : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (K T : Set ℝ) (E : ℝ → ℝ → ℝ) (R μ : ℝ) : Prop where
  fin : K.Finite
  sub : K ⊆ T
  mem : K ⊆ Icc (-R) R
  mesh : ∀ x, -R ≤ x → x+μ ≤ R → ∃ t ∈ T, x ≤ t ∧ t ≤ x+μ
  add : ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, u < v → v < w → E u w = E u v + E v w
  low : ∀ u ∈ K, ∀ v ∈ K, u < v → ∀ p q, u ≤ p → p ≤ q → q ≤ v → (∀ k ∈ K, p < k → q ≤ k) →
    (W v - W u)^2/(v-u) + b p q ≤ E u v
  opt : ∀ u ∈ K, ∀ v ∈ K, ∀ x, u < v → Can T (cost b W) u v x → E u v ≤ x
  first : ∃ a ∈ K, a ≤ -2
  last : ∃ a ∈ K, 2 ≤ a

variable {b E : ℝ → ℝ → ℝ} {G W : ℝ → ℝ} {R ζ μ ε : ℝ} {K T : Set ℝ}

theorem Bias.flip (h : Bias b G R ε) : Bias (fun u v => b (-v) (-u)) (fun x => -G (-x)) R ε where
  self u := h.self _
  nonneg u v h1 h2 h3 := h.nonneg _ _ (by linarith) (by linarith) (by linarith)
  mono u u' v' v h1 h2 h3 h4 h5 := h.mono _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  low u v h1 h2 h3 h4 := by
    have := h.low (-v) (-u) (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [neg_sub_neg] at this
  up u v h1 h2 h3 h4 := by
    have := h.up (-v) (-u) (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [neg_sub_neg] at this
  right u v v' h1 h2 h3 h4 := by
    have := h.left (-v') (-v) (-u) (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [neg_sub_neg, neg_sub_neg] at this
  left u' u v h1 h2 h3 h4 := by
    have := h.right (-v) (-u) (-u') (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [neg_sub_neg, neg_sub_neg] at this
  merge u v w h1 h2 h3 h4 := by
    have := h.merge (-w) (-v) (-u) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [neg_sub_neg, neg_sub_neg, neg_sub_neg] at this
    refine this.trans (le_of_eq ?_)
    ring
  incr x y h1 h2 h3 := by
    have := h.incr (-y) (-x) (by linarith) (by linarith) (by linarith)
    constructor <;> linarith [this.1, this.2]

theorem Tent.flip (h : Tent W R ζ μ) : Tent (fun s => W (-s)) R ζ μ where
  flat s h1 h2 := h.flat _ (by rwa [abs_neg]) (by rwa [abs_neg])
  floor s h1 := h.floor _ (by rwa [abs_neg])
  wall s h1 h2 := h.wall _ (by rwa [abs_neg]) (by rwa [abs_neg])
  high s h1 := h.high _ (by rwa [abs_neg])
  core s h1 := h.core _ (by rwa [abs_neg])

theorem cost_flip (u v : ℝ) :
    cost (fun u v => b (-v) (-u)) (fun s => W (-s)) u v = cost b W (-v) (-u) := by
  unfold cost
  rw [neg_sub_neg, ← neg_sq (W (-v) - W (-u)), neg_sub]

theorem Can.flip {c : ℝ → ℝ → ℝ} {u v x : ℝ}
    (h : Can {t | -t ∈ T} (fun u v => c (-v) (-u)) u v x) : Can T c (-v) (-u) x := by
  induction h with
  | bin h1 h2 h3 => exact .bin h2 h1 (by linarith)
  | join _ _ h1 h2 => rw [add_comm]; exact .join h2 h1

theorem Fit.flip (h : Fit b W K T E R μ) : Fit (fun u v => b (-v) (-u)) (fun s => W (-s))
    {t | -t ∈ K} {t | -t ∈ T} (fun u v => E (-v) (-u)) R μ where
  fin := by
    have := h.fin.preimage (f := Neg.neg) neg_injective.injOn
    exact this
  sub := fun t ht => h.sub ht
  mem := fun t ht => by have := h.mem ht; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  mesh x h1 h2 := by
    obtain ⟨t, h3, h4, h5⟩ := h.mesh (-x-μ) (by linarith) (by linarith)
    exact ⟨-t, by simpa using h3, by linarith, by linarith⟩
  add u hu v hv w hw h1 h2 := by
    rw [h.add _ hw _ hv _ hu (by linarith) (by linarith), add_comm]
  low u hu v hv h1 p q h2 h3 h4 h5 := by
    have := h.low _ hv _ hu (by linarith) (-q) (-p) (by linarith) (by linarith) (by linarith)
      fun k hk hkq => by
        by_contra hc
        have := h5 (-k) (by simpa using hk) (by linarith)
        linarith
    rwa [neg_sub_neg, ← neg_sq, neg_sub] at this
  opt u hu v hv x h1 h2 := by
    refine h.opt _ hv _ hu x (by linarith) (Can.flip ?_)
    have e : (fun u v => cost b W (-v) (-u)) =
        cost (fun u v => b (-v) (-u)) (fun s => W (-s)) := by
      ext u v; rw [cost_flip]
    rwa [e]
  first := by obtain ⟨a, h1, h2⟩ := h.last; exact ⟨-a, by simpa using h1, by linarith⟩
  last := by obtain ⟨a, h1, h2⟩ := h.first; exact ⟨-a, by simpa using h1, by linarith⟩

/-- Short bins where the noise is flat. -/
theorem flat_chain (hb : Bias b G R ε) (hs : Sizes R ζ μ ε) {A B : ℝ} (hA : -R ≤ A) (hB : B ≤ R)
    (hW : ∀ s ∈ Icc A B, |W s| ≤ ζ)
    (mesh : ∀ x, -R ≤ x → x+μ ≤ R → ∃ t ∈ T, x ≤ t ∧ t ≤ x+μ) (n : ℕ) :
    ∀ u ∈ T, ∀ v ∈ T, A ≤ u → v ≤ B → u+μ ≤ v → v-u ≤ n*μ →
      ∃ x, Can T (cost b W) u v x ∧ x ≤ (v-u)*(16*μ^2+4*ζ^2/μ^2) := by
  obtain ⟨-, μ0, -, -, ζ0, -, -, ε0, -, εμ⟩ := hs
  have one {u v : ℝ} (h1 : A ≤ u) (h2 : v ≤ B) (h3 : u+μ ≤ v) (h4 : v-u ≤ 3*μ) :
      cost b W u v ≤ (v-u)*(16*μ^2+4*ζ^2/μ^2) := by
    have e1 := hb.right u u v (by linarith) le_rfl (by linarith) (by linarith)
    rw [hb.self, zero_add] at e1
    have e2 : (v-u)*(v-u+ε)^2 ≤ (v-u)*(4*μ)^2 := by
      have : (v-u+ε)^2 ≤ (4*μ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have w1 := abs_le.1 (hW u ⟨h1, by linarith⟩)
    have w2 := abs_le.1 (hW v ⟨by linarith, h2⟩)
    have e3 : (W v - W u)^2 ≤ 4*ζ^2 := by
      have : |W v - W u| ≤ 2*ζ := abs_le.2 ⟨by linarith, by linarith⟩
      calc _ = |W v - W u|^2 := (sq_abs _).symm
        _ ≤ (2*ζ)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    have hpos : 0 < v-u := by linarith
    have e4 : (W v - W u)^2/(v-u) ≤ (v-u)*(4*ζ^2/μ^2) := by
      rw [div_le_iff₀ hpos]
      refine e3.trans ?_
      have e : 4*ζ^2 = μ*(4*ζ^2/μ^2)*μ := by field_simp
      have h0 : 0 ≤ 4*ζ^2/μ^2 := by positivity
      refine e.le.trans ?_
      generalize 4*ζ^2/μ^2 = c at h0
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h0) (by linarith) μ0.le
        (mul_nonneg hpos.le h0)
    unfold cost
    linarith
  induction n with
  | zero =>
    intro u _ v _ _ _ h3 h4
    simp only [Nat.cast_zero, zero_mul] at h4; linarith
  | succ n ih =>
    intro u hu v hv h1 h2 h3 h4
    rcases le_or_gt (v-u) (3*μ) with h5 | h5
    · exact ⟨_, .bin hu hv (by linarith), one h1 h2 h3 h5⟩
    · obtain ⟨t, ht, t1, t2⟩ := mesh (u+μ) (by linarith) (by linarith)
      obtain ⟨x, hx, hx'⟩ := ih t ht v hv (by linarith) h2 (by linarith)
        (by push_cast at h4; linarith)
      refine ⟨_, .join (.bin hu ht (by linarith)) hx, ?_⟩
      have := one h1 (show t ≤ B by linarith) t1 (by linarith)
      linarith

/-- The optimal cost of the block. -/
theorem Fit.total (h : Fit b W K T E R μ) (hb : Bias b G R ε) (hW : Tent W R ζ μ)
    (hs : Sizes R ζ μ ε) {a a' : ℝ} (ha : a ∈ K) (ha' : a' ∈ K) (h1 : a ≤ -2) (h2 : 2 ≤ a') :
    E a a' ≤ 1/6 + 2/10^6 + 1/10^8 := by
  have hs' := hs
  obtain ⟨hR, μ0, μ1, μR, ζ0, ζ1, ζR, ε0, ε1, εμ⟩ := hs'
  have m1 := h.mem ha
  have m2 := h.mem ha'
  obtain ⟨p, hp, p1, p2⟩ := h.mesh (-1-μ) (by linarith) (by linarith)
  obtain ⟨z, hz, z1, z2⟩ := h.mesh (-μ/2) (by linarith) (by linarith)
  obtain ⟨q, hq, q1, q2⟩ := h.mesh 1 (by linarith) (by linarith [m2.2])
  obtain ⟨n, hn⟩ := exists_nat_ge (2*R/μ)
  rw [div_le_iff₀ μ0] at hn
  obtain ⟨x, hx, hx'⟩ := flat_chain (W := W) (A := -R) (B := -1) hb hs le_rfl (by linarith)
    (fun s hs => hW.flat s (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])
      (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.1])) h.mesh n a (h.sub ha) p hp m1.1
    (by linarith) (by linarith) (by linarith [m1.1])
  obtain ⟨y, hy, hy'⟩ := flat_chain (W := W) (A := 1) (B := R) hb hs (by linarith) le_rfl
    (fun s hs => hW.flat s (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1])
      (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2])) h.mesh n q hq a' (h.sub ha') q1
    m2.2 (by linarith) (by linarith [m2.2])
  have fine : R*(16*μ^2+4*ζ^2/μ^2) ≤ 2/10^9 := by
    have : R*(4*ζ^2/μ^2) ≤ 1/10^9 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    linarith
  have fine0 : 0 ≤ 16*μ^2+4*ζ^2/μ^2 := by positivity
  have x1 : x ≤ 2/10^9 := (hx'.trans (mul_le_mul_of_nonneg_right (by linarith [m1.1]) fine0)).trans fine
  have y1 : y ≤ 2/10^9 := (hy'.trans (mul_le_mul_of_nonneg_right (by linarith [m2.2]) fine0)).trans fine
  have wz := hW.core z (abs_le.2 ⟨by linarith, by linarith⟩)
  have wz' := hW.high z (abs_le.2 ⟨by linarith, by linarith⟩)
  have wp := abs_le.1 (hW.flat p (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith))
  have wq := abs_le.1 (hW.flat q (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith [m2.2]))
  have mid {l w : ℝ} (l1 : 1-μ ≤ l) (l2 : l ≤ 1+2*μ) (w1 : |w| ≤ 1/1000+2*ζ) :
      l^3/12 + ε + w^2/l ≤ 1/12 + 1/10^6 + 1/10^9 := by
    have e1 : l^3 ≤ (1+2*μ)^3 := pow_le_pow_left₀ (by linarith) l2 3
    have e2 : w^2 ≤ (1/1000+2*ζ)^2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) w1 2
    have e3 : (1+2*μ)^3 ≤ 1+8*μ := by nlinarith [mul_pos μ0 μ0, mul_pos (mul_pos μ0 μ0) μ0]
    have e4 : (1/1000+2*ζ)^2 ≤ 1/10^6+ζ := by nlinarith
    have e5 : w^2/l ≤ 1/10^6 + 1/10^10*3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have c1 : cost b W p z ≤ 1/12 + 1/10^6 + 1/10^9 := by
    have := hb.up p z (by linarith) (by linarith) (by linarith) (by linarith)
    have := mid (l := z-p) (w := W z - W p) (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    unfold cost; linarith
  have c2 : cost b W z q ≤ 1/12 + 1/10^6 + 1/10^9 := by
    have := hb.up z q (by linarith) (by linarith) (by linarith [m2.2]) (by linarith)
    have := mid (l := q-z) (w := W q - W z) (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    unfold cost; linarith
  have := h.opt a ha a' ha' _ (by linarith)
    (.join hx (.join (.bin hp hz (by linarith)) (.join (.bin hz hq (by linarith)) hy)))
  linarith

end OracleCount.MenuOrder
