module

public import RegularSecond.LineFormula.Stab
public import RegularSecond.LineFormula.Sample

/-! # The statistic of a node

The near bins of a grid are its heavy bins inside (-R,R]. For a grid close to a node the noise over
the region is controlled by the statistic of the near bins of the node. -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper LineGap

/-- The heavy bins in (-R,R], with a margin 1/n. -/
def nearJ (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (R : ℕ) (G : ℝ × ℝ) : Finset ℤ :=
  (heavyF f n l G.1 G.2).filter fun j : ℤ =>
    -(R:ℝ) + 1 / n ≤ G.2 + j * G.1 ∧ G.2 + (j + 1) * G.1 ≤ R - 1 / n

/-- The near bins, and the other heavy bins. -/
def nearFam (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (R : ℕ) (G : ℝ × ℝ) : Fam :=
  { gridFam f n l G.1 G.2 with J := nearJ f n l R G }
def farFam (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (R : ℕ) (G : ℝ × ℝ) : Fam :=
  { gridFam f n l G.1 G.2 with J := heavyF f n l G.1 G.2 \ nearJ f n l R G }

/-- Two grids are close, on the bins that matter. -/
def Match (n : ℕ) (M : ℝ) (G G' : ℝ × ℝ) : Prop :=
  ∀ j : ℤ, |(j:ℝ)| ≤ M → |(G.2 + j * G.1) - (G'.2 + j * G'.1)| ≤ 1 / (n:ℝ) ^ 4

/-- The origin is in [0,h), and h is about 1/b. -/
def Norm (b : ℝ) (G : ℝ × ℝ) : Prop :=
  0 < G.1 ∧ 0 ≤ G.2 ∧ G.2 < G.1 ∧ 1 / G.1 ≤ 2 * b ∧ b ≤ 2 * (1 / G.1)

variable {f : ℝ → ℝ} {n : ℕ} {l : ℝ} {R : ℕ} {G : ℝ × ℝ} {P : Finset ℝ}

theorem Cut.near (h : Cut f n l P G) : (nearFam f n l R G).Good P :=
  have s : nearJ f n l R G ⊆ heavyF f n l G.1 G.2 := Finset.filter_subset _ _
  ⟨fun j hj => h.good.le j (s hj), fun j hj => h.good.left j (s hj), fun j hj => h.good.right j (s hj),
    fun i hi j hj => h.good.disj i (s hi) j (s hj), fun j hj => h.good.nonneg j (s hj)⟩

theorem Cut.far (h : Cut f n l P G) : (farFam f n l R G).Good P :=
  have s : heavyF f n l G.1 G.2 \ nearJ f n l R G ⊆ heavyF f n l G.1 G.2 := Finset.sdiff_subset
  ⟨fun j hj => h.good.le j (s hj), fun j hj => h.good.left j (s hj), fun j hj => h.good.right j (s hj),
    fun i hi j hj => h.good.disj i (s hi) j (s hj), fun j hj => h.good.nonneg j (s hj)⟩

/-- The arithmetic of the error terms. -/
theorem node_alg {b h m F C₀ : ℝ} (hn : 0 < n) (hb1 : 1 ≤ b) (hl1 : b ≤ l)
    (hl2 : l ≤ b * √b) (hcu : b ^ 3 = C₀ * n) (hh : 0 < h) (hh1 : 1 / h ≤ 2 * b) (hF : 0 ≤ F)
    (hm : m = 2 * F / b) (hC₀ : 0 < C₀) :
    1 / (n ^ 2 * h) * ((√b)⁻¹ * n + n * m + n / l * (1 + 3 ^ 2 / (√b)⁻¹)) +
      (2 * R * ((l + 1) / n / h) + 4 * h * F) / (n * h) ≤ (22 + 8 * F + 16 * R * C₀) * (√b / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1
  have hsq : √b * √b = b := mul_self_sqrt hb0.le
  have hl0 : 0 < l := by linarith
  have h1 : 1 / (n ^ 2 * h) * ((√b)⁻¹ * n + n * m + n / l * (1 + 3 ^ 2 / (√b)⁻¹)) ≤
      (22 + 4 * F) * (√b / n) := by
    calc _ = 1 / h * (1 / n ^ 2 * ((√b)⁻¹ * n + n * m + n / l * (1 + 9 * √b))) := by
          field_simp; norm_num
      _ ≤ 2 * b * (1 / n ^ 2 * ((√b)⁻¹ * n + n * m + n / b * (√b + 9 * √b))) := by
          subst hm; gcongr
      _ = 2 * (b * (√b)⁻¹) / n + 4 * F / n + 20 * √b / n := by rw [hm]; field_simp; ring
      _ = 2 * √b / n + 4 * F * 1 / n + 20 * √b / n := by
          rw [show b * (√b)⁻¹ = √b by field_simp; linarith]; ring
      _ ≤ 2 * √b / n + 4 * F * √b / n + 20 * √b / n := by gcongr
      _ = _ := by ring
  have h2 : (2 * R * ((l + 1) / n / h) + 4 * h * F) / (n * h) ≤ (4 * F + 16 * R * C₀) * (√b / n) := by
    calc _ = 2 * R * (l + 1) * (1 / h) ^ 2 / n ^ 2 + 4 * F * 1 / n := by field_simp
      _ ≤ 2 * R * (l + l) * (2 * b) ^ 2 / n ^ 2 + 4 * F * √b / n := by gcongr; linarith
      _ ≤ 2 * R * (b * √b + b * √b) * (2 * b) ^ 2 / n ^ 2 + 4 * F * √b / n := by gcongr
      _ = 16 * R * b ^ 3 * √b / n ^ 2 + 4 * F * √b / n := by ring
      _ = _ := by rw [hcu]; field_simp; ring
  linarith

/-- The bins that matter. -/
theorem idx_le {b h a : ℝ} {R : ℕ} {j : ℤ} (hb8 : 8 ≤ b) (g1 : 0 < h) (g2 : 0 ≤ a) (g3 : a < h)
    (g4 : 1 / h ≤ 2 * b) (u1 : a + j * h ≤ R) (u2 : -R ≤ a + (j + 1) * h) :
    |(j:ℝ)| ≤ 2 * b * (R + 2) ∧ |((j + 1 : ℤ):ℝ)| ≤ 2 * b * (R + 2) := by
  have hR0 : (0:ℝ) ≤ R := R.cast_nonneg
  have v1 : (R:ℝ) / h ≤ 2 * b * R := by
    calc (R:ℝ) / h = 1 / h * R := by ring
      _ ≤ _ := by gcongr
  have v2 : (j:ℝ) ≤ R / h := by rw [le_div_iff₀ g1]; linarith
  have v3 : -(R / h) ≤ j + 2 := by
    rw [← neg_div, div_le_iff₀ g1]; nlinarith
  have : 3 ≤ 2 * b * 2 := by linarith
  have e : 2 * b * (R + 2) = 2 * b * R + 2 * b * 2 := by ring
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem split_near (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) (hn' : (0:ℝ) < n)
    {b h a h' a' ζ : ℝ} (hl0 : 0 < l) (hb8 : 8 ≤ b) (g1 : 0 < h) (g2 : 0 ≤ a) (g3 : a < h)
    (g4 : 1 / h ≤ 2 * b) (k1 : 0 < h') (s1 : 1 / n ≤ h / 2) (hζ3 : ζ ≤ 1 / n) (hζ0 : 0 < ζ)
    (close : ∀ {j : ℤ}, |(j:ℝ)| ≤ 2 * b * (R + 2) ∧ |((j + 1 : ℤ):ℝ)| ≤ 2 * b * (R + 2) →
      |a + j * h - (a' + j * h')| ≤ ζ ∧ |a + (j + 1) * h - (a' + (j + 1) * h')| ≤ ζ)
    (mem : ∀ {j : ℤ}, j ∈ nearJ f n l R (h', a') → j ∈ heavyF f n l h' a' ∧
      -(R:ℝ) + 1 / n ≤ a' + j * h' ∧ a' + (j + 1) * h' ≤ R - 1 / n)
    (closeJ : ∀ {j : ℤ}, j ∈ nearJ f n l R (h', a') →
      |a + j * h - (a' + j * h')| ≤ ζ ∧ |a + (j + 1) * h - (a' + (j + 1) * h')| ≤ ζ)
    (hpz : n * (2 * (F * ζ)) ≤ 1) (X : Fin n → ℝ) :
    ∑ i ∈ mid R, ∫ x in piece i, dens f h a X x ≤ 1 / (n ^ 2 * h) * (∑ j ∈ nearJ f n l R (h', a'),
      (n * (dlaw f).real (cell h a j) - dev (dlaw f) (cell h a j) X ^ 2)) +
        (2 * R * ((l + 1) / n / h) + 4 * h * F) / (n * h) := by
  have hn : 0 < n := by exact_mod_cast hn'
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have n0 : 0 < 1 / (n:ℝ) := by positivity
  -- the region
  exact split_mid (R := R) (J := nearJ f n l R (h', a')) (F := F) (μ := (l + 1) / n)
    (v := 4 * h) (Z := Ioc (-(R:ℝ)) (-R + 2 * h) ∪ Ioc (R - 2 * h) R) hw hF g1 hn (a := a)
    (fun j hj => by
      obtain ⟨c1, c2⟩ := closeJ hj
      obtain ⟨_, u1, u2⟩ := mem hj
      rw [abs_le] at c1 c2
      exact Ioc_subset_Ioc (by linarith [c1.1]) (by linarith [c2.2]))
    (measurableSet_Ioc.union measurableSet_Ioc)
    (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
    (by
      refine (measureReal_union_le _ _).trans (le_of_eq ?_)
      rw [Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)]; ring)
    (by positivity)
    (fun x hx hxJ => by
      set j := bin h a x
      have hxj : x ∈ cell h a j := (bin_eq_iff g1).mp rfl
      have hj := idx_le (R := R) (j := j) hb8 g1 g2 g3 g4 (by linarith [hxj.1, hx.2]) (by linarith [hxj.2, hx.1])
      obtain ⟨c1, c2⟩ := close hj
      by_cases h1 : j ∈ heavyF f n l h' a'
      · left
        have h2 : ¬ (-(R:ℝ) + 1 / n ≤ a' + j * h' ∧ a' + (j + 1) * h' ≤ R - 1 / n) :=
          fun h2 => hxJ (Finset.mem_filter.mpr ⟨h1, h2⟩)
        rw [abs_le] at c1 c2
        have x1 := hxj.1; have x2 := hxj.2
        rw [not_and_or, not_le, not_le] at h2
        rcases h2 with h2 | h2
        · refine .inl ⟨hx.1, ?_⟩
          linarith [c1.2]
        · refine .inr ⟨?_, hx.2⟩
          linarith [c2.1]
      · right
        rw [mem_heavyF hw hl0 k1, not_le] at h1
        have h2 := (abs_le.mp (dev_near (n := n) hw hF c1 c2).1).2
        rw [le_div_iff₀ hn', mul_comm]
        have := mul_le_mul_of_nonneg_left h2 hn'.le
        rw [mul_sub] at this
        change n * (dlaw f).real (cell h a j) - n * (dlaw f).real (cell h' a' j) ≤ _ at this
        linarith) X

theorem stab_near (hw : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) (hn' : (0:ℝ) < n)
    {b h a h' a' ζ : ℝ} (hl0 : 0 < l) (hb0 : 0 < b) (hsb : 1 ≤ √b) (g1 : 0 < h)
    (k1 : 0 < h') (s4 : h' ≤ 2 / b) (hhh : h' ≤ (1 + (√b)⁻¹) * h) (hP : Cut f n l P (h', a'))
    (mem : ∀ {j : ℤ}, j ∈ nearJ f n l R (h', a') → j ∈ heavyF f n l h' a' ∧
      -(R:ℝ) + 1 / n ≤ a' + j * h' ∧ a' + (j + 1) * h' ≤ R - 1 / n)
    (closeJ : ∀ {j : ℤ}, j ∈ nearJ f n l R (h', a') →
      |a + j * h - (a' + j * h')| ≤ ζ ∧ |a + (j + 1) * h - (a' + (j + 1) * h')| ≤ ζ)
    (hpz : n * (2 * (F * ζ)) ≤ 1) (X : Fin n → ℝ) (hX : Apart ζ X) :
    1 / (n ^ 2 * h) * (∑ j ∈ nearJ f n l R (h', a'),
      (n * (dlaw f).real (cell h a j) - dev (dlaw f) (cell h a j) X ^ 2)) ≤
    max (-(nearFam f n l R (h', a')).stat (dlaw f) n
      ((nearFam f n l R (h', a')).inc (ecd (dlaw f) P X))) 0 + 1 / (n ^ 2 * h) *
        ((√b)⁻¹ * n + n * (2 * F / b) + n / l * (1 + 3 ^ 2 / (√b)⁻¹)) := by
  have hn : 0 < n := by exact_mod_cast hn'
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hθ : 0 < (√b)⁻¹ := by positivity
  have hgood := hP.near (R := R)
  have hst := stab (n := n) (J := nearJ f n l R (h', a')) (p := fun j => (dlaw f).real (cell h a j))
    (p' := fun j => (dlaw f).real (cell h' a' j)) (y := fun j => dev (dlaw f) (cell h a j) X)
    (y' := fun j => dev (dlaw f) (cell h' a' j) X) (Δ := 3) (θ := (√b)⁻¹) (c := 1 / (n ^ 2 * h))
    (c' := 1 / (n ^ 2 * h')) (m := 2 * F / b) (l := l) hθ (inv_le_one_of_one_le₀ hsb)
    (by positivity) (by positivity)
    (by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((n:ℝ) ^ 2 * h') ≤ 1 * (n ^ 2 * ((1 + (√b)⁻¹) * h)) := by gcongr
        _ = _ := by ring) hl0
    (fun j hj => by
      obtain ⟨c1, c2⟩ := closeJ hj
      exact ((dev_near (n := n) hw hF c1 c2).2 X hX).trans (by linarith))
    (fun j hj => by
      obtain ⟨c1, c2⟩ := closeJ hj
      have := (abs_le.mp (dev_near (n := n) hw hF c1 c2).1).2
      exact (mul_le_mul_of_nonneg_left this hn'.le).trans hpz)
    (fun j _ => measureReal_nonneg)
    (fun j _ => by
      refine (mass_short hw hF (by nlinarith)).trans ?_
      calc _ = F * h' := by ring
        _ ≤ F * (2 / b) := by gcongr
        _ = _ := by ring)
    (by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij => cell_disjoint k1 hij)
        fun j _ => measurableSet_cell h' a' j]
      exact measureReal_le_one)
    (fun j hj => (mem_heavyF hw hl0 k1).mp (mem hj).1) (by positivity)
  have e : (nearFam f n l R (h', a')).stat (dlaw f) n
      ((nearFam f n l R (h', a')).inc (ecd (dlaw f) P X)) =
      ∑ j ∈ nearJ f n l R (h', a'), 1 / (n ^ 2 * h') * (dev (dlaw f) (cell h' a' j) X ^ 2 -
        n * (dlaw f).real (cell h' a' j) * (1 - (dlaw f).real (cell h' a' j))) := Fam.stat_ecd hgood X
  rw [e]; exact hst

end OracleCount.RegularSecond.LineFormula
