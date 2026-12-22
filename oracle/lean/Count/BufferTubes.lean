module

public import Count.BlockPath
public import Count.LowerBlock

/-! Sufficient path conditions for a good block, in terms of increments on
the two buffers, the central and return windows, and the two exterior guards.
Use only forward increments on the left buffer. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {T A L p d γ ρ η β : ℝ} {Z : ℝ → ℝ}

/-- Uniform approximation to a linear increment of total height y. -/
def LinearTube (Z : ℝ → ℝ) (a b y δ : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, |Z (a+b*s) - Z a - s*y| ≤ δ

theorem LinearTube.at_time {a b y δ t : ℝ} (h : LinearTube Z a b y δ)
    (hb : 0 < b) (ht : t ∈ Icc a (a+b)) :
    |Z t - Z a - (t-a)/b*y| ≤ δ := by
  have hs : (t-a)/b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hb.le, (div_le_one hb).mpr (by linarith only [ht.2])⟩
  have he : a+b*((t-a)/b) = t := by field_simp; ring
  simpa only [he] using h _ hs

structure BufferTubes (Z : ℝ → ℝ) (T A L p d γ : ℝ) : Prop where
  left : 0 ≤ p-4*L
  right : p+2*d+4*L ≤ T
  before : LinearTube Z (p-4*L) (4*L) 0 (γ/8)
  back : LinearTube Z (p+d) d (Z p - Z (p+d)) (γ/4)
  after : LinearTube Z (p+2*d) (4*L) 0 (γ/4)
  guardL : ∀ t ∈ Icc 0 (p-4*L), |Z t - Z (p-4*L)| ≤ A + (p-4*L-t)
  guardR : ∀ t ∈ Icc (p+2*d+4*L) T, |Z t - Z (p+2*d+4*L)| ≤ A + (t-(p+2*d+4*L))

theorem BufferTubes.outer (b : BufferTubes Z T A L p d γ) (hL : 0 < L)
    {t : ℝ} (ht : t ∈ Icc (p-4*L) p ∨ t ∈ Icc (p+2*d) (p+2*d+4*L)) :
    |Z t - Z p| ≤ γ/2 := by
  rcases ht with ht|ht
  · have he : p-4*L+4*L = p := by ring
    have hx := b.before.at_time (t := t) (by positivity) (by rwa [he])
    have hp := b.before.at_time (t := p) (by positivity)
      (by rw [he]; exact ⟨by linarith,le_rfl⟩)
    simp only [mul_zero,sub_zero] at hx hp
    refine (abs_sub_le _ (Z (p-4*L)) _).trans ?_
    rw [abs_sub_comm (Z (p-4*L))]
    linarith only [hx,hp,abs_nonneg (Z p - Z (p-4*L))]
  · have he : Z (p+d+d*1) - Z (p+d) - 1*(Z p - Z (p+d)) = Z (p+2*d) - Z p := by
      rw [show p+d+d*1 = p+2*d by ring]
      ring
    have hp := b.back 1 (right_mem_Icc.mpr zero_le_one)
    rw [he] at hp
    have hx := b.after.at_time (by positivity) ht
    simp only [mul_zero,sub_zero] at hx
    exact (abs_sub_le _ (Z (p+2*d)) _).trans (by linarith only [hx,hp])

theorem BufferTubes.envelope (b : BufferTubes Z T A L p d γ)
    (hL : 0 < L) (hd : 0 < d) (hγ : γ ≤ 1) (hA : 0 ≤ A)
    (hw : ∀ t ∈ Icc p (p+d), |Z t - Z p| ≤ 129)
    {z t : ℝ} (hz : z ∈ Icc (p-4*L) (p+2*d+4*L)) (ht : t ∈ Icc (0:ℝ) T) :
    |Z t - Z p| ≤ A+130 + |t-z| := by
  have ha := abs_nonneg (t-z)
  rcases le_total t (p-4*L) with h|h
  · refine (abs_sub_le _ (Z (p-4*L)) _).trans ?_
    have he := b.outer hL (.inl (left_mem_Icc.mpr (by linarith)))
    linarith only [he,b.guardL t ⟨ht.1,h⟩,hz.1,hγ,neg_le_abs (t-z)]
  rcases le_total (p+2*d+4*L) t with h'|h'
  · refine (abs_sub_le _ (Z (p+2*d+4*L)) _).trans ?_
    have he := b.outer hL (.inr (right_mem_Icc.mpr (by linarith)))
    linarith only [he,b.guardR t ⟨h',ht.2⟩,hz.2,hγ,le_abs_self (t-z)]
  by_cases ho : t ≤ p ∨ p+2*d ≤ t
  · have he := b.outer hL (ho.imp (fun ht => ⟨h,ht⟩) (fun ht => ⟨ht,h'⟩))
    linarith only [he,hγ,hA,ha]
  push Not at ho
  rcases le_total t (p+d) with hc|hc
  · linarith only [hw t ⟨ho.1.le,hc⟩,hA,ha]
  let s := (t-(p+d))/d
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hc) hd.le
  have hs' : s ≤ 1 := (div_le_one hd).mpr (by linarith [ho.2])
  have hb := b.back.at_time (t := t) hd ⟨hc,by linarith [ho.2]⟩
  have hval := hw (p+d) (right_mem_Icc.mpr (by linarith))
  have he : Z t - Z p = (Z t - Z (p+d) - s*(Z p - Z (p+d))) +
      (1-s)*(Z (p+d) - Z p) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs')]
  have hmul := mul_le_mul_of_nonneg_left hval (sub_nonneg.mpr hs')
  linarith only [hb,hmul,hs,ha,hA,hγ]

/-- One jump of slack makes the right-continuous path conditions valid
at every candidate knot, including data-dependent knots at observations. -/
theorem BufferTubes.good (b : BufferTubes (blockCenter X T) T A L p d γ)
    (a : BufferParams η (A+131) L d ρ γ)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hj : 1/T ≤ γ/2) (hA : 0 ≤ A)
    (hi : Function.Injective (sampleTimes n X).2) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hg : GoodCrossings η β (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X))) :
    GoodBlock X T (A+131) L d γ η β p := by
  have hL : 0 < L := by linarith only [a.wide,hA]
  have hγ : γ ≤ 1 := by
    have hr : ρ ≤ 1 := by linarith only [a.small,a.hd1]
    linarith only [a.flat,pow_le_pow_left₀ a.fine.le hr 2]
  have err (x) (hx' : x ∈ Icc (0:ℝ) 1) :
      |empZ X T (blockCenter X T p) x| ≤ γ/2 + |blockCenter X T (T*cdf x) - blockCenter X T p| :=
    by
      rw [← sub_le_iff_le_add]
      exact (abs_sub_abs_le_abs_sub _ _).trans ((empZ_close hT hn hi hx hx').trans hj)
  refine ⟨⟨b.left,b.right,?_,?_⟩,hg⟩
  · intro x hx' ho
    linarith only [err x hx',b.outer hL ho]
  · intro z hz x hx'
    have ht : T*cdf x ∈ Icc (0:ℝ) T := by
      have h₁ := (time_width hT le_rfl hx'.1 hx'.2).1
      have h₂ := (time_width hT hx'.1 hx'.2 le_rfl).1
      rw [show cdf 0 = 0 by norm_num [cdf]] at h₁
      rw [show cdf 1 = 1 by norm_num [cdf]] at h₂
      constructor <;> linarith only [h₁,h₂,mul_nonneg hT.le hx'.1,
        mul_nonneg hT.le (sub_nonneg.mpr hx'.2)]
    have hw := blockCenter_bound hT hn a.hd a.hd1 hi hg
    linarith only [err x hx',b.envelope hL a.hd hγ hA hw hz ht,hγ]

end OracleCount
