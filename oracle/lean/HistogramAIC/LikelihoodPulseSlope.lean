module
public import HistogramAIC.LikelihoodTaperBound
import Mathlib.Tactic

/-! Sharp derivative bounds for the short cell motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Pulse
variable {n m : ℕ} {X : Sample n} {x y a b J l r t : ℝ}

variable {K : ℕ} {φ v : Map} {C B Q W : ℝ} {L R : Fin m → ℝ} {g : Rule}

theorem identity (X : Sample n) (φ v : Map) (x y t : ℝ) (hw : φ t x < φ t y) :
    slope X φ v x y t =
      -((binCount X x y:ℝ) - Rate.mass n (φ t x) (φ t y)) *
        ((v t y-v t x)/(φ t y-φ t x)) +
      (n:ℝ)*(φ t y-φ t x)/2*(v t y+v t x) -
      ∑ i, if X i ∈ Ioc x y then v t (X i)/density (φ t (X i)) else 0 := by
  have h := sub_pos.mpr hw
  unfold slope Rate.mass cdf density
  field_simp
  ring

theorem mass_change (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hs : |b-a| ≤ 1/(n:ℝ)/12) :
    |cdf b-cdf a| ≤ 1/(n:ℝ)/6 := by
  rw [show cdf b-cdf a = (b-a)*((1+b+a)/2) by unfold cdf; ring,abs_mul]
  have h : |(1+b+a)/2| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  exact (mul_le_mul hs h (abs_nonneg _) (by positivity)).trans_eq (by ring)

def rest (n K : ℕ) (J Q : ℝ) := 2*span n K J*Q + K*(2*Q/n)

variable [NeZero n]

theorem estimate (w : Window X l r J) (hx : l ≤ x) (hy : y ≤ r)
    (e : Bin X x y) (cap : binCount X x y ≤ K)
    (hm : StrictMono (φ t)) (hl : φ t l = l) (hr : φ t r = r)
    (hs : ∀ z, |φ t z-z| ≤ 1/(n:ℝ)/12)
    (hv : ∀ z, |v t z| ≤ Q/n) (hq : 0 ≤ Q) :
    |slope X φ v x y t| ≤
      (|discrepancy X x y| + 1)*(|v t y-v t x|/(φ t y-φ t x)) + rest n K J Q := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw := sub_pos.mpr (hm e.lt)
  have inside (z) (hz : z ∈ Icc x y) : z ∈ Icc (0:ℝ) 1 ∧ φ t z ∈ Icc (0:ℝ) 1 := by
    have a := hx.trans hz.1
    have b := hz.2.trans hy
    refine ⟨⟨w.left.trans a,b.trans w.right⟩,?_⟩
    exact ⟨w.left.trans (hl ▸ hm.monotone a), (hr ▸ hm.monotone b).trans w.right⟩
  have delta (z) (hz : z ∈ Icc x y) := mass_change (inside z hz).1 (inside z hz).2 (hs z)
  have he : |(binCount X x y:ℝ) - Rate.mass n (φ t x) (φ t y)| ≤ |discrepancy X x y| + 1 := by
    have d := abs_sub_le (binCount X x y:ℝ) (Rate.mass n x y) (Rate.mass n (φ t x) (φ t y))
    apply d.trans
    apply add_le_add le_rfl
    unfold Rate.mass
    rw [← mul_sub,abs_mul,abs_of_pos hn,mul_comm,← le_div_iff₀ hn]
    obtain ⟨a,b⟩ := abs_le.mp (delta x ⟨le_rfl,e.lt.le⟩)
    obtain ⟨c,d'⟩ := abs_le.mp (delta y ⟨e.lt.le,le_rfl⟩)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have len : φ t y-φ t x ≤ 2*span n K J := by
    linarith [w.length hx hy e.lt.le cap,e.width,(abs_le.mp (hs x)).1,(abs_le.mp (hs y)).2]
  have hv' : |v t y+v t x| ≤ 2*Q/n := (abs_add_le _ _).trans
    ((add_le_add (hv y) (hv x)).trans_eq (by ring))
  have hh : |(n:ℝ)*(φ t y-φ t x)/2*(v t y+v t x)| ≤ 2*span n K J*Q := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(φ t y-φ t x)/2)]
    apply (mul_le_mul_of_nonneg_left hv' (by positivity)).trans
    calc
      _ = (φ t y-φ t x)*Q := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right len hq
  have ho := observed_bound (l:=x) (r:=y) X (f:=fun z => v t z/density (φ t z))
    (B:=2*Q/n) (by
      intro z hz
      have hd : 1/2 ≤ density (φ t z) := by
        unfold density
        linarith [(inside z (Ioc_subset_Icc_self hz)).2.1]
      have hp : 0 < density (φ t z) := by linarith
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      rw [mul_div_assoc]
      linarith [hv z,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ Q/(n:ℝ))])
  rw [identity X φ v x y t (hm e.lt)]
  apply (abs_sub _ _).trans
  unfold rest
  rw [← add_assoc]
  apply add_le_add _ (ho.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)))
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_div,abs_of_pos hw]
  exact add_le_add (mul_le_mul_of_nonneg_right he (by positivity)) hh


theorem velocity (w : Window X l r J) (lay : Rule.Layout L R l r) (g : Rule) (t z : ℝ) :
    |g.field X l r L R (g.path X L R l r) t z| ≤ radius g.cap/n :=
  cells_le (c:=g.candidates X L R (g.path X L R l r)) (t:=t) (φ:=g.path X L R l r)
    g.pos g.large lay.sep
    (fun i => g.valid _ (w.left.trans (lay.inside i).1) ((lay.inside i).2.trans w.right)) z

theorem basic (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (hx : l ≤ x) (hy : y ≤ r)
    (e : Bin X x y) (cap : binCount X x y ≤ K) :
    let φ := g.path X L R l r
    let v := g.field X l r L R φ
    |slope X φ v x y t| ≤
      (|discrepancy X x y| + 1)*(|v t y-v t x|/(φ t y-φ t x)) + rest n K J (radius g.cap) := by
  obtain ⟨hl,hr,_⟩ := Rule.Layout.ends g X L R l r lay t
  exact estimate (φ:=g.path X L R l r) (v:=g.field X l r L R (g.path X L R l r))
    (t:=t) w hx hy e cap ((g.transport X L R l r).mono X t) hl hr (shift w lay bud ht)
    (velocity w lay g t) (radius_nonneg g.large)

theorem all_bins (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (hc : RegularTaper C)
    (hB : 2 ≤ B) (hP : log (2*g.cap) ≤ B) (hj : 1 ≤ J)
    (hx : l ≤ x) (hy : y ≤ r) (e : Bin X x y) (cap : binCount X x y ≤ K) :
    let φ := g.path X L R l r
    |slope X φ (g.field X l r L R φ) x y t| ≤ 402*C*B*J + rest n K J (radius g.cap) := by
  let φ := g.path X L R l r
  let v := g.field X l r L R φ
  have hm : StrictMono (φ t) := (g.transport X L R l r).mono X t
  have hw := sub_pos.mpr (hm e.lt)
  have h₁ : |discrepancy X x y| *(|v t y-v t x|/(φ t y-φ t x)) ≤ 400*C*B*J :=
    leading w lay bud ht hc hB hP hj hx hy e
  have h₂ : |v t y-v t x| ≤ 2*(C*B*|φ t y-φ t x|) := (field w lay bud ht hc hB hP y x).1
  rw [abs_of_pos hw,← mul_assoc] at h₂
  apply (basic w lay bud ht hx hy e cap).trans
  apply add_le_add_left
  have hC : 0 < C := by linarith [hc.1]
  have hb : 0 < B := by linarith
  change (|discrepancy X x y| + 1)*(|v t y-v t x|/(φ t y-φ t x)) ≤ _
  linarith [(div_le_iff₀ hw).mpr h₂,mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ C*B)]

def far (n K : ℕ) (J Q : ℝ) :=
  (error K J + 1)*(4*Q/n/longWidth n) + rest n K J Q

theorem long (w : Window X l r J) (lay : Rule.Layout L R l r) (bud : Budget g n)
    (ht : t ∈ Icc (-(duration n)) (duration n)) (hw : 0 < longWidth n)
    (hx : l ≤ x) (hy : y ≤ r) (e : Bin X x y) (cap : binCount X x y ≤ K)
    (h : 2*n*longWidth n ≤ Rate.mass n x y) :
    let φ := g.path X L R l r
    |slope X φ (g.field X l r L R φ) x y t| ≤ far n K J (radius g.cap) := by
  let φ := g.path X L R l r
  let v := g.field X l r L R φ
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hl : longWidth n ≤ y-x := by
    have hu : cdf y-cdf x ≤ 2*(y-x) := by unfold cdf; nlinarith [e.lt,w.right]
    unfold Rate.mass at h
    apply le_of_mul_le_mul_left _ hn
    linarith [mul_le_mul_of_nonneg_left hu hn.le]
  have ha : |φ t x-x| ≤ 1/(n:ℝ)/12 := shift w lay bud ht x
  have hb : |φ t y-y| ≤ 1/(n:ℝ)/12 := shift w lay bud ht y
  have len : longWidth n/2 ≤ φ t y-φ t x := by
    linarith [e.width,(abs_le.mp ha).2,(abs_le.mp hb).1]
  have hd : |discrepancy X x y| ≤ error K J := by
    rw [discrepancy,abs_sub_comm]
    exact w.err hx hy e.lt.le cap
  have hv : |v t y-v t x| ≤ 2*radius g.cap/n :=
    (abs_sub _ _).trans ((add_le_add (velocity w lay g t y) (velocity w lay g t x)).trans_eq
      (by ring))
  apply (basic w lay bud ht hx hy e cap).trans
  unfold far
  apply add_le_add_left
  have hm : 0 < φ t y-φ t x := by linarith
  apply mul_le_mul (add_le_add hd le_rfl) _ (div_nonneg (abs_nonneg _) hm.le)
    (by linarith [abs_nonneg (discrepancy X x y)])
  change |v t y-v t x|/(φ t y-φ t x) ≤ _
  have hq := radius_nonneg g.large
  calc
    _ ≤ (2*radius g.cap/n)/(longWidth n/2) := by gcongr
    _ = _ := by ring


open Growth

omit [NeZero n] in
theorem radius_rate (D : ℕ) :
    Bound (fun n => radius (size n D)) 0 ((D:ℝ)+D) := by
  have h : Bound (fun n => log (2*size n D)) 0 D := by
    apply ((logPower D).scale 2).smaller
    filter_upwards [sizes] with n hs
    have hp : 1 ≤ size n D := one_le_pow₀ (by linarith [hs.logLarge] : 1 ≤ log n)
    exact ⟨log_nonneg (by linarith), (log_le_sub_one_of_pos
      (show 0 < 2*size n D by linarith)).trans (sub_le_self _ zero_le_one)⟩
  simpa only [zero_add,radius,size] using (logPower D).mul h

omit [NeZero n] in
theorem limits (hw : 1 ≤ W) (D : ℕ) :
    Tendsto (fun n => rest n (pathCap n W) (scanLevel n) (radius (size n D))) atTop (𝓝 0) ∧
    Tendsto (fun n => far n (pathCap n W) (scanLevel n) (radius (size n D))) atTop (𝓝 0) := by
  have hk := Growth.path hw
  have hq := radius_rate D
  have a := (((span_rate hk (by norm_num)).scale 2).mul hq).vanish (.inl (by norm_num))
  have b := (hk.mul ((hq.scale 2).div invSample)).vanish (.inl (by norm_num))
  have d : Tendsto (fun n => rest n (pathCap n W) (scanLevel n) (radius (size n D)))
      atTop (𝓝 0) := by simpa only [rest,add_zero] using a.add b
  have he := (Growth.err hk (by norm_num)).add ((Growth.const 1).fit (.inl (by norm_num)))
  have f := (he.mul (((hq.scale 4).div invSample).div width_inv)).vanish (.inl (by norm_num))
  exact ⟨d,by simpa only [far,add_zero] using f.add d⟩


variable {D E P F : ℕ} {ε : ℝ}

def Bounds (h : Scale n E) (D F P : ℕ) (W U ε : ℝ) (X : Sample n)
    (i : Fin (Pair.joins n+1)) :=
  let g := rule h D P (price n F)
  let φ := g.path X (lower E i) (upper E i) (start i) (stop i)
  let v := g.field X (start i) (stop i) (lower E i) (upper E i) φ
  ∀ x y, start i ≤ x → y ≤ stop i → Bin X x y → binCount X x y ≤ pathCap n W →
    ∀ t ∈ Icc (-(duration n)) (duration n),
      |slope X φ v x y t| ≤ U ∧
      (2*n*longWidth n ≤ Rate.mass n x y → |slope X φ v x y t| ≤ ε) ∧
      (Activation.active h D F P X i x y → |slope X φ v x y t-binGap X x y| ≤ ε)

omit [NeZero n] in
theorem log_cap (hs : Witness.Size n) (D : ℕ) :
    2 ≤ (D+5:ℝ)*log (log n) ∧
    log (2*size n (D+4)) ≤ (D+5:ℝ)*log (log n) := by
  have hl := hs.loglog
  have hp := log_pos hs.base.sample
  unfold size
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  constructor
  · nlinarith [Nat.cast_nonneg (α:=ℝ) D]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

omit [NeZero n] in
theorem uniform (hW : 1 ≤ W) (D E P : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (h : Scale n E) (F : ℕ) (X : Sample n) (i : Fin (Pair.joins n+1)),
        Window X (start i) (stop i) (scanLevel n) →
        Bounds h D F P W (A*log n*log (log n)) ε X i := by
  obtain ⟨C,hc⟩ := regular
  have hC : 0 < C := by linarith [hc.1]
  refine ⟨4824*C*(D+5)+1,by positivity,?_⟩
  intro ε he
  obtain ⟨hr,hf⟩ := limits hW (D+4)
  filter_upwards [Witness.scheduled,budgets D P E,hr.eventually (ge_mem_nhds zero_lt_one),
    hf.eventually (ge_mem_nhds he),(pulse_limit D).eventually (ge_mem_nhds he)]
    with n hs hb hu hv hz
  intro inst h F X i w
  let g := rule h D P (price n F)
  have bud : Budget g n := hb h (price n F)
  have lay := layout (E:=E) i
  have hj := hs.base.level
  have hn := hs.base.pos
  have hl := log_pos hs.base.sample
  have hw : 0 < longWidth n := by unfold longWidth Pair.cell scale root factor; positivity
  obtain ⟨hB,hP⟩ := log_cap hs D
  intro x y hx hy e cap t ht
  refine ⟨(all_bins w lay bud ht hc hB hP hj.1 hx hy e cap).trans ?_,
    fun mass => (long w lay bud ht hw hx hy e cap mass).trans hv,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hj.2
      (show 0 ≤ 402*C*((D+5:ℝ)*log (log n)) from mul_nonneg (by positivity) (by linarith))
    have h2 : 1 ≤ log n * log (log n) :=
      one_le_mul_of_one_le_of_one_le (by linarith [hs.base.logLarge]) (by linarith [hs.loglog])
    change rest n (pathCap n W) (scanLevel n) (radius g.cap) ≤ 1 at hu
    linarith only [h1,h2,hu]
  rintro ⟨_,_,j,k,b,rfl,rfl,init⟩
  exact (init.path_error (i:=b) lay bud.1 bud.2 w.left w.right ht).trans hz

end Pulse
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
