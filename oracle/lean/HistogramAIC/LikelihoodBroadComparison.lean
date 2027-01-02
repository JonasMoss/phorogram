module
public import HistogramAIC.LikelihoodBroadMoment
public import HistogramAIC.LikelihoodBroadDerivative
import Mathlib.Tactic

/-! Broad likelihood derivative compared with the centered bin gap.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad


variable {n c K : ℕ} {X : Sample n} {a b l r J U E s : ℝ} {v : Map}

def remainder (X : Sample n) (v : ℝ → ℝ) (l z : ℝ) :=
  (v z-v l)*density z + discrepancy X l z/n

def localError (n c : ℕ) (J L w E : ℝ) := 4*E + (noise n c J + 2*(noise n c J/L))*w

variable [NeZero n]

theorem Window.remainder_le (w : Window X a b J) (hc : binCount X a b ≤ c)
    (ha : a ≤ l) (hb : r ≤ b)
    (approx : ∀ t ∈ Icc l r, |v s t-centered X a b t| ≤ E)
    {z : ℝ} (hz : z ∈ Icc l r) :
    |remainder X (v s) l z| ≤ localError n c J (b-a) (r-l) E := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hl := hz.1.trans hz.2
  have hv := w.val_le ⟨ha,hl.trans hb⟩ hc
  have ht := w.val_le ⟨w.lt.le,le_rfl⟩ hc
  have hL := sub_pos.mpr w.lt
  have he : (value X a z-value X a l)*density z =
      -(discrepancy X l z/n) - value X a l*(z-l) := by
    have h₁ := residual_mul n (binCount X a z) a (w.left.trans (ha.trans hz.1))
    have h₂ := residual_mul n (binCount X a l) a (w.left.trans ha)
    unfold value discrepancy
    rw [sub_mul,h₁,show density z = density l+(z-l) by unfold density; ring,
      mul_add,h₂,count_add X ha hz.1,Rate.mass]
    push_cast
    field_simp
    ring
  let ε := fun t => v s t-centered X a b t
  have eq : remainder X (v s) l z =
      (ε z-ε l)*density z - (value X a l+value X a b/(b-a)*density z)*(z-l) := by
    unfold remainder ε centered
    linear_combination he
  have hd : |density z| ≤ 2 := by
    unfold density
    exact abs_le.mpr ⟨by linarith [w.left,hz.1],by linarith [w.right,hz.2]⟩
  have hw := sub_nonneg.mpr hz.1
  have hp := (abs_nonneg _).trans hv
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hw]
  apply add_le_add
  · have hu : |ε z-ε l| ≤ E+E :=
      (abs_sub _ _).trans (add_le_add (approx z hz) (approx l ⟨le_rfl,hl⟩))
    exact (mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq (by ring)
  apply mul_le_mul _ (show z-l ≤ r-l by linarith [hz.2]) hw (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_div,abs_of_pos hL,mul_comm 2]
  exact add_le_add hv (mul_le_mul (div_le_div_of_nonneg_right ht hL.le) hd
    (abs_nonneg _) (by positivity))

def obsError (X : Sample n) (v : ℝ → ℝ) (l r z : ℝ) :=
  v z/density z - v l/density r + discrepancy X l z/(n*density r^2)

theorem slope_identity (e : Bin X l r) (hl : 0 ≤ l) (v : Map) (s : ℝ) :
    slope X (fun _ => id) v l r s - linearGap X l r =
      -(n:ℝ) * relativeHeight X l r *
        (remainder X (v s) l r+(r-l)*v s l) -
        ∑ i, if X i ∈ Ioc l r then obsError X (v s) l r (X i) else 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw := sub_pos.mpr e.lt
  have hd : 0 < density r := by unfold density; linarith [e.lt]
  have ho : (∑ i, if X i ∈ Ioc l r then obsError X (v s) l r (X i) else 0) =
      (∑ i, if X i ∈ Ioc l r then v s (X i)/density (X i) else 0) -
      (binCount X l r:ℝ)*(v s l/density r) + moment X l r/(n*density r^2) := by
    unfold binCount moment
    push_cast
    rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [obsError]
  rw [ho]
  simp only [slope,id_eq,linearGap,remainder,relativeHeight,Trade.ht]
  rw [show density l = density r-(r-l) by unfold density; ring]
  field_simp
  ring

theorem observation_error {z : ℝ} (hl : 0 ≤ l) (hz : z ∈ Ioc l r)
    (speed : ∀ t ∈ Icc l r, |v s t| ≤ U)
    (h : |remainder X (v s) l z| ≤ E) :
    |obsError X (v s) l r z| ≤ 4*E+12*U*(r-l) := by
  have h₁ := speed z (Ioc_subset_Icc_self hz)
  have h₂ := speed l ⟨le_rfl,hz.1.le.trans hz.2⟩
  have hu := (abs_nonneg _).trans h₁
  have hd : 1/2 ≤ density r := by unfold density; linarith [hz.1,hz.2]
  have hf : 0 < density r := by linarith
  have hp : 0 < density z := by unfold density; linarith [hz.1]
  have hi : 1/density r^2 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have eq : obsError X (v s) l r z =
      (remainder X (v s) l z + v s l*(density z-density r))*(1/density r^2) +
      v s z*(Rate.invD z-density z/density r^2) := by
    unfold obsError remainder Rate.invD
    field_simp
    ring
  have hw : |density z-density r| ≤ r-l := by
    unfold density
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.1,hz.2]⟩
  have hc := (abs_add_le _ _).trans (add_le_add h (show
      |v s l*(density z-density r)| ≤ U*(r-l) by
    rw [abs_mul]; exact mul_le_mul h₂ hw (abs_nonneg _) hu))
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/density r^2)]
  exact (add_le_add (mul_le_mul hc hi (by positivity) ((abs_nonneg _).trans hc))
    (mul_le_mul h₁ (weight_error hl hz) (abs_nonneg _) hu)).trans_eq (by ring)

def longHeight (n K : ℕ) (J h : ℝ) := 2*error K J/(n*h)+span n K J

def compareCost (n K : ℕ) (J h U R : ℝ) :=
  let W := span n K J
  let A := longHeight n K J h
  n*A*(R+W*U) + K*(4*R+12*U*W) +
    (8*(error K J+1)*W^2 + (error K J*(2*A^2) + 2*(error K J^2+K)/n))

variable {h : ℝ}

theorem Window.compare (w : Window X a b J) (hc : binCount X a b ≤ c)
    (ha : a ≤ l) (hb : r ≤ b) (e : Bin X l r) (hk : binCount X l r ≤ K)
    (strict : ∀ i j, i < j → X j ≤ b → X i < X j)
    (hh : 0 < h) (long : h ≤ r-l) (small : longHeight n K J h ≤ 1/2)
    (approx : ∀ t ∈ Icc l r, |v s t-centered X a b t| ≤ E)
    (speed : ∀ t ∈ Icc l r, |v s t| ≤ U) :
    |slope X (fun _ => id) v l r s - binGap X l r| ≤
      compareCost n K J h U (localError n c J (b-a) (span n K J) E) := by
  let R := localError n c J (b-a) (span n K J) E
  have hj := w.level
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw := sub_pos.mpr e.lt
  have hW := w.length ha hb e.lt.le hk
  have hW' := hw.trans_le hW
  have hL := sub_pos.mpr w.lt
  have herr : 0 ≤ error K J := by unfold error; positivity
  have hn' : 0 ≤ noise n c J := by unfold noise error; positivity
  have height : heightBound n K J (r-l) ≤ longHeight n K J h := by
    unfold heightBound longHeight
    gcongr
  have hr := (w.relative_height ha hb e hk).trans height
  have hA := (abs_nonneg _).trans hr
  have hl := w.left.trans ha
  have hU := speed l ⟨le_rfl,e.lt.le⟩
  have hu := (abs_nonneg _).trans hU
  have rem (z) (hz : z ∈ Icc l r) : |remainder X (v s) l z| ≤ R := by
    apply (w.remainder_le hc ha hb approx hz).trans
    unfold R localError
    gcongr
  have hR := rem r ⟨e.lt.le,le_rfl⟩
  have hp := (abs_nonneg _).trans hR
  have hK : (binCount X l r:ℝ) ≤ K := by exact_mod_cast hk
  have hd : |discrepancy X l r| ≤ error K J := by
    unfold discrepancy
    rw [abs_sub_comm]
    exact w.err ha hb e.lt.le hk
  apply (abs_sub_le _ (linearGap X l r) _).trans
  unfold compareCost
  dsimp only
  apply add_le_add
  · rw [slope_identity e hl]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) _ (abs_nonneg _)
        (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hw]
      exact add_le_add hR (mul_le_mul hW hU (abs_nonneg _) hW'.le)
    exact (observed_bound X (f:=obsError X (v s) l r) (fun z hz =>
      observation_error hl hz speed (rem z (Ioc_subset_Icc_self hz)))).trans
        (mul_le_mul hK (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW (by positivity)))
          (by positivity) (Nat.cast_nonneg _))
  rw [abs_sub_comm]
  apply (w.linear_gap ha hb e hk strict (height.trans small)).trans
  have hs := sq_le_sq.mpr (hr.trans (le_abs_self _))
  have hs' := sq_le_sq.mpr (hd.trans (le_abs_self _))
  gcongr

open PoissonGrid Rate MeasureTheory

def longCost (n K : ℕ) (h : ℝ) :=
  let B := amplitude n
  let D := increment n
  let τ := duration n
  let J := scanLevel n
  freezeCost n K (stretch n (floorWeight n) B D τ) B τ +
    compareCost n K J h (2*B)
      (localError n (cutoff n) J (block n) (span n K J) (D+18*B*τ))

def LongComparison (n : ℕ) [NeZero n] (hd : 0 < floorWeight n) (X : Sample n) :=
  ∀ i : Fin (Pair.joins n+1),
    let Y := decode n (record i (draw n X))
    let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le hd Y
    ∀ (K : ℕ) (h : ℝ), 0 < h → longHeight n K (scanLevel n) h ≤ 1/2 →
    ∀ l r, start i ≤ l → r ≤ stop i → Bin Y l r → binCount Y l r ≤ K → h ≤ r-l →
      allowed Y (start i) (stop i) l → allowed Y (start i) (stop i) r →
      ∀ s ∈ Icc (-(duration n)) (duration n),
        |slope Y (T.motion Y) (speedAt T Y) l r s-binGap Y l r| ≤ longCost n K h

omit [NeZero n] in
theorem comparison_event : ∀ᶠ n : ℕ in atTop, ∃ h : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n h.floor_pos X ∧
        LongComparison n h.floor_pos X := by
  filter_upwards [approximation_event] with n h
  obtain ⟨hs,he⟩ := h
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨F,hF,hp,ha⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready,approx⟩ := ha X hx
  refine ⟨reg,scan,ready,?_⟩
  intro i Y T K h hh small l r hl hr e hk long a b s ht
  have hw : stop i-start i = block n := Pair.block_width i
  have w := decode_window scan (scanLevel_pos (NeZero.pos n)).le
    (show 1/(n:ℝ) ≤ stop i-start i by rw [hw]; exact hs.wide)
  have hc := w.block_cap (c:=cutoff n) (by rw [hw]; exact hs.cutoff_bound)
  have vel (t) (_ : t ∈ Icc l r) : |speedAt T Y s t| ≤ 2*amplitude n :=
    (ready i).1.velocity_bound (decoded n i _).mono ((equal_blocks _).2 i).le hs.floor_pos
      hs.short ht (T.motion Y s t)
  have est := w.compare hc hl hr e hk (decode_strict reg i) hh long small
    (E:=increment n + 18*amplitude n*duration n)
    (fun t ht' => approx i s ht t (Icc_subset_Icc hl hr ht')) vel
  rw [hw] at est
  apply (abs_sub_le _ (slope Y (fun _ => id) (speedAt T Y) l r s) _).trans
  unfold longCost
  apply add_le_add _ est
  apply (ready.freeze (h:=hs) i l r hl e.lt hr a b s ht).trans
  have ht' : 0 ≤ duration n := by linarith [ht.1,ht.2]
  unfold freezeCost
  gcongr

def longWidth (n : ℕ) := Pair.cell n 1/(2*(log n)^8)

def pathCap (n : ℕ) (W : ℝ) := 2*Pair.trialCap n (Pair.cell n W)

omit [NeZero n] in
theorem Sizes.long_width (hs : Sizes n) (g : Pair.Geometry n (Pair.joins n) (Pair.cell n 1)) :
    0 < longWidth n ∧ 16*(groupSize n:ℝ) ≤ n*longWidth n := by
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hn := hs.pos
  have hp := g.pos
  unfold longWidth
  refine ⟨by positivity,?_⟩
  have bound : 32*(log n)^8 ≤ (log n)^100 := by
    rw [show 100 = 92+8 by norm_num,pow_add]
    exact mul_le_mul_of_nonneg_right ((show 32 ≤ log n by linarith [hs.logLarge]).trans
      (le_self_pow₀ (by linarith [hs.logLarge]) (by norm_num))) (by positivity)
  have hm : (groupSize n:ℝ) ≤ (n:ℝ)*Pair.cell n 1/(log n)^100 :=
    Nat.floor_le (by positivity)
  apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 16)).trans
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left bound (mul_pos hn hp).le]

omit [NeZero n] in
theorem long_height {W : ℝ} (hW : 1 ≤ W) :
    ∀ᶠ n : ℕ in atTop, 0 < longWidth n ∧
      longHeight n (pathCap n W) (scanLevel n) (longWidth n) ≤ 1/2 := by
  filter_upwards [sizes,Pair.geometry hW,Pair.geometry le_rfl] with n hs g g₁
  obtain ⟨hp,hm⟩ := hs.long_width g₁
  refine ⟨hp,?_⟩
  have hn := hs.pos
  have hk : (pathCap n W:ℝ) ≤ n/64 := by
    unfold pathCap
    push_cast
    linarith [g.cap_bounds.2,mul_le_mul_of_nonneg_left g.small hn.le]
  have he := hs.error_le (show (pathCap n W:ℝ) ≤ 4*n by linarith)
  have hw : longWidth n ≤ 1/1024 := by
    unfold longWidth
    apply le_trans _ g₁.small
    exact div_le_self g₁.pos.le (by
      linarith [one_le_pow₀ (show 1 ≤ log n by linarith [hs.logLarge]) (n:=8)])
  unfold longHeight span
  apply le_trans (b:=1/8+1/4) _ (by norm_num)
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    linarith
  rw [div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_left hw hn.le]

theorem mass_long (hr : r ≤ 1) (h : l ≤ r)
    (large : 2*n*longWidth n ≤ Rate.mass n l r) : longWidth n ≤ r-l := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he : cdf r-cdf l ≤ 2*(r-l) := by unfold cdf; nlinarith
  unfold Rate.mass at large
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_left he hn.le]

omit [NeZero n] in
theorem long_event {W : ℝ} (hW : 1 ≤ W) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n h.floor_pos X ∧
      ∀ i : Fin (Pair.joins n+1),
        let Y := decode n (record i (draw n X))
        let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le h.floor_pos Y
        ∀ l r, start i ≤ l → r ≤ stop i → Bin Y l r → binCount Y l r ≤ pathCap n W →
          2*n*longWidth n ≤ Rate.mass n l r →
          allowed Y (start i) (stop i) l → allowed Y (start i) (stop i) r →
          ∀ s ∈ Icc (-(duration n)) (duration n),
            |slope Y (T.motion Y) (speedAt T Y) l r s-binGap Y l r| ≤
              longCost n (pathCap n W) (longWidth n) := by
  filter_upwards [comparison_event,long_height hW] with n he hh
  obtain ⟨hs,he⟩ := he
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨F,hF,hp,ha⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready,cmp⟩ := ha X hx
  refine ⟨reg,scan,ready,?_⟩
  intro i Y T l r hl hr e hk large
  exact cmp i _ _ hh.1 hh.2 l r hl hr e hk
    (mass_long (hr.trans ((equal_blocks _).1.hi i)) e.lt.le large)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
