module

public import GridH1.ZeroEnergy
public import GridH1.EdgePack
public import GridH1.RunHeights

/-! One affine occupation budget for both ends of a whole run.
The two outer knots fix the chord, including for nonmonotone fits. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G m K : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {l r t δ w b A B R v lo hi : ℝ}

theorem run_chord_error (part : PartitionOn (OnGrid G) P) (hx : ∀ i, 0 ≤ X i)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (kl : IsKnot P l) (kr : IsKnot P r)
    (osc : ∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, |histogram X P x - histogram X P y| ≤ δ)
    (ht : t ∈ Icc l r) :
    |fittedCDF X l r t - (∫ z in (0:ℝ)..t, histogram X P z)| ≤ δ*min (t-l) (r-t) := by
  have el := part.at_knot hx ⟨hl,hlr.le.trans hr⟩ kl
  have er := part.at_knot hx ⟨hl.trans hlr.le,hr⟩ kr
  have ho (x) (h : x ∈ Ioo l r) : |histogram X P x - sampleHeight X l r| ≤ δ := by
    have a := partition_increment part hl hlr.le hr (fun y hy => osc y hy x h)
    rw [el,er,abs_sub_comm] at a
    rw [sampleHeight,sampleMass_eq _ hlr.le,← mul_le_mul_iff_left₀ (sub_pos.mpr hlr),
      show ∀ z : ℝ, |z| *(r-l) = |z*(r-l)| from fun z => by rw [abs_mul,abs_of_pos (sub_pos.mpr hlr)],
      sub_mul,div_mul_cancel₀ _ (sub_pos.mpr hlr).ne']
    exact a
  rw [mul_min_of_nonneg _ _ (le_trans (abs_nonneg _)
    (ho ((l+r)/2) ⟨by linarith,by linarith⟩))]
  apply le_min
  · have a := partition_increment part hl ht.1 (ht.2.trans hr)
      (fun x h => ho x ⟨h.1,h.2.trans_le ht.2⟩)
    rw [el,abs_sub_comm] at a
    unfold fittedCDF
    convert a using 2
    ring
  · have a := partition_increment part (hl.trans ht.1) ht.2 hr
      (fun x h => ho x ⟨ht.1.trans_lt h.1,h.2⟩)
    rw [er] at a
    have eq : sampleHeight X l r*(r-l) = leftCDF X r-leftCDF X l := by
      rw [sampleHeight,sampleMass_eq _ hlr.le,div_mul_cancel₀ _ (sub_pos.mpr hlr).ne']
    unfold fittedCDF
    convert a using 2
    linarith only [eq]

theorem run_edge_count (part : PartitionOn (OnGrid G) P)
    (hA : 0 < A) (hl : A ≤ l) (hr : r ≤ B) (hB : B ≤ 1)
    (hlr : l < r) (kl : IsKnot P l) (kr : IsKnot P r)
    (gl : OnGrid G l) (gr : OnGrid G r)
    (hn : 0 < n) (hg : 0 < G) (hx : Reg f X) (hc : Counted f G X)
    (osc : ∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, |histogram X P x - histogram X P y| ≤ δ)
    (cost : n*δ*w ≤ b)
    (bound : ∀ a ≤ G, ∀ d ≤ G, ∀ p ≤ n, ∀ q ≤ n,
        hitTotal (window G G a w) (clockProbe (spotClock f A B G) (2*b)
          (edgeLine G G a d p q)) (times f X) ≤ K)
    (S : Finset ℕ) (sites : ∀ i ∈ S, let x := (i:ℝ)/G
      x ∈ Icc l r ∧ min (x-l) (r-x) ≤ w ∧ |drift X P x| ≤ b) :
    S.card ≤ 2*K := by
  have hd : 0 ≤ δ := le_trans (abs_nonneg _) (osc ((l+r)/2) ⟨by linarith,by linarith⟩
    ((l+r)/2) ⟨by linarith,by linarith⟩)
  refine (Finset.card_le_card ?_).trans
    (edgeHitsRadius_card hA hl hr hlr gl gr hn hg hx hc bound)
  intro i hi
  obtain ⟨ht,hew,hz⟩ := sites i hi
  have h1 := run_chord_error part (fun j => (hx.mem j).1.le) (hA.le.trans hl) (hr.trans hB)
    hlr kl kr osc ht
  have h2 := (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hew hd)) (Nat.cast_nonneg n))
  rw [← mul_assoc (n:ℝ) δ] at h2
  have he := h2.trans cost
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_mul] at he
  have hle := (div_le_one (by positivity : (0:ℝ) < G)).mp (ht.2.trans (hr.trans hB))
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (by exact_mod_cast hle)),ht,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_sub_comm _ r,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact min_le_iff.mp hew
  · unfold drift at hz
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

/-- Simultaneous over all fitted partitions and runs for fixed window
and drift radius. No restriction on the number of bins in a run. -/
def RunEdges (X : Fin n → ℝ) (G : ℕ) (A B w b : ℝ) (K : ℕ) : Prop :=
  ∀ P, PartitionOn (OnGrid G) P → ∀ l r δ : ℝ,
    A ≤ l → r ≤ B → l < r → IsKnot P l → IsKnot P r → OnGrid G l → OnGrid G r →
    (∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, |histogram X P x - histogram X P y| ≤ δ) →
    n*δ*w ≤ b → ∀ S : Finset ℕ, (∀ i ∈ S, let x := (i:ℝ)/G
      x ∈ Icc l r ∧ min (x-l) (r-x) ≤ w ∧ |drift X P x| ≤ b) → S.card ≤ 2*K

theorem run_edges_probability (hf : Dens f g) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → G ≤ n^2 →
      ∀ w b : ℝ, 0 < b →
      (iidLaw (densLaw f) n).real {X | ¬ RunEdges X G A B w b
        (edgeBudget C n G ⌈2*w*G⌉₊ (logBudget n) (2*b))} ≤ ε := by
  have := hf.prob
  obtain ⟨C,hC,event⟩ := edge_event_radius hf spot hA hB
  refine ⟨C,hC,fun ε hε => ?_⟩
  filter_upwards [event ε hε,eventually_gt_atTop 0] with n hn hn0 G hg up w b hb
  obtain ⟨E,prob,lines⟩ := hn G G up hg w (2*b) (by positivity)
  refine le_trans ?_ prob
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hf.reg n,offTimes_ae hf n G] with X hx off
  intro bad hX
  exact bad fun P part l r δ hl hr hlr kl kr gl gr osc cost =>
    run_edge_count part hA hl hr hB.le hlr kl kr gl gr hn0 hg hx (off.counted hf) osc cost (lines X hX)

theorem inner_bin (seq : GridSeq P G m s) (part : PartitionOn (OnGrid G) P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) {x : ℝ}
    (hx : x ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ histogram X P x = seqHeight X G s k := by
  have hr : (s (j+1):ℝ)/G ≤ 1 := (part.proper _ (seq.mem j hj)).2.2
  obtain ⟨e,he,hxe⟩ := part.covers x ⟨le_trans (by positivity) hx.1,hx.2.trans_le hr⟩
  obtain ⟨k,hk,rfl⟩ := seq.all e he
  refine ⟨k,?_,?_,part.histogram_eq X he hxe⟩
  · by_contra! h
    have h1 := seq.le_of_le (show k+1 ≤ i from h) (hij.trans hj.le)
    exact hxe.2.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast h1)
      (Nat.cast_nonneg (α := ℝ) G)).trans hx.1)
  · by_contra! h
    have h1 := seq.le_of_le (show j+1 ≤ k from h) hk.le
    exact hx.2.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast h1)
      (Nat.cast_nonneg (α := ℝ) G)).trans hxe.1)

theorem RunPoints.band_oscillation
    (seq : GridSeq P G m s) (fit : GridFit f X G P) (p : RunPoints f G m s u)
    (hf : Dens f g) (hn : 0 < n) (hg : 0 < G)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m)
    (bi : GridMiddle.band ((n:ℝ)/G) R v (binHeight X G s i))
    (bj : GridMiddle.band ((n:ℝ)/G) R v (binHeight X G s j))
    (gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4)
    (x : ℝ) (hx : x ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G))
    (y : ℝ) (hy : y ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G)) :
    |histogram X P x - histogram X P y| ≤
      v+((∫ z in u i..u j, |g z|)-|f (u j)-f (u i)|) := by
  obtain ⟨k,hik,hkj,ex⟩ := inner_bin (X := X) seq fit.1 hij hj hx
  obtain ⟨t,hit,htj,ey⟩ := inner_bin (X := X) seq fit.1 hij hj hy
  rw [ex,ey]
  have h := (p.band_run seq fit hf hn hg hij hj bi bj gap).2
  rcases le_total t k with ht|ht
  · exact h t k hit ht hkj
  · rw [abs_sub_comm]
    exact h k t hik ht htj

theorem RunEdges.band (event : RunEdges X G A B w b K)
    (seq : GridSeq P G m s) (fit : GridFit f X G P) (p : RunPoints f G m s u)
    (hf : Dens f g) (hn : 0 < n) (hg : 0 < G)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m)
    (hl : A ≤ (s i:ℝ)/G) (hr : (s (j+1):ℝ)/G ≤ B)
    (bi : GridMiddle.band ((n:ℝ)/G) R v (binHeight X G s i))
    (bj : GridMiddle.band ((n:ℝ)/G) R v (binHeight X G s j))
    (gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4)
    (cost : n*(v+((∫ z in u i..u j, |g z|)-|f (u j)-f (u i)|))*w ≤ b)
    (S : Finset ℕ) (sites : ∀ k ∈ S, let x := (k:ℝ)/G
      x ∈ Icc ((s i:ℝ)/G) ((s (j+1):ℝ)/G) ∧
      min (x-(s i:ℝ)/G) ((s (j+1):ℝ)/G-x) ≤ w ∧ |drift X P x| ≤ b) :
    S.card ≤ 2*K := by
  have hi := hij.trans_lt hj
  have hlt : (s i:ℝ)/G < (s (j+1):ℝ)/G :=
    div_lt_div_of_pos_right (by exact_mod_cast (seq.le_of_le hij hj.le).trans_lt (seq.lt j hj))
      (by positivity)
  refine event P fit.1 _ _ _ hl hr hlt (seq_knot seq fit.1 hg hi.le)
    (seq_knot seq fit.1 hg hj) (fit.1.knots _ (seq.mem i hi)).1
    (fit.1.knots _ (seq.mem j hj)).2 ?_ cost S sites
  intro x hx y hy
  exact p.band_oscillation seq fit hf hn hg hij hj bi bj gap x ⟨hx.1.le,hx.2⟩ y ⟨hy.1.le,hy.2⟩

end OracleCount.GridH1
