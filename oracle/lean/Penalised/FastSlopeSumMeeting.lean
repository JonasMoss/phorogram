module
public import Penalised.FastSlopeSumExterior
public import Penalised.FastShapeSparse
import Mathlib.Tactic

/-! Count all bins meeting the flat pieces by tiling at the pair scan cutoff. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMeeting
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss SlopeSumSelected SlopeSumTiling SlopeSumBounds SlopeSumGrid SlopeSumMask SlopeSumGaps SlopeSumMissed SlopeSumOmit LocateBudget AttainedPrice AttainedInfimum AttainedFamily SlopeSumUnion SlopeSumExterior ShapeSparse ShapePacking
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins} {Z : ℕ → ℝ}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

variable {d₀ d₁ : ℝ × ℝ}

def countFactor (l : ℝ) := ShapeAbsorb.K (ShapeSparse.budget l 0 0)

def atFlat (B : Bins) (d : ℝ × ℝ) :=
  B.filter fun e => ∃ x ∈ Ico e.1 e.2, x ∈ Ico d.1 d.2

def away (B S : Bins) := B.filter fun e => ¬onSlope S e

def Sparse (f : ℝ → ℝ) (Y : Fin n → ℝ) (B : Bins) (h L l R : ℝ) :=
  ∀ {s : Bins} {p q : (ℝ × ℝ) → ℝ}, Tiles (ext f) s p q h L 0 0 →
    Controlled (ext f) Y B s p q l 0 0 h L R

theorem one (P : Conditions f D S l U) (hd : d ∈ D) (hn : d ∉ S)
    (hh : 0 < h) (hl : 0 < L) (hs : Sparse f Y B h L l R) :
    ((atFlat B d).card:ℝ) ≤ countFactor l*(1+4/(h*L^3)+R/L) := by
  obtain ⟨ha,ht,hb⟩ := P.partition.proper _ hd
  let u := h*L^3
  have hu : 0 < u := by unfold u; positivity
  let w := min (u/4) (d.2-d.1)
  have hw : 0 < w := lt_min (by positivity) (sub_pos.mpr ht)
  obtain ⟨I,hI,hsize,hcard⟩ := SlopeSumRefine.patch (e := d) hw
    (show 4*w ≤ u by linarith [show w ≤ u/4 from min_le_left ..]) (min_le_right ..)
  have htiles : Tiles (ext f) I Prod.fst Prod.snd h L 0 0 := by
    refine ⟨?_,fun e he => ha.trans (hI.1.proper e he).1,
      fun e he => (hI.1.proper e he).2.2.trans hb,hsize,?_⟩
    · intro e he a ha hne
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rcases (hI.1.sep e he a ha).resolve_left hne with h|h
      · exact hx.2.not_ge (h.trans hy.1)
      exact hy.2.not_ge (h.trans hx.1)
    intro e he
    obtain ⟨hl,_,hr⟩ := hI.1.proper _ he
    exact Or.inr fun x hx y hy => P.flat d hd hn x (Icc_subset_Icc hl hr hx)
      y (Icc_subset_Icc hl hr hy)
  have hid : atFlat B d ⊆ meeting B I Prod.fst Prod.snd := by
    intro e he
    obtain ⟨he,x,hx,hxd⟩ := Finset.mem_filter.mp he
    obtain ⟨a,ha,h⟩ := hI.1.covers _ hxd
    exact Finset.mem_filter.mpr ⟨he,a,ha,hx.1.trans h.2.le,h.1.trans hx.2.le⟩
  have hc : ((atFlat B d).card:ℝ) ≤ (meeting B I Prod.fst Prod.snd).card :=
    by exact_mod_cast Finset.card_le_card hid
  have hv := (hs htiles).2
  have hk := ShapeAbsorb.K_pos (ShapeSparse.budget_ge P.pos (le_refl 0) 0)
  have hc' : (I.card:ℝ) ≤ 1+4/(h*L^3) := by
    exact hcard.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hu.le))
  exact hc.trans ((le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hl.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
    (hv.trans (mul_le_mul_of_nonneg_left (add_le_add hc' le_rfl) hk.le)))

theorem all (P : Conditions f D S l U) (hb : Valid w B)
    (hh : 0 < h) (hl : 0 < L) (hs : Sparse f Y B h L l R) :
    ((away B S).card:ℝ) ≤ (D \ S).card * (countFactor l*(1+4/(h*L^3)+R/L)) := by
  have hu : away B S ⊆ (D \ S).biUnion (atFlat B) := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,hn,hx⟩ := (meets_flat P (hb.1.proper _ he)).mp hn
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_sdiff.mpr ⟨hd,hn⟩,Finset.mem_filter.mpr ⟨he,hx⟩⟩
  have h₁ := (Finset.card_le_card hu).trans Finset.card_biUnion_le
  have h₂ := Finset.sum_le_sum (s := D \ S) fun d hd =>
    one P (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd).2 hh hl hs
  rw [Finset.sum_const,nsmul_eq_mul] at h₂
  exact le_trans (by exact_mod_cast h₁) h₂


theorem crude (H : Safe n k f α γ w h L) (hb : Valid w B) (S : Bins) :
    h*(((away B S).card:ℝ)*L) ≤ (n:ℝ)^3 := by
  have hi := lengths hb.1.proper (SlopeSumLoss.inside hb (Finset.Subset.refl B) H.width)
  have ht := (Finset.sum_le_sum hb.2).trans hi
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  have hm : ((away B S).card:ℝ) ≤ n := by
    have h₁ : (away B S).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast h₁)
      ((mul_le_mul_iff_left₀ H.width).mp (ht.trans H.dense))
  have hl : 0 ≤ L := by linarith [H.level]
  refine (mul_le_of_le_one_left (by positivity) H.small.2).trans ?_
  rw [pow_succ']
  exact mul_le_mul hm H.cap hl (Nat.cast_nonneg _)

theorem bound (P : Conditions f D S l U) (hb : Valid w B)
    (hh : 0 < h) (hl : 0 < L) (hs : Sparse f Y B h L l R) :
    h*(((away B S).card:ℝ)*L) ≤ (D \ S).card * countFactor l * (h*L+4/L^2 + h*R) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (all P hb hh hl hs) hl.le)
    hh.le).trans_eq ?_
  field_simp

theorem vanishes (reg : Regime atTop N V W A) (a b : ℝ) :
    Tendsto (fun i => a*(W i*V i+4/(V i)^2+b/(V i)^2)+b/(N i:ℝ)^2) atTop (𝓝 0) := by
  have hL : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp reg.level
  have hn : Tendsto (fun i => (N i:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp reg.size)
  have hs : Tendsto (fun i => W i*V i) atTop (𝓝 0) := by
    simpa only [rpow_one] using reg.h_pow zero_lt_one 1
  simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using
    (((hs.add (hL.inv_tendsto_atTop.const_mul 4)).add
      (hL.inv_tendsto_atTop.const_mul b)).const_mul a).add (hn.inv_tendsto_atTop.const_mul b)


theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ, Integrable J (ScanPooled.data f (N i)) ∧
      (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ ε ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), ∀ v ∈ Icc (98/100*V i) (2*V i), ∀ B,
        NearMax (A i) 1 (criterion α v Y) B → W i*((away B S).card*V i) ≤ J Y := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨C,hC,hE⟩ := ShapeSparse.uniform reg hm.dens hm.slopes P.pos hm.ordered ha
    0 0 le_rfl 5 1 (ℝ × ℝ)
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha (le_refl 0)
  let a := ((D \ S).card:ℝ) * countFactor l
  have hpos : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _)
    (ShapeAbsorb.K_pos (ShapeSparse.budget_ge P.pos (le_refl 0) 0)).le
  have := hm.dens.prob
  filter_upwards [hE,h₀,(vanishes reg a C).eventually (gt_mem_nhds he)] with i hi hs hx
  obtain ⟨E,hE,hp,R,hn,hR,hb,hall⟩ := hi
  obtain ⟨H,_,_⟩ := hs
  have hN : 0 < (N i:ℝ) := by exact_mod_cast (by have := H.sample;omega : 0 < N i)
  have hh := H.small.1
  have hl : 0 < V i := by linarith [H.level]
  let b := W i*V i + 4/(V i)^2
  let Z := fun Y => a*(b + W i*R Y)
  have hZ (Y) : 0 ≤ Z Y := by have := hn Y;unfold Z b;positivity
  have hi' : Integrable Z (ScanPooled.data (ext f) (N i)) :=
    ((integrable_const b).add (hR.const_mul _)).const_mul _
  let F := E.indicator (fun _ => (N i:ℝ)^3)
  have hF := (integrable_const (μ := ScanPooled.data (ext f) (N i)) ((N i:ℝ)^3)).indicator hE
  rw [show ScanPooled.data f (N i) = ScanPooled.data (ext f) (N i) by
    unfold ScanPooled.data;rw [hf.law_ext]]
  refine ⟨fun Y => Z Y + F Y,hi'.add hF,?_,?_⟩
  · unfold F
    rw [integral_add hi' hF,integral_indicator hE,setIntegral_const,smul_eq_mul]
    refine le_trans (add_le_add ?_ ?_) hx.le
    · unfold Z ScanPooled.data
      rw [integral_const_mul,integral_add (integrable_const _) (hR.const_mul _),integral_const,
        probReal_univ,one_smul,integral_const_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hpos
      refine (mul_le_mul_of_nonneg_left hb hh.le).trans_eq ?_
      norm_num
      field_simp
    · refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (N i:ℝ)^3)).trans_eq ?_
      field_simp
  filter_upwards [hall] with Y hy v hv B hfit
  unfold F
  by_cases hy' : Y ∈ E
  · rw [indicator_of_mem hy']
    exact (crude H hfit.valid S).trans (le_add_of_nonneg_left (hZ Y))
  rw [indicator_of_notMem hy',add_zero]
  exact bound P hfit.valid hh hl ((hy hy').2 hv hfit)

end OracleCount.Penalised.Extreme.Fast.SlopeSumMeeting
