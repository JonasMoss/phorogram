module
public import Penalised.FastSlopeSumTileSplit
import Mathlib.Tactic

/-! Width, evaluated loss and effective mark bounds simultaneous over local optimisers. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTileBound
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

def Controlled (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L x y R K : ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) (2*L), ∀ H : ℝ × ℝ → ℝ,
    (∀ e : ℝ × ℝ, x ≤ e.1 → e.2 ≤ y → h/L^6 < e.2-e.1 → |H e| ≤ L) →
    ∀ B, Trial w x y 1 (marked α p Y H) B → ∀ e ∈ B,
      e.2-e.1 < R*h ∧ (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤ K*L ∧
      PressureValue.charge γ f h L Y {e} ≤ h*K

theorem cubes (he : e.1 < e.2) (hs : e.2-e.1 ≤ 4*(R*h)) (S : Bins) :
    SlopeSumFlatCost.cubes S e ≤ S.card*(4*(R*h))^3 := by
  have hp (d : ℝ × ℝ) (_ : d ∈ S) : (portion e d.1 d.2)^3 ≤ (4*(R*h))^3 := by
    apply pow_le_pow_left₀ (le_max_right ..)
    exact le_trans (max_le (sub_le_sub (min_le_left ..) (le_max_left ..))
      (sub_nonneg.mpr he.le)) hs
  have hh := Finset.sum_le_sum hp
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact hh

def bound (M R : ℝ) (S : Bins) := M*(S.card*(4*R)^3+3)

theorem control (J : Window (ext f) g Y α l U s R w h L x y)
    (h₀ : Safe n k f α γ w h L) (hM : 0 < M)
    (hm : ∀ e, Bias.Inside e → w ≤ e.2-e.1 →
      (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤
        M*((n:ℝ)*SlopeSumFlatCost.cubes S e + ShapePacking.square (densLaw (ext f)) Y e + 1)) :
    Controlled f Y α γ w h L x y (4*R) (bound M R S) := by
  intro p hp H hH B hB e he
  obtain ⟨h₁,ht,h₂⟩ := hB.feasible.1.proper _ he
  have hi : Bias.Inside e := ⟨J.left.trans h₁,ht,h₂.trans J.right⟩
  have hw := hB.feasible.2 _ he
  have hl := J.length (by linarith [h₀.level]) h₀.fit hp hB hH
    (show (e.1,e.2) ∈ B from he)
  have hq := J.scan _ _ h₁ h₂ hw hl.le
  have hd := mul_le_mul_of_nonneg_left (cubes ht hl.le S) (Nat.cast_nonneg n)
  have ha : (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤ bound M R S*L := by
    refine (hm e hi hw).trans ?_
    unfold bound
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    unfold ShapePacking.square
    rw [← J.scale] at hq ⊢
    have hv := J.level
    rw [← J.scale] at hv
    linarith only [hv,hq,hd]
  refine ⟨by rwa [mul_assoc],ha,?_⟩
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le J.level)
  exact (SlopeSumOmit.scale h₀ hi J.scale Y).trans
    ((mul_le_mul_of_nonneg_left ha h₀.small.1.le).trans_eq (by ring))


theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ R > (0:ℝ), ∃ K > (0:ℝ), ∀ j : ℕ, ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ e ∈ S,
      ∀ x, e.1 ≤ x → x+tileWidth (W i) (V i) ≤ e.2 →
        ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
          (ScanPooled.data f (N i)).real E ≤ C/(V i)^j ∧ ∀ Y ∉ E,
          Controlled f Y α γ (A i) (W i) (V i) x (x+tileWidth (W i) (V i)) R K := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨s,hs',hsteep⟩ := AttainedGeometry.steep P hs
  obtain ⟨R,hR⟩ := SlopeSumTileSplit.size P.pos hm.ordered hs' α
  obtain ⟨M,hM,hu⟩ := SlopeSumFlatCost.constants hm P hg
  obtain ⟨_,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  have hpos := zero_lt_one.trans_le hR.large
  have hl : Tendsto (fun i => V i^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp reg.level
  refine ⟨4*R,by positivity,bound M R S,by unfold bound; positivity,fun j => ?_⟩
  obtain ⟨C,_,C₁,hC₁,hsca⟩ := SlopeSumTileScan.uniform reg hf P j
  obtain ⟨C₂,hC₂,hhei⟩ := ShapeHeight.eventual_dens reg P.pos (P.pos.trans_le hm.ordered) j
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₀,hsca,hhei,reg.cube,hl.eventually (eventually_ge_atTop (4*R))]
    with i hi hsca hhei hc hv e he x hx hy
  obtain ⟨H,hw,_⟩ := hi
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hx' := h₁.trans hx
  have hy' := hy.trans h₂
  obtain ⟨E,hE,ht,hg⟩ := hsca.2 x hx' hy'
  let F := ShapeHeight.exceptional (ext f) (N i) (A i) l U j
  obtain ⟨ht',hg'⟩ := hhei hm.dens hm.slopes
  have hF : (ScanPooled.data f (N i)).real F ≤ C₂/(N i:ℝ)^j := by
    unfold ScanPooled.data;rw [← hf.law_ext]; exact ht'
  have hL : 1 ≤ V i := by linarith [H.level]
  have hV := zero_lt_one.trans_le hL
  have hh := H.small.1
  have hw' : A i ≤ W i := by
    linarith only [hw,mul_le_mul_of_nonneg_right hL H.width.le,H.width]
  have hn : V i ≤ (N i:ℝ) := hc.symm.trans_le (mul_le_of_le_one_right
    (Nat.cast_nonneg _) (pow_le_one₀ hh.le H.small.2))
  refine ⟨E ∪ F,hE.union (ShapeHeight.exceptional_meas ..),?_,?_⟩
  · rw [add_div]
    refine (measureReal_union_le ..).trans (add_le_add ht (hF.trans ?_))
    gcongr
  intro Y hY
  have hheight := hg' Y (fun h => hY (.inr h))
  refine control (g := _) ⟨hm.dens,hm.slopes,P.pos,hm.ordered,hs',?_,hx',hy',hR,H.width,
    hw',hL,H.sample,hc,?_,?_⟩ H hM (hu H.sample hheight)
  · exact fun t ht => ⟨_,hsteep e he t (Ioo_subset_Ioo hx hy ht)⟩
  · exact fun a b h₁ h₂ hw => (hheight a b (hx'.trans h₁) (h₂.trans hy') hw).2.2
  intro a b h₁ h₂ hw hq
  refine ((hg Y (fun h => hY (.inl h))).2 a b h₁ h₂ hw (hq.trans ?_)).trans hsca.1
  linarith only [mul_le_mul_of_nonneg_right hv hh.le]

end OracleCount.Penalised.Extreme.Fast.SlopeSumTileBound
