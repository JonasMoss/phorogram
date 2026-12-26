module
public import Penalised.FastOuterTile
public import Penalised.FastOuterNoise
public import Penalised.FastScanActual
import Mathlib.Tactic

/-! A common score witness for the two deterministic local tests in
the scan squeeze. The proxy coefficient and mark width come from the
actual empirical interface, even when its choice uses the whole sample. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterLocal
open Real Set ScanTest ScanObserved ScanBlocks ScanCellScale
open OracleCount.Penalised.Local

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W U : Path} {f g : ℝ → ℝ}
  {o T L t τ ξ H K d y h l r α z v σ a u p q w R J M a₀ hi ρ η : ℝ}
  {δ₀ S₀ b₀ V Q P C ε x δ e tol lo up B s : ℝ}

/-- The specialization of the simultaneous score test to one sample,
the two motion paths and the endpoint correction. -/
def Tests (X : Fin n → ℝ) (W U : Path) (y h τ α z v σ a ξ L d M x ε : ℝ) : Prop :=
  ∀ o T l r, 0 ≤ o → o+T+1/L^6 ≤ τ →
    -M ≤ l → r ≤ M → 0 ≤ y+h*l → y+h*r ≤ 1 →
    l+d ≤ o → o+T+1/L^6+d ≤ r → ∀ cost,
    Approx (table X W T α z v σ y h l r o a ((ξ-W τ)/τ) L cost) L x o ε U

open GeneralPilot HaarRisk ScanPhysical ScanHungarian

theorem of_actual {I : Finset (Fin n)} {F : ℝ → ℝ} {c : ℝ}
    {s : ScanPooled.Setup f F y h τ σ C c L n} {ω : Space I}
    (tests : ScanActual.Tests s I ω α d M x ε) :
    let X := ScanPooled.readout f y h τ I ω
    let W := ScanTransfer.pair s.mesh τ ω.2
    let v := ext f y
    let ξ := ScanTransfer.fluct I.card σ (n*h*v) (n*ScanDensityClock.mass (ext f) y h τ)
    Tests X W.1 W.2 y h τ α (ScanBlocks.threshold L x 0) v σ (|F y|/√v) ξ L d M x ε :=
  tests

/-- The scan coordinate t is in tile units, while s and u are physical
endpoints. Equality means that no short is present. -/
def Witness (W U : Path) (L x o T t h s u e tol lo up : ℝ) : Prop :=
  ∃ i : Time T, o+i.val = t ∧ ∃ k : ℝ, ∃ S : Scores T,
    Approx S L x o e U ∧ Compared S.proxy (ScanOutside.core o T W) L k e i ∧
    0 ≤ k ∧ lo ≤ k ∧ k ≤ up ∧
    (u = s → Near S L tol (S.empty i)) ∧
    (u ≠ s → (u-s)/h ∈ Icc (width L) (1/L^6) ∧ Near S L tol (S.marked i ((u-s)/h)))

theorem Witness.lower {c : ℝ} (hw : Witness W U L x o T t h s u e tol lo up)
    (hempty : u = s) (hc : up ≤ c) :
    ∃ i k, ∃ S : Scores T,
      Approx S L x o e U ∧ Compared S.proxy (ScanOutside.core o T W) L k e i ∧
      Near S L tol (S.empty i) ∧ 0 ≤ k ∧ k ≤ c := by
  obtain ⟨i,_,k,S,ha,hv,hk,_,hu,hn,_⟩ := hw
  exact ⟨i,k,S,ha,hv,hn hempty,hk,hu.trans hc⟩

theorem Witness.upper {c : ℝ} (hw : Witness W U L x o T t h s u e tol lo up)
    (hmark : u ≠ s) (htrim : L*(t-o) ∈ Icc B (L*T-B)) (hc : c ≤ lo) :
    ∃ i d k, ∃ S : Scores T,
      Approx S L x o e U ∧ Compared S.proxy (ScanOutside.core o T W) L k e i ∧
      Near S L tol (S.marked i d) ∧ d ∈ Icc (width L) (1/L^6) ∧
      L*i.val ∈ Icc B (L*T-B) ∧ c ≤ k := by
  obtain ⟨i,ht,k,S,ha,hv,_,hl,_,_,hn⟩ := hw
  obtain ⟨hd,hnear⟩ := hn hmark
  rw [← ht,add_sub_cancel_left] at htrim
  exact ⟨i,_,k,S,ha,hv,hnear,hd,htrim,hc.trans hl⟩

/-- A trimming requirement stated in tile coordinates supplies the
scaled cut bounds used by the scan. -/
theorem trim {b : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (o+b) (o+T-b)) (hB : B ≤ L*b) :
    L*(t-o) ∈ Icc B (L*T-B) := by
  constructor <;> linarith only [hB,mul_le_mul_of_nonneg_left ht.1 hL,
    mul_le_mul_of_nonneg_left ht.2 hL]

private theorem near_mono {S : Scores T} {V : ℝ} (hn : Near S L δ V)
    (h : δ ≤ tol) : Near S L tol V :=
  ⟨fun i => (hn.empty i).trans (add_le_add_right h _),
    fun i d hd => (hn.marked i d hd).trans (add_le_add_right h _)⟩

/-- Joint marked and empty alternatives, allowing common deterministic
bounds for the two approximation errors and for the local tolerance. -/
theorem witness
    (S : OuterTile.Site f g X D w y h τ ρ α z v L η δ₀ S₀ p q b₀ V Q P C)
    (est : ShapeBlock.Estimates X α z v p q y a h w L R)
    (source : OuterNoise.Source X W y h τ v σ a ξ L d M H K)
    (tests : Tests X W U y h τ α z v σ a ξ L d M x ε)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hwidth : w = h*width L)
    (hM : 3*ρ ≤ M) (hleft : p ≤ y-M*h) (hright : y+M*h ≤ q)
    (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hk : ShapeBalance.coeff a₀ d J (2*M) ≤ K) (hK : 2*M ≤ K)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (ht : t ∈ Icc o (o+T))
    (c : ShapeInterface.Cut D (h/L^6) l (y+h*t) u r)
    (opt : ShapeSwap.Optimal w δ α z X l r (y+h*t) u)
    (hε : ε ≤ e) (hvar : ScanProxyLimit.bound L hi K d ≤ e) (htol : δ/v^α ≤ tol) :
    Witness W U L x o T t h (y+h*t) u e tol (a*(2*ρ-3*η)) (a*(2*ρ+3*η)) := by
  have hh := S.setup.calibrated.pos
  have hL : 1 ≤ L := by linarith only [S.setup.calibrated.level]
  have hlog := OuterDelete.log_ge S.setup
  have hτ : o+T ≤ τ := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans hend
  have ht' : t ∈ Icc 0 τ := ⟨ho.trans ht.1,ht.2.trans hτ⟩
  have hg := S.regular ht' c
  obtain ⟨h₁,h₂,hl,hr,hlong,hrong⟩ := hg.scaled hh hρ ho hend
  let A := (l-y)/h
  let B := (r-y)/h
  have hA : d ≤ -A := by linarith only [hρ,hg.before]
  have hB : τ+d ≤ B := by linarith only [hρ,hg.after]
  have h₃ : |A| ≤ M := by
    rw [abs_of_nonpos (by linarith only [hd,hA])]
    linarith only [hM,h₁]
  have h₄ : |B| ≤ M := by
    rw [abs_of_nonneg (by linarith only [hd,hB,S.time])]
    exact h₂.trans hM
  have hpl : p ≤ l := by
    have hx := (le_div_iff₀ hh).mp (abs_le.mp h₃).1
    linarith only [hleft,hx]
  have hrq : r ≤ q := by
    have hx := (div_le_iff₀ hh).mp (abs_le.mp h₄).2
    linarith only [hright,hx]
  have hls : d*h ≤ y+h*t-l := by
    have hx := (div_le_iff₀ hh).mp (show A ≤ -d by linarith only [hA])
    linarith only [hx,mul_nonneg hh.le ht'.1]
  have hrs : d*h ≤ r-u := by
    have hs' : u-(y+h*t) ≤ h/L^6 := by
      rcases c.2.2.2.2 with h|h
      · rw [h,sub_self]
        positivity
      exact h.2
    have hx := (le_div_iff₀ hh).mp hB
    have hy := mul_le_mul_of_nonneg_right
      (show t+1/L^6 ≤ τ by linarith only [hend,ht.2]) hh.le
    rw [add_mul,mul_comm (1/L^6) h,mul_one_div] at hy
    linarith only [hx,hy,hs']
  have hspan : (r-l)/h ≤ 2*M := by
    rw [show (r-l)/h = B-A by unfold A B; rw [← sub_div,sub_sub_sub_cancel_right]]
    linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2]
  let i : Time T := ⟨t-o,by constructor <;> linarith only [ht.1,ht.2]⟩
  have hi' : o+i.val = t := add_sub_cancel ..
  have hpos : y+h*t = y+h*(o+i.val) := by rw [hi']
  have hc (j : Time T) : o+j.val ∈ Icc o (o+T) :=
    ⟨le_add_of_nonneg_right j.property.1,add_le_add_right j.property.2 o⟩
  have hnoise (j : Time T) :
      |ScanTest.noise (ScanOutside.core o T W) o (W o) ((ξ-W τ)/τ) j| ≤ H*√(log L) := by
    rw [noise_eq]
    exact source.bridge _ ⟨ho.trans (hc j).1,(hc j).2.trans hτ⟩
  have hosc (j : Time T) :
      |ScanOutside.core o T W j - ScanOutside.core o T W i| ≤ K/2*√(duration L * log L) := by
    have he : ScanOutside.core o T W j - ScanOutside.core o T W i = W (o+j.val)-W t := by
      change ScanGaussian.advance o W j.val - ScanGaussian.advance o W i.val = _
      simp [ScanGaussian.advance,max_eq_left j.property.1,max_eq_left i.property.1,hi']
    rw [he]
    exact (source.osc ho hT hτ ht _ (hc j)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,hH']) (sqrt_nonneg _))
  have cmp := ShapeCore.core_compared (i := i) est S.fit S.height hh hL hlog ha ha' hhi
    hd hw hcut hpl hrq c hls hrs hspan hJ hR hk hK hpos
    (by linarith only [hA,ho]) (by linarith only [hB,hτ])
    hH (by linarith only [hH']) (source.anchor _ (hA.trans (neg_le_abs _)) h₃)
    (source.anchor _ ((show d ≤ B by linarith only [S.time,hB]).trans (le_abs_self _)) h₄)
    hnoise hT source.slope hosc 0
  have happrox := tests o T A B ho hend (by linarith only [hM,h₁]) (h₂.trans hM)
    (by rw [show A = (l-y)/h from rfl,hl]; exact S.setup.left.trans hpl)
    (by rw [show B = (r-y)/h from rfl,hr]; exact hrq.trans S.setup.right) hlong hrong 0
  have hmin : width L ≤ ρ/2 :=
    le_of_mul_le_mul_left (hwidth.ge.trans S.small) hh
  have hn := near_mono (ShapeCore.core_near (σ := σ) (a := a) hg S.setup.width hh
    hwidth.le hmin ho hend S.height opt W ((ξ-W τ)/τ) 0) htol
  let scores := table X W T α z v σ y h A B o a ((ξ-W τ)/τ) L 0
  obtain ⟨hlo,hup⟩ := abs_le.mp hg.span
  have ha₁ := (ha.trans_le ha').le
  refine ⟨i,hi',a*(B-A),scores,⟨fun j => (happrox.empty j).trans hε,
    fun j q hq => (happrox.marked j q hq).trans hε⟩,fun j => (cmp j).trans hvar,
    mul_nonneg ha₁ (by linarith only [hA,hB,S.time,hd]),
    mul_le_mul_of_nonneg_left (by linarith only [hlo]) ha₁,
    mul_le_mul_of_nonneg_left (by linarith only [hup]) ha₁,?_,?_⟩
  · intro heq
    subst u
    simpa only [scores,A,B,table,ScanPower.scores,ShapeSwap.value,ite_true,hpos.symm,
      zero_add,add_assoc,mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hn
  intro hne
  have hm := opt.fits.middle.resolve_left hne
  refine ⟨⟨(le_div_iff₀ hh).mpr (by linarith only [hwidth,hm]),
    (div_le_iff₀ hh).mpr ((c.short hne).2.trans_eq (by ring))⟩,?_⟩
  have hend' : y+h*(o+i.val+(u-(y+h*t))/h) = u := by
    rw [mul_add,mul_div_cancel₀ _ hh.ne']
    linarith only [hpos]
  simp only [scores,A,B,table,ScanPower.scores,hend',hpos.symm,mul_div_cancel₀ _ hh.ne',add_sub_cancel]
  simpa only [table,ScanPower.scores,ShapeSwap.value,ite_eq_right hne,add_assoc,
    mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hn

end OracleCount.Penalised.Extreme.Fast.OuterLocal
