import Greedy.Geometry
import Greedy.NominalReal
import Greedy.Words
import Greedy.ExpectedMiss
import Greedy.RoundingNet

/-!
# From many odd parts to coverage by actual greedy cuts

Choose a deterministic start and word separately for each grid site.
No independence between trees or between sites is required.
-/

open Filter MeasureTheory GreedyLimits GreedyGeometry GreedyDisplacement
  GreedyRounding GreedyStarts GreedyRisk
open scoped Topology
noncomputable section
namespace GreedyCoverage

structure Forest (Ω : Type) where
  rule : Ω → Rule
  bad : Set Ω
  left : ℕ → ℕ → Ω → Knot
  right : ℕ → ℕ → Ω → Knot
  pool : Ω → Set ℝ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n k : ℕ} {js : List ℕ} {F : Forest Ω} {p : Params} {a : Ω → ℕ → Site}

/-- Only accepted cuts are required. The pool can discard all forced
interior boundaries. Additional candidates are allowed. -/
structure Grows (n : ℕ) (js : List ℕ) (F : Forest Ω) : Prop where
  roots : ∀ j ∈ js, ∀ i < j, ∀ ω, ω ∉ F.bad →
    (F.rule ω).valid (F.left j i ω) ∧ (F.rule ω).valid (F.right j i ω) ∧
    (F.left j i ω).t = (i:ℝ)*scale n/j ∧
    (F.right j i ω).t - (F.left j i ω).t = scale n/j
  keeps : ∀ j ∈ js, ∀ i < j, ∀ w ω c,
    run (F.rule ω) (F.left j i ω) (F.right j i ω) w = some c →
    (F.rule ω).valid c → c.t ∈ F.pool ω

def Approximates (n k : ℕ) (p : Params) (F : Forest Ω) (a : Ω → ℕ → Site) : Prop :=
  ∀ ω, ∀ x < cells n k, (a ω x).x = (x:ℝ)*scale n/cells n k ∧
    ∀ t ∈ F.pool ω, (a ω x).e ≤ |t-(a ω x).x| + p.r

omit [MeasurableSpace Ω] in
theorem of_net (N : Ω → Net p)
    (hc : ∀ ω, ∀ t ∈ F.pool ω, ∃ s ∈ (N ω).points, |s-t| ≤ p.r)
    (hn : ∀ ω, ∀ x < cells n k, (a ω x).x = (x:ℝ)*scale n/cells n k ∧
      Nearest p (N ω) (a ω x)) :
    Approximates n k p F a := by
  intro ω x hx
  exact ⟨(hn ω x hx).1,fun _ ht => displacement p (hn ω x hx).2 (hc ω) ht le_rfl⟩

theorem one_site {L C δ : ℝ} {x D : ℕ} {q : ℕ}
    (hn : 0 < n) (hL : 512 ≤ L) (hD : 2 ≤ D) (hq : 1 ≤ q) (hC : 0 ≤ C)
    (hm : WindowMoments μ F.rule F.bad q C 512) (hg : Grows n js F)
    (ha : Approximates n k p F a)
    (hjs : ∀ j ∈ js, 0 < j ∧ L*j ≤ scale n)
    (hx : x < cells n k)
    (hsite : x ∉ GreedyNominal.farSites D (cells n k) (js.map (bandCount (band n L))))
    (hmesh : 2*L / D < p.r/2)
    (hdisp : ∀ l : ℝ, L ≤ l → 64 / √(√l) < p.r/2 ∧ 2*C/l^q < δ/2)
    (hbad : μ.real F.bad < δ/2) :
    μ.real {ω | 2*p.r < (a ω x).e} ≤ δ := by
  have hl : 0 < L := by linarith
  obtain ⟨j,hj,i,hi,hnear⟩ := GreedyNominal.witness_scaled (scale_pos hn)
    (cells_pos hn k) hD (fun j hj => band_spec hl (hjs j hj)) hx hsite
  let l := scale n / bandCount (band n L) j
  obtain ⟨hlo,hhi⟩ := widths hl (hjs j hj)
  obtain ⟨root,word,hr,_,hprob⟩ := cell_probability hm hq hC (hjs j hj).1
    (band_spec hl (hjs j hj)).2 hi (scale n) (hL.trans hlo)
    (F.left j) (F.right j) (hg.roots j hj)
  obtain ⟨hd,hf⟩ := hdisp l hlo
  refine le_trans ?_ (hprob.trans ?_)
  · refine measureReal_mono ?_
    rintro ω (hmiss : 2*p.r < (a ω x).e) ⟨c,hc,hvalid,hct⟩
    obtain ⟨hgrid,hdist⟩ := ha ω x hx
    have he := hdist c.t (hg.keeps j hj root hr word ω c hc hvalid)
    rw [hgrid,abs_sub_comm] at he
    have hm' := (div_le_div_of_nonneg_right hhi.le (Nat.cast_nonneg D)).trans hmesh.le
    have hct' := hct.trans_lt hd
    have hn' := hnear.trans_le hm'
    have ht := abs_sub_le ((x:ℝ)*scale n/cells n k) (((i:ℝ)+1/2)*l) c.t
    rw [abs_sub_comm c.t] at hct'
    linarith only [he,ht,hct',hn',hmiss]
  · linarith only [hf,hbad]

theorem tolerances (p : Params) {δ : ℝ} (hd : 0 < δ) (C : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (L : ℝ) (D : ℕ), 512 ≤ L ∧ 2 ≤ D ∧ 2*L / D < p.r/2 ∧
    ∀ l : ℝ, L ≤ l → 64 / √(√l) < p.r/2 ∧ 2*C/l^q < δ/2 := by
  have hr := half_pos p.hr
  have h1 : Tendsto (fun l : ℝ => 64 / √(√l)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).const_div_atTop _
  have h2 : Tendsto (fun l : ℝ => 2*C / l^q) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by omega : q ≠ 0)).const_div_atTop _
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((h1.eventually_lt_const hr).and (h2.eventually_lt_const (half_pos hd)))
  let L := max 512 A
  have h3 : Tendsto (fun D : ℕ => 2*L / D) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨D,hD,hD'⟩ := ((eventually_ge_atTop 2).and (h3.eventually_lt_const hr)).exists
  exact ⟨L,D,le_max_left _ _,hD,hD',fun l hl => hA l ((le_max_right _ _).trans hl)⟩


section Sequences
variable {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {law : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (law n)]
  {starts : ℕ → List ℕ} {trees : ∀ n, Forest (S n)}

structure Regular (law : ∀ n, Measure (S n)) (starts : ℕ → List ℕ)
    (trees : ∀ n, Forest (S n)) : Prop where
  grows : ∀ᶠ n in atTop, Grows n (starts n) (trees n)
  rare : Tendsto (fun n => (law n).real (trees n).bad) atTop (𝓝 0)
  windows : ∃ (q : ℕ) (C : ℝ), 1 ≤ q ∧ 0 ≤ C ∧
    ∀ᶠ n in atTop, WindowMoments (law n) (trees n).rule (trees n).bad q C 512

/-- The expected number of missed sites divided by T tends to zero.
The terminal site is fixed at the right endpoint. -/
theorem coverage (hs : Small starts) (hd : Diverse starts) (hr : Regular law starts trees)
    (k : ℕ) (p : Params) (sites : ∀ n, S n → ℕ → Site) (endpt : ∀ n, S n → Site)
    (ha : ∀ᶠ n in atTop, Approximates n k p (trees n) (sites n))
    (he : ∀ᶠ n in atTop, ∀ ω, (endpt n ω).e = 0)
    (hmeas : ∀ᶠ n in atTop, ∀ i < cells n k, MeasurableSet {ω | 2*p.r < (sites n ω i).e}) :
    Tendsto (fun n => ∫ ω, total n ((List.range (cells n k)).map (sites n ω) ++ [endpt n ω])
      (far p) ∂law n) atTop (𝓝 0) := by
  refine expected_miss_tendsto law (fun n => cells n k) p sites endpt
    ((eventually_gt_atTop 0).mono fun _ hn => cells_pos hn k)
    ((eventually_gt_atTop 0).mono fun _ hn => density_bound hn k) he hmeas ?_
  intro δ hδ
  obtain ⟨q,C,hq,hC,hm⟩ := hr.windows
  obtain ⟨L,D,hL,hD,hmsh,hdisp⟩ := tolerances p hδ C hq
  have hl : 1 ≤ L := by linarith
  refine ⟨missed starts k D L, missed_limit hs hd k hD hl, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hm, hr.grows, ha, hs L (by linarith),
    hr.rare.eventually_lt_const (half_pos hδ)] with n hn hw hg ht hj hb
  intro i hi hi'
  exact one_site hn hL hD hq hC hw hg ht hj hi hi' hmsh hdisp hb

end Sequences
end GreedyCoverage
