module
public import Penalised.FastSlopeSumRunCore
public import Penalised.FastEventPhase
public import Penalised.FastRawCount
import Mathlib.Tactic

/-! Recover the collapsed interface for each retained short start and each retained long end. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountBase
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector EventRaw
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}

def accept (m : Bool) (h L : ℝ) (e : ℝ × ℝ) : Prop :=
  if m then e.2-e.1 ≤ h/L^6 else h/L^6 < e.2-e.1

def chosen (m : Bool) (h L : ℝ) (I : Set ℝ) (D : Bins) :=
  (D.filter (accept m h L)).filter fun e => EventRaw.point m e ∈ I

def trim (x h L M : ℝ) := Ioo (x+M*h) (x+tileWidth h L-M*h)

def samples (m : Bool) (h L : ℝ) (I : Set ℝ) (y : ℝ) (J : Set ℝ) (D : Bins) :=
  (chosen m h L I D).filter fun e => (EventRaw.point m e-y)/h ∈ J

theorem trim_true (x h L M : ℝ) (D : Bins) :
    chosen true h L (trim x h L M) D = SlopeSumRunTrim.core x h L M D := by
  ext e
  simp [chosen,accept,trim,EventRaw.point,SlopeSumRunTrim.core,shorts]

theorem long (hs : Separated f Y D h L p δ R T) (he : e ∈ D) (hl : h/L^6 < e.2-e.1) :
    δ*h ≤ e.2-e.1 :=
  le_of_not_gt (fun h => hl.not_ge (hs.2.2 e.1 e.2 he h).1)

/-- No two short starts or long ends are closer than the long-width floor. -/
theorem apart (hp : Piece x z D) (hs : Separated f Y D h L p δ R T)
    (ht : h/L^6 < δ*h) (he : e ∈ chosen m h L I D) (hd : d ∈ chosen m h L I D)
    (hne : e ≠ d) : δ*h ≤ |EventRaw.point m e - EventRaw.point m d| := by
  obtain ⟨heD,h₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
  obtain ⟨hdD,h₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
  cases m
  · change δ*h ≤ |e.2-d.2|
    rcases (hp.sep e heD d hdD).resolve_left hne with h|h
    · rw [abs_sub_comm]
      exact (long hs hdD h₂).trans ((sub_le_sub le_rfl h).trans (le_abs_self _))
    exact (long hs heD h₁).trans ((sub_le_sub le_rfl h).trans (le_abs_self _))
  exact SlopeSumRunPacking.spacing hp hs ht (Finset.mem_filter.mpr ⟨heD,h₁⟩)
    (Finset.mem_filter.mpr ⟨hdD,h₂⟩) hne

theorem unique (hp : Piece x z D) (hs : Separated f Y D h L p δ R T)
    (hh : 0 < h) (ht : h/L^6 < δ*h) (hτ : τ ≤ δ) (hJ : J ⊆ Ioo 0 τ) :
    (samples m h L I y J D).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he d hd
  obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
  have hb (t : ℝ) (h : (t-y)/h ∈ J) := hJ h
  obtain ⟨e₁,e₂⟩ := hb _ he'
  obtain ⟨d₁,d₂⟩ := hb _ hd'
  by_contra h
  apply (apart hp hs ht he hd h).not_gt
  rw [abs_lt]
  constructor <;> linarith only [(lt_div_iff₀ hh).mp e₁,(div_lt_iff₀ hh).mp e₂,
    (lt_div_iff₀ hh).mp d₁,(div_lt_iff₀ hh).mp d₂,mul_le_mul_of_nonneg_right hτ hh.le]

theorem short_cut (hp : Piece x z D) (hs : Separated f Y D h L p δ R T)
    (ht : h/L^6 < δ*h) (he : (a,b) ∈ D) (hshort : b-a ≤ h/L^6)
    (hl : x < a) (hr : b < z) :
    ∃ l r, ShapeInterface.Cut D (h/L^6) l a b r := by
  obtain ⟨l,hl'⟩ := SlopeSumRuns.before hp he hl
  obtain ⟨r,hr'⟩ := SlopeSumRuns.after hp he hr
  refine ⟨l,r,hl',hr',ht.trans_le ?_,ht.trans_le ?_,.inr ⟨he,hshort⟩⟩
  · exact le_of_not_gt fun h => hs.2.1 _ _ _ hl' he h (hshort.trans_lt ht)
  exact le_of_not_gt fun h => hs.2.1 _ _ _ he hr' (hshort.trans_lt ht) h

theorem long_cut (hp : Piece x z D) (hs : Separated f Y D h L p δ R T)
    (ht : h/L^6 < δ*h) (he : (a,b) ∈ D) (hlong : h/L^6 < b-a)
    (hr : b < z) (hr' : b+R*h ≤ z) :
    ∃ u r, ShapeInterface.Cut D (h/L^6) a b u r := by
  obtain ⟨u,hu⟩ := SlopeSumRuns.after hp he hr
  rcases lt_or_ge (h/L^6) (u-b) with hu'|hu'
  · exact ⟨b,u,he,hu,hlong,hu',.inl rfl⟩
  obtain ⟨r,h'⟩ := SlopeSumRuns.after hp hu
    (by linarith only [show u-b < R*h from hs.1 _ hu,hr'])
  exact ⟨u,r,he,h',hlong,ht.trans_le
    (le_of_not_gt (hs.2.1 _ _ _ hu h' (hu'.trans_lt ht))),.inr ⟨hu,hu'⟩⟩

theorem occurs (hp : Piece x (x+tileWidth h L) (F Y)) (hs : Separated f Y (F Y) h L p δ R T)
    (hh : 0 < h) (ht : h/L^6 < δ*h) (hM : 0 ≤ M) (hR : R ≤ M)
    (he : e ∈ samples m h L (trim x h L M) y J (F Y)) :
    Y ∈ event F (h/L^6) m y h J := by
  obtain ⟨he,hmem⟩ := Finset.mem_filter.mp he
  obtain ⟨he,hl,hr⟩ := Finset.mem_filter.mp he
  obtain ⟨heD,ha⟩ := Finset.mem_filter.mp he
  have hpos := show y+h*((EventRaw.point m e-y)/h) = EventRaw.point m e by
    rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel]
  have hmh := mul_nonneg hM hh.le
  have hRh := mul_le_mul_of_nonneg_right hR hh.le
  cases m
  · change e.2 < x+tileWidth h L-M*h at hr
    obtain ⟨u,r,hc⟩ := long_cut hp hs ht (show (e.1,e.2) ∈ F Y from heD) ha
      (by linarith only [hr,hmh]) (by linarith only [hr,hRh])
    exact ⟨_,hmem,e.1,u,r,by rwa [hpos]⟩
  change e.1 < x+tileWidth h L-M*h at hr
  obtain ⟨l,r,hc⟩ := short_cut hp hs ht (show (e.1,e.2) ∈ F Y from heD) ha
    ((le_add_of_nonneg_right hmh).trans_lt hl)
    (by linarith only [hr,hRh,hs.1 _ heD])
  exact ⟨_,hmem,l,e.2,r,by rwa [hpos],by rw [hpos]; exact (hp.proper _ heD).2.1.ne'⟩

theorem under (hh : 0 < h) (he : Y ∈ event F (h/L^6) m y h J) :
    (samples m h L univ y J (F Y)).Nonempty := by
  have ht (t : ℝ) : (y+h*t-y)/h = t := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']
  unfold samples chosen
  simp only [mem_univ,Finset.filter_true]
  cases m
  · obtain ⟨t,hm,l,u,r,hc⟩ := he
    exact ⟨(l,y+h*t),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc.1,hc.2.2.1⟩,by
        simpa only [EventRaw.point,Bool.false_eq_true,ite_false,ht] using hm⟩⟩
  obtain ⟨t,hm,l,u,r,hc,hu⟩ := he
  exact ⟨(y+h*t,u),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr (hc.short hu),by
      simpa only [EventRaw.point,ite_true,ht] using hm⟩⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountBase
