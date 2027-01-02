module
public import RegularSecond.Mesh.Risk

/-! # Comparison of risk and level counts on the mesh -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Mesh
open LineFormula
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

open Formula (lev lev_mono lev_nonneg)
variable {A B : Set (ℝ × ℝ)} {d : ℝ}

private theorem exists_rep (hB : B ∈ lineFamilies Ω) (hk : Covers f v B A n d)
    (hp : 0 < lineScale f v n) (hd : 0 < d) (hd' : d ≤ lineScale f v n) :
    bestRisk A f n ≤ bestRisk B f n + 2*d := by
  obtain ⟨G,hG,hr⟩ := LineH1.exists_risk hB f n hd
  have := (fits_of_mem hB hG).1
  obtain ⟨F,hF,_,_,ht⟩ := hk _ _ hG (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
    (by linarith)
  linarith [bestRisk_le f n hF]

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
include hΩ hf

theorem reverse_value (hB : B ∈ lineFamilies Ω) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Set (ℝ × ℝ), A.Nonempty → A ⊆ B → ∀ d ≥ (0:ℝ),
    Covers f v B A n d →
      lineValue B f v n ≤ lineValue A f v n + d / lineScale f v n := by
  filter_upwards [bounded_submenu hΩ hf hB, hf.level_le hΩ hB one_pos,
    hf.scale_facts hΩ 1] with n hbd hle ⟨hn,hb,_,_,hp⟩ A ha hab d hd hk
  let c := d / lineScale f v n
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * lineScale f v n = d := div_mul_cancel₀ _ hp.ne'
  have hne : Nonempty A := ha.to_subtype
  have hr : bestRisk B f n ≤ bestRisk A f n :=
    le_ciInf fun G : A => bestRisk_le f n (hab G.2)
  have hs (t : ℝ) (ht : 0 ≤ t) :
      lev (lineCount v n) (lineLevel A f v n t) - t ≤ lineValue A f v n :=
    le_ciSup (hbd A ha hab) ⟨t,ht⟩
  have hzero : 0 ≤ lineValue A f v n := by
    linarith [hs 0 le_rfl, lev_nonneg (lineCount v n) (lineLevel A f v n 0)]
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0,le_rfl⟩⟩
  refine ciSup_le fun ⟨t,ht⟩ => ?_
  change lev (lineCount v n) (lineLevel B f v n t) - t ≤ lineValue A f v n + c
  rcases le_or_gt 2 t with hu | hu
  · linarith [(hle t ht).2 hu]
  have hcount : lineLevel B f v n t ≤ lineLevel A f v n (t+c) := by
    have mono (P Q : ℕ → Prop) (hs : {m | P m} ⊆ {m | Q m}) (ht : {m | Q m}.Finite) :
        Nat.card {m // P m} ≤ Nat.card {m // Q m} := by
      have h := Set.ncard_le_ncard hs ht
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
      exact h
    unfold lineLevel
    apply mono
    · rintro m ⟨G,hG,hx,hy,hg⟩
      obtain ⟨F,hF,fx,fy,hfr⟩ := hk m G hG hx hy (hg.trans (by gcongr))
      exact ⟨F,hF,fx,fy,by linarith⟩
    · refine (finite_Iic ⌊(bestRisk A f n + (t+c)*lineScale f v n)*n + ∫ x, f x^2⌋₊).subset ?_
      rintro m ⟨G,hG,hx,_,hg⟩
      have h := (hf.le_risk hΩ (fits_of_mem hB (hab hG)).1 hn).trans hg
      rw [div_le_iff₀ (by positivity)] at h
      exact Nat.le_floor (by linarith)
  rcases Nat.eq_zero_or_pos (lineLevel B f v n t) with h | h
  · rw [h,Nat.cast_zero];simp only [lev,log_zero,zero_div,mul_zero,sqrt_zero];linarith
  have h' := lev_mono (log_pos hb) (by exact_mod_cast h : (1:ℝ) ≤ lineLevel B f v n t)
    (Nat.cast_le.mpr hcount)
  linarith [hs (t+c) (by positivity)]

variable (H : continuousFamily Ω B) (hs : HasCompactSupport f)
include H hs

theorem represents : Represents f v B (menu B) := by
  obtain ⟨D,_,hc⟩ := cover hΩ hf H hs
  refine ⟨fun _ => sub,fun ε hε => ?_⟩
  filter_upwards [hc,hf.err_small hΩ D hε] with n h1 h2 m G hG h1' h2' hr
  obtain ⟨F,hF,x,y,z⟩ := h1 m G hG h1' h2' hr
  exact ⟨F,hF,x,y,z.trans (add_le_add le_rfl h2)⟩

/-- Both the cost and the error of the formula value are O(1/√log m₀). -/
theorem deterministic :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      0 ≤ menuCost (menu B n) B f v n ∧
      menuCost (menu B n) B f v n ≤ C / √(log (lineCount v n)) ∧
      |lineValue (menu B n) f v n - lineValue B f v n| ≤ C / √(log (lineCount v n)) := by
  obtain ⟨D,hD,hc⟩ := cover hΩ hf H hs
  have hQ := hf.sq_pos
  refine ⟨2*D/√(∫ x, f x^2),by positivity,?_⟩
  filter_upwards [hc,hf.err_small hΩ D one_pos, hf.scale_facts hΩ 1,
    reverse_value hΩ hf H.mem,nested_menu_value hΩ hf H.mem] with
    n h1 h2 ⟨hn,hb,_,_,hp⟩ h3 h4
  rw [one_mul] at h2
  have hb' := zero_lt_one.trans hb
  have hl := log_pos hb
  have ha : (menu B n).Nonempty := nonempty H (by positivity)
  obtain ⟨h0,hv⟩ := h4 _ _ ha sub Subset.rfl
  let d := D * (√(lineCount v n)/n)
  have hd : 0 < d := by unfold d; positivity
  have hr := exists_rep H.mem h1 hp hd h2
  have hd' := h3 _ ha sub d hd.le h1
  have hu : menuCost (menu B n) B f v n ≤ 2*d/lineScale f v n :=
    div_le_div_of_nonneg_right (by unfold d; linarith) hp.le
  rw [show 2*D/√(∫ x, f x^2) / √(log (lineCount v n)) = 2*d / lineScale f v n by
    unfold d lineScale; rw [sqrt_mul hb'.le]; field_simp]
  have hd0 := div_pos hd hp
  rw [mul_div_assoc] at hu ⊢
  exact ⟨h0,hu,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end OracleCount.RegularSecond.Mesh
