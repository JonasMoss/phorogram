module
public import Penalised.FastShapeReplace
public import Penalised.FastShapeUpper
import BorelCounts.Marked
import Mathlib.Tactic

/-! A small bin meeting the buffered interior has two immediate nonsmall
neighbours. Only the upper bound on bins meeting the interior is needed
to keep every replacement argument inside the tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeRuns
open Set

variable {D : Bins} {p q B h l r t : ℝ}

/-- One predecessor step, evaluated at the shared endpoint. -/
theorem before (hD : FreePartition D) (hp : 0 ≤ p) (hs : 0 < B*h)
    (upper : ∀ a b, (a,b) ∈ D → ∀ x ∈ Icc a b, p ≤ x-3*(B*h) → x+3*(B*h) ≤ q →
      b-a < 8*(B*h))
    (he : (l,r) ∈ D) (hl : p ≤ l-3*(B*h)) (hr : l+3*(B*h) ≤ q) :
    ∃ a, (a,l) ∈ D ∧ a < l ∧ l-a < 8*(B*h) := by
  obtain ⟨⟨a,x⟩,ha,hx⟩ := hD.prev he (show 0 < l by linarith)
  change x = l at hx
  subst x
  have hlt : a < l := (hD.proper _ ha).2.1
  exact ⟨a,ha,hlt,upper a l ha l (right_mem_Icc.mpr hlt.le) hl hr⟩

/-- One successor step, also evaluated at the shared endpoint. -/
theorem after (hD : FreePartition D) (hq : q ≤ 1) (hs : 0 < B*h)
    (upper : ∀ a b, (a,b) ∈ D → ∀ x ∈ Icc a b, p ≤ x-3*(B*h) → x+3*(B*h) ≤ q →
      b-a < 8*(B*h))
    (he : (l,r) ∈ D) (hl : p ≤ r-3*(B*h)) (hr : r+3*(B*h) ≤ q) :
    ∃ b, (r,b) ∈ D ∧ r < b ∧ b-r < 8*(B*h) := by
  obtain ⟨⟨x,b⟩,hb,hx⟩ := hD.next he (show r < 1 by linarith)
  change x = r at hx
  subst x
  have hlt : r < b := (hD.proper _ hb).2.1
  exact ⟨b,hb,hlt,upper r b hb r (left_mem_Icc.mpr hlt.le) hl hr⟩

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {w α z K L δ : ℝ}

/-- From a point in the selected bin the predecessor search crosses at
most four bins of length less than 8Bh. The last upper estimate is used
at the common endpoint after three crossings. -/
theorem isolated (hfit : NearMax w 1 (criterion α z X) D)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hB : 0 < B) (hh : 0 < h)
    (upper : ∀ a b, (a,b) ∈ D → ∀ x ∈ Icc a b, p ≤ x-3*(B*h) → x+3*(B*h) ≤ q →
      b-a < 8*(B*h))
    (no4 : ∀ a b c d e, p ≤ a → e ≤ q →
      (a,b) ∈ D → (b,c) ∈ D → (c,d) ∈ D → (d,e) ∈ D →
      b-a < δ*h → c-b < δ*h → d-c < δ*h → e-d < δ*h → False)
    (ok1 : ∀ a b c, p ≤ a → c ≤ q → (a,b) ∈ D → (b,c) ∈ D →
      δ*h ≤ b-a → c-b < δ*h →
      z-K ≤ score (densLaw f) (Ico b c) X ^ 2 ∧ c-b ≤ h/L^6)
    (no2 : ∀ a b c d, p ≤ a → d ≤ q → (a,b) ∈ D → (b,c) ∈ D → (c,d) ∈ D →
      δ*h ≤ b-a → c-b < δ*h → d-c < δ*h → False)
    (no3 : ∀ a b c d e, p ≤ a → e ≤ q →
      (a,b) ∈ D → (b,c) ∈ D → (c,d) ∈ D → (d,e) ∈ D →
      δ*h ≤ b-a → c-b < δ*h → d-c < δ*h → e-d < δ*h → False)
    (he : (l,r) ∈ D) (ht : t ∈ Icc l r)
    (hl : p ≤ t-32*(B*h)) (hr : t+32*(B*h) ≤ q) (hs : r-l < δ*h) :
    z-K ≤ score (densLaw f) (Ico l r) X ^ 2 ∧ r-l ≤ h/L^6 ∧
      ∃ a b, p ≤ a ∧ b ≤ q ∧ (a,l) ∈ D ∧ (r,b) ∈ D ∧ δ*h ≤ l-a ∧ δ*h ≤ b-r := by
  have hD := hfit.valid.1
  have H := mul_pos hB hh
  obtain ⟨htl,htr⟩ := ht
  have hu := upper l r he t ⟨htl,htr⟩ (by linarith) (by linarith)
  obtain ⟨a,ha,hal,hla⟩ := before hD hp H upper he (by linarith) (by linarith)
  obtain ⟨b,hb,hrb,hbr⟩ := after hD hq H upper he (by linarith) (by linarith)
  have hpa : p ≤ a := by linarith
  have hbq : b ≤ q := by linarith
  have hrq := hrb.le.trans hbq
  have hleft : δ*h ≤ l-a := by
    by_contra! small₁
    obtain ⟨c,hc,hca,hac⟩ := before hD hp H upper ha (by linarith) (by linarith)
    rcases lt_or_ge (a-c) (δ*h) with small₂|anchor₂
    · obtain ⟨d,hd,hdc,hcd⟩ := before hD hp H upper hc (by linarith) (by linarith)
      have hpd : p ≤ d := by linarith
      rcases lt_or_ge (c-d) (δ*h) with small₃|anchor₃
      · exact no4 d c a l r hpd hrq hd hc ha he small₃ small₂ small₁ hs
      · exact no3 d c a l r hpd hrq hd hc ha he anchor₃ small₂ small₁ hs
    exact no2 c a l r (by linarith) hrq hc ha he anchor₂ small₁ hs
  have hright : δ*h ≤ b-r := le_of_not_gt fun small =>
    no2 a l r b hpa hbq ha he hb hleft hs small
  obtain ⟨hscore,hlen⟩ := ok1 a l r hpa hrq ha he hleft hs
  exact ⟨hscore,hlen,a,b,hpa,hbq,ha,hb,hleft,hright⟩

end OracleCount.Penalised.Extreme.Fast.ShapeRuns
