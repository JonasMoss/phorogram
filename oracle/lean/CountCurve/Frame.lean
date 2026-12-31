import CountCurve.Likely
import CountCurve.Strip

/-! # Every partition, in terms of the Brownian costs of its blocks

`frame_low`: a partition with k bins costs at least the least cost of the blocks at any price p,
minus p k w. `frame_high`: the best partition with k bins costs about as little as that, at one of
finitely many prices. Both hold on one event, up to one term that is common to all partitions. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk BinNumber FrequencyRule

variable {f : ℝ → ℝ} {n J g : ℕ} {X : Fin n → ℝ} {w q : ℝ}

/-- Score and weighted loss of a bin, in the scale n w. -/
def rate (f : ℝ → ℝ) (X : Fin n → ℝ) (w q : ℝ) (e : Bin) : ℝ :=
  w * (n * (-(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) +
    q * ∫ x in e.1..e.2, (f x - sampleHeight X e.1 e.2)^2))

def refTerm (X : Fin n → ℝ) (w F a b : ℝ) : ℝ := w * (n * (2*F*sampleMass X a b - (b-a)*F^2))

theorem rate_total {a b x F : ℝ} {l : List Bin} (h : Tiles a b l) (hw : 0 < w) :
    total (rate f X w q ∘ place x w) l =
      w * total (empiricalBlockCost f X x w F 0 q) l - refTerm X w F (x+w*a) (x+w*b) := by
  induction h with
  | nil => simp [total, refTerm, sampleMass_eq X le_rfl]
  | @cons a u b t hau h ih =>
    have hl : x+w*a < x+w*u := by
      have : a<u := by linarith
      gcongr
    have hr : x+w*u ≤ x+w*b := by have := h.ordered; gcongr
    have hm := height_mass X hl
    have hne := (sub_pos.mpr hl).ne'
    have e1 : sampleMass X (x+w*a) (x+w*u) ^ 2 / ((x+w*u)-(x+w*a)) =
        ((x+w*u)-(x+w*a))*sampleHeight X (x+w*a) (x+w*u)^2 := by
      rw [← hm]; field_simp
    unfold refTerm at ih ⊢
    rw [← sampleMass_split X hl.le hr]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Function.comp, rate, place, e1, empiricalBlockCost]
    rw [← hm]
    ring

theorem strip_total {x ε : ℝ} (hx : StripOK f X w x ε) (hw : 0 < w) {a b : ℝ} {l : List Bin}
    (h : Tiles a b l) (ha : 0 ≤ a) (hb : x+w*b ≤ 1) (hq : |q| ≤ 1/2) :
    |w * total (empiricalBlockCost f X x w (f x) 0 q) l| ≤ l.length*ε := by
  induction h with
  | nil => simp [total]
  | @cons a u b t hau h ih =>
    have h1 := ih (by linarith) hb
    have h2 := hx (x+w*a) (x+w*u) (by have := mul_nonneg hw.le ha; linarith) (by nlinarith)
      (by have := mul_le_mul_of_nonneg_left h.ordered hw.le; linarith) q hq
    have e : w * total (empiricalBlockCost f X x w (f x) 0 q) ((a,u)::t) =
        w * phys f X (f x) q (x+w*a) (x+w*u) + w * total (empiricalBlockCost f X x w (f x) 0 q) t := by
      simp only [total, List.map_cons, List.sum_cons, empiricalBlockCost, phys]; ring
    rw [e, List.length_cons]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

theorem tiles_length_real {a b : ℝ} {l : List Bin} (h : Tiles a b l) : a + l.length ≤ b := by
  induction h with
  | nil => simp
  | cons hab _ ih => push_cast [List.length_cons]; linarith

/-- The term common to all partitions. -/
def refAll (f : ℝ → ℝ) (X : Fin n → ℝ) (w : ℝ) (J g : ℕ) (W : Fin g → Path) : ℝ :=
  ∑ i : Fin g, refTerm X w (f (node w J i)) (node w J i) (node w J i + w*J) +
    w * ∑ i : Fin g, f (node w J i) * baseline (W i) (blockSlope f n (node w J i) w J) 0 J +
    refTerm X w (f (node w J g)) (node w J g) 1

/-- What is needed of the sample and the Brownian blocks. -/
structure Frame (f : ℝ → ℝ) (X : Fin n → ℝ) (w : ℝ) (J g : ℕ) (W : Fin g → Path) (ε : ℝ) : Prop where
  pos : 0 < w
  size : 1 ≤ J
  room : w*J ≤ 1 - node w J g
  short : 1 - node w J g ≤ 2*(w*J)
  close : CloseAll f (fun i : Fin g => node w J i) w J X (fun i (_ : Unit) => W i) () ε
  strip : StripOK f X w (node w J g) (ε/(2*J))

variable {W : Fin g → Path} {ε : ℝ}

theorem Frame.cost (H : Frame f X w J g W ε) (hq : |q| ≤ 1/2) {E : (Bin → ℝ) → ℝ}
    {l : Fin g → List Bin} {S : List Bin} (hs : Splits E w J g l S) :
    |E (rate f X w q) + refAll f X w J g W - w * ∑ i : Fin g, f (node w J i) *
      total (Local.cost (W i) (blockSlope f n (node w J i) w J) 0 q) (l i)| ≤ 2*ε := by
  have hw := H.pos
  have hJ : (0:ℝ) < J := by exact_mod_cast H.size
  have h1 := H.close q hq l hs.tiles
  have hR : node w J g + w*((1 - node w J g)/w) = 1 := by field_simp; ring
  have h2 := strip_total H.strip hw hs.strip le_rfl hR.le hq
  have hlen : (S.length:ℝ) ≤ 2*J := by
    have := tiles_length_real hs.strip
    rw [zero_add, le_div_iff₀ hw] at this
    have h3 := H.short
    have : (S.length:ℝ)*w ≤ (2*J)*w := by linarith
    exact le_of_mul_le_mul_right this hw
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have h3 : (S.length:ℝ)*(ε/(2*J)) ≤ ε := by
    calc _ ≤ (2*J)*(ε/(2*J)) := by gcongr
      _ = ε := by field_simp
  rw [hs.sum, rate_total (F := f (node w J g)) hs.strip hw,
    Finset.sum_congr rfl fun (i : Fin g) _ => rate_total (F := f (node w J i)) (hs.tiles i) hw,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [mul_zero, add_zero, hR]
  unfold fittedSum at h1
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  unfold refAll
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sum_rate (hf : H1Density f) {D : Bins} (hD : FreePartition D) :
    ∑ e ∈ D, rate f X w q e = w * (-lsScore X 0 D + q*n*histLoss f X D) := by
  rw [histLoss_ise hf X hD]
  unfold rate lsScore ise Penalised.energy
  simp only [zero_mul, sub_zero]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  congr 1
  have : ∑ e ∈ D, -(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) =
      -∑ e ∈ D, (e.2-e.1)*sampleHeight X e.1 e.2^2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have h := (hD.proper e he).2.1
    have hne := (sub_pos.mpr h).ne'
    rw [← height_mass X h]; field_simp
  rw [this]; ring

theorem score_ls {k : ℕ} {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c) :
    n * score X (cutBins c) = -lsScore X 0 (cutBins c) := by
  rw [score_eq hc, ← hc.sum fun e => sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)]
  unfold lsScore Penalised.energy
  rw [zero_mul, sub_zero, ← mul_neg]
  congr 2
  refine Finset.sum_congr rfl fun e he => ?_
  have h := (hc.free.proper e he).2.1
  have hne := (sub_pos.mpr h).ne'
  rw [← height_mass X h]; field_simp

theorem wide_valid {k : ℕ} {c : Fin (k+1) → ℝ} (hc : WideCuts w c) (hw : 0 < w) :
    Valid w (cutBins c) := by
  refine ⟨(hc.cuts hw).free, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
  exact hc.wide j

theorem cut_card {k : ℕ} {c : Fin (k+1) → ℝ} (hc : BinNumber.Cuts c) : (cutBins c).card = k := by
  have := hc.sum fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- The interior ends of the blocks. -/
def ends (w : ℝ) (J g : ℕ) : Finset ℝ := (Finset.Icc 1 g).image (node w J)

theorem ends_card (w : ℝ) (J g : ℕ) : (ends w J g).card ≤ g :=
  Finset.card_image_le.trans (by simp)

theorem Frame.low (H : Frame f X w J g W ε) (hf : H1Density f) (hF : ∀ i : Fin g, 0 < f (node w J i))
    {ε' : ℝ} (hins : InsertCount X w (ends w J g) ε') (hq : |q| ≤ 1/4) (p : ℝ) {k : ℕ}
    {c : Fin (k+1) → ℝ} (hc : WideCuts w c) :
    blockValue f n (fun i : Fin g => node w J i) w p q J (fun i (_ : Unit) => W i) () - p*(k*w) -
      |p| *(w*(7*g+2*J)) - 2*ε - ε' ≤
    n*w*score X (cutBins c) + (q+4*q^2)*(n*w*histLoss f X (cutBins c)) + refAll f X w J g W := by
  have hw := H.pos
  have hC := hc.cuts hw
  have hB := wide_valid hc hw
  obtain ⟨D, hD, hcut, k1, k2, hsc⟩ := hins _ hB
  have hdJ : 0 ≤ w*J := by positivity
  have hg1 : node w J g ≤ 1 := by linarith [H.room]
  obtain ⟨l, S, hs⟩ := split_of_cuts (J := J) (g := g) hw hD hg1 fun i hi e he => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · right; simpa [node] using (hD.1.proper e he).1
    · exact hcut _ (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h0, hi⟩, rfl⟩) e he
  have h1 := (abs_le.mp (H.cost (hq.trans (by norm_num)) hs)).1
  rw [sum_rate hf hD.1] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (insert_tilt (hf.ac.continuousOn.mono (by rw [uIcc_of_le zero_le_one])) hq hB hD hw hsc) hw.le
  have h3 : w * (ε'/w) = ε' := by field_simp
  have h4 := score_ls (X := X) hC
  -- the count
  have hcount := hs.sum fun _ => 1
  have e1 : ∀ (y : ℝ) (l : List Bin), total ((fun _ => (1:ℝ)) ∘ place y w) l = l.length := by
    intro y l; simp [total, Function.comp_def]
  simp only [e1, Finset.sum_const, nsmul_eq_mul, mul_one] at hcount
  have hc' : D.card = ∑ i, (l i).length + S.length := by exact_mod_cast hcount
  rw [cut_card hC] at k1 k2
  have hZ := ends_card w J g
  have hlen : S.length ≤ 2*J := by
    have := tiles_length_real hs.strip
    rw [zero_add, le_div_iff₀ hw] at this
    have h3 := H.short
    have : (S.length:ℝ)*w ≤ (2*J)*w := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hw
  have hN : |((∑ i, (l i).length : ℕ):ℝ) - k| ≤ 7*g+2*J := by
    have a1 : ∑ i, (l i).length ≤ k + (7*g+2*J) := by omega
    have a2 : k ≤ ∑ i, (l i).length + (7*g+2*J) := by omega
    have a1' : ((∑ i, (l i).length : ℕ):ℝ) ≤ k + (7*g+2*J) := by exact_mod_cast a1
    have a2' : (k:ℝ) ≤ ((∑ i, (l i).length : ℕ):ℝ) + (7*g+2*J) := by exact_mod_cast a2
    rw [abs_le]; constructor <;> linarith
  have h6 : p*(w*((∑ i, (l i).length : ℕ):ℝ)) ≤ p*(k*w) + |p| *(w*(7*g+2*J)) := by
    have : p*(w*(((∑ i, (l i).length : ℕ):ℝ) - k)) ≤ |p| *(w*(7*g+2*J)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hw]
      gcongr
    linarith
  -- the tilted costs
  have h5 : blockValue f n (fun i : Fin g => node w J i) w p q J (fun i (_ : Unit) => W i) () ≤
      w * ∑ i : Fin g, f (node w J i) *
        total (Local.cost (W i) (blockSlope f n (node w J i) w J) 0 q) (l i) +
      p*(w*((∑ i, (l i).length : ℕ):ℝ)) := by
    have e : w * ∑ i : Fin g, f (node w J i) *
        total (Local.cost (W i) (blockSlope f n (node w J i) w J) 0 q) (l i) +
        p*(w*((∑ i, (l i).length : ℕ):ℝ)) = w * ∑ i : Fin g, f (node w J i) *
        total (Local.cost (W i) (blockSlope f n (node w J i) w J) (p/f (node w J i)) q) (l i) := by
      have : ∀ i : Fin g, f (node w J i) *
          total (Local.cost (W i) (blockSlope f n (node w J i) w J) (p/f (node w J i)) q) (l i) =
          f (node w J i) * total (Local.cost (W i) (blockSlope f n (node w J i) w J) 0 q) (l i) +
            p*(l i).length := fun i => by
        rw [total_price]; have := (hF i).ne'; field_simp
      simp only [this, Finset.sum_add_distrib]
      push_cast; rw [← Finset.mul_sum]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (value_le _ _ _ _ (hs.tiles i)) (hF i).le) hw.le
  have h7 : w*(-lsScore X 0 (cutBins c)) = n*w*score X (cutBins c) := by rw [← h4]; ring
  simp only [mul_add, h3] at h2
  linarith

theorem blockValue_least (p : ℝ) :
    blockValue f n (fun i : Fin g => node w J i) w p 0 J (fun i (_ : Unit) => W i) () =
      least (fun i : Fin g => blockSlope f n (node w J i) w J) (fun i => f (node w J i)) W w J p :=
  rfl

theorem Frame.high (H : Frame f X w J g W ε) (hF : ∀ i : Fin g, 0 < f (node w J i))
    (hf : H1Density f) {A r ε' B τ : ℝ} (hr : 0 ≤ r) (hε' : 0 ≤ ε') (hA : 0 < A) {k m : ℕ} (hk : 1 ≤ k)
    (hkw : k*w ≤ 1) (hB : ∀ t : ℕ, t ≤ m → |A-t*r| ≤ B)
    (h1 : blockValue f n (fun i : Fin g => node w J i) w A 0 J (fun i (_ : Unit) => W i) () -
      blockValue f n (fun i : Fin g => node w J i) w 0 0 J (fun i (_ : Unit) => W i) () ≤
        A*(w*((k:ℝ)-1)))
    (h3 : spend (fun i : Fin g => blockSlope f n (node w J i) w J) (fun i => f (node w J i)) W w
        (fun _ => ones J) + (A-m*r)*(w*(g*J)) ≤
      blockValue f n (fun i : Fin g => node w J i) w (A-m*r) 0 J (fun i (_ : Unit) => W i) () + ε')
    {c : Fin (k+1) → ℝ} (hc : NearBest w τ X c) :
    ∃ t ≤ m, n*w*score X (cutBins c) + refAll f X w J g W ≤
      blockValue f n (fun i : Fin g => node w J i) w (A-t*r) 0 J (fun i (_ : Unit) => W i) () -
        (A-t*r)*(k*w) + r + ε' + 2*ε + B*(2*(w*J)) + n*w*τ := by
  have hw := H.pos
  set s := ⌊(1 - node w J g)/w⌋₊ with hs
  have hR0 : 0 ≤ (1 - node w J g)/w := div_nonneg (le_trans (by positivity) H.room) hw.le
  have hsJ : J ≤ s := Nat.le_floor (by rw [le_div_iff₀ hw]; linarith [H.room])
  have hgJ : w*(g*J) ≤ 1 := by
    have := H.room
    have : 0 ≤ w*J := by positivity
    have e : node w J g = w*(g*J) := by unfold node; ring
    linarith
  have hks : k ≤ g*J + s := by
    have h2 : (k:ℝ) < g*J + (s+1) := by
      have h4 := Nat.lt_floor_add_one ((1 - node w J g)/w)
      rw [← hs, div_lt_iff₀ hw] at h4
      have e : node w J g = w*(g*J) := by unfold node; ring
      have : (k:ℝ)*w < (g*J + (s+1))*w := by linarith
      exact lt_of_mul_lt_mul_right this hw.le
    have : k < g*J + (s+1) := by exact_mod_cast h2
    omega
  obtain ⟨l, hl, c1, c2, t, ht, hcost⟩ := sweep (θ := fun i : Fin g => blockSlope f n (node w J i) w J)
    (F := fun i => f (node w J i)) (W := W) hF hw H.size hgJ hr hε' hA hsJ hk h1 hks h3
  refine ⟨t, ht, ?_⟩
  obtain ⟨S, hS, hSl⟩ := equal_tiles (R := (1 - node w J g)/w) (m := k - ∑ i, (l i).length)
    (by omega) (le_trans (by exact_mod_cast (show k - ∑ i, (l i).length ≤ s by omega))
      (Nat.floor_le hR0))
  obtain ⟨u, hu, husp⟩ := build hw hl hS
  have hsum : ∑ i, (l i).length + S.length = k := by omega
  have hscore : ∀ (N : ℕ) (u : Fin (N+1) → ℝ), N = k → WideCuts w u →
      score X (cutBins c) ≤ score X (cutBins u) + τ := by
    rintro N u rfl hu; exact hc.best u hu
  have h4 := hscore _ u hsum hu
  have h5 := (abs_le.mp (H.cost (q := 0) (by norm_num) husp)).2
  rw [sum_rate hf (hu.cuts hw).free, zero_mul, zero_mul, add_zero, ← score_ls (hu.cuts hw)] at h5
  have hnw : 0 ≤ n*w := by positivity
  have h6 := mul_le_mul_of_nonneg_left h4 hnw
  have hlen : (S.length:ℝ)*w ≤ 2*(w*J) := by
    have := tiles_length_real hS
    rw [zero_add, le_div_iff₀ hw] at this
    exact this.trans H.short
  have h7 : (A-t*r)*((k:ℝ)*w) - (A-t*r)*(w*((∑ i, (l i).length : ℕ):ℝ)) ≤ B*(2*(w*J)) := by
    have e : (k:ℝ) = ((∑ i, (l i).length : ℕ):ℝ) + S.length := by exact_mod_cast hsum.symm
    have : (A-t*r)*((k:ℝ)*w) - (A-t*r)*(w*((∑ i, (l i).length : ℕ):ℝ)) =
        (A-t*r)*(S.length*w) := by rw [e]; ring
    rw [this]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (S.length:ℝ)*w by positivity)]
    exact mul_le_mul (hB t ht) hlen (by positivity) ((abs_nonneg _).trans (hB t ht))
  rw [blockValue_least]
  unfold spend at hcost
  linarith

end OracleCount.CountCurve
