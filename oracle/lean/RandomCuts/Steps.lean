import RandomCuts.Normal

/-! # Numerical bounds for the midpoint rule

Bounds for the mean cost on the intervals of length 4 and 21/4, from bounds on 1/8 and 21/128 and
one step of the recursion for each doubling. The numbers are rational and are checked by `norm_num`. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.RandomCuts

theorem low0 : (31943/25000000) ≤ midCost (1/4) - 1 := by
  have he := exp_box (y := (1/131072)) (a := (1999984741269/2000000000000)) (b := (4999961853173/5000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(1/131072) = (1/1024)/2 by norm_num] at he
  exact step_low (1/4) (by norm_num) (x := (1/1024)) (by norm_num) 2 (r' := 0)
    (by linarith [(mid_mem (l := (1/4)/2) (by norm_num)).1])
    (s₁ := (1/32)) (s₂ := (1/32)) (e₁ := (99951183793/100000000000)) (e₂ := (19990236759/20000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem low1 : (502309/50000000) ≤ midCost (1/2) - 1 := by
  have he := exp_box (y := (1/16384)) (a := (9999389667063/10000000000000)) (b := (1249923708383/1250000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(1/16384) = (1/128)/2 by norm_num] at he
  exact step_low (1/2) (by norm_num) (x := (1/128)) (by norm_num) 3 (r' := (31943/25000000))
    (by rw [show ((1/2):ℝ)/2 = (1/4) by norm_num]; exact low0)
    (s₁ := (88388347/1000000000)) (s₂ := (22097087/250000000)) (e₁ := (49805068473/50000000000)) (e₂ := (24902534237/25000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem low2 : (936591/12500000) ≤ midCost 1 - 1 := by
  have he := exp_box (y := (1/2048)) (a := (4997559189699/5000000000000)) (b := (9995118379399/10000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(1/2048) = (1/16)/2 by norm_num] at he
  exact step_low 1 (by norm_num) (x := (1/16)) (by norm_num) 4 (r' := (502309/50000000))
    (by rw [show (1:ℝ)/2 = (1/2) by norm_num]; exact low1)
    (s₁ := (1/4)) (s₂ := (1/4)) (e₁ := (96923323447/100000000000)) (e₂ := (12115415431/12500000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem low3 : (47877449/100000000) ≤ midCost 2 - 1 := by
  have he := exp_box (y := (1/256)) (a := (9961013694701/10000000000000)) (b := (4980506847351/5000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(1/256) = (1/2)/2 by norm_num] at he
  exact step_low 2 (by norm_num) (x := (1/2)) (by norm_num) 7 (r' := (936591/12500000))
    (by rw [show (2:ℝ)/2 = 1 by norm_num]; exact low2)
    (s₁ := (707106781/1000000000)) (s₂ := (353553391/500000000)) (e₁ := (77880078307/100000000000)) (e₂ := (19470019577/25000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem low4 : (5922449/3125000) ≤ midCost 4 - 1 := by
  have he := exp_box (y := (1/32)) (a := (9692332344253/10000000000000)) (b := (1938466470043/2000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(1/32) = 4/2 by norm_num] at he
  exact step_low 4 (by norm_num) (x := 4) (by norm_num) 15 (r' := (47877449/100000000))
    (by rw [show (4:ℝ)/2 = 2 by norm_num]; exact low3)
    (s₁ := 2) (s₂ := 2) (e₁ := (6766764139/50000000000)) (e₂ := (13533528811/100000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem up0 : midCost (21/64) - 1 ≤ (72221/25000000) := by
  have he := exp_box (y := (9261/536870912)) (a := (62498921887/62500000000)) (b := (9999827501921/10000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(9261/536870912) = (9261/4194304)/2 by norm_num] at he
  exact step_up (21/64) (by norm_num) (x := (9261/4194304)) (by norm_num) 2 (r' := (6029313259/16384000000000))
    (by have := (mid_mem (l := (21/64)/2) (by norm_num)).2; norm_num at this ⊢; linarith)
    (s₁ := (46989301/1000000000)) (s₂ := (23494651/500000000)) (e₁ := (49944830597/50000000000)) (e₂ := (24972415299/25000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem up1 : midCost (21/32) - 1 ≤ (17417/781250) := by
  have he := exp_box (y := (9261/67108864)) (a := (2499655024669/2500000000000)) (b := (9998620098677/10000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(9261/67108864) = (9261/524288)/2 by norm_num] at he
  exact step_up (21/32) (by norm_num) (x := (9261/524288)) (by norm_num) 3 (r' := (72221/25000000))
    (by rw [show ((21/32):ℝ)/2 = (21/64) by norm_num]; exact up0)
    (s₁ := (26581163/200000000)) (s₂ := (16613227/125000000)) (e₁ := (99120690949/100000000000)) (e₂ := (99120690951/100000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem up2 : midCost (21/16) - 1 ≤ (1598153/10000000) := by
  have he := exp_box (y := (9261/8388608)) (a := (4994483059751/5000000000000)) (b := (9988966119503/10000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(9261/8388608) = (9261/65536)/2 by norm_num] at he
  exact step_up (21/16) (by norm_num) (x := (9261/65536)) (by norm_num) 5 (r' := (17417/781250))
    (by rw [show ((21/16):ℝ)/2 = (21/32) by norm_num]; exact up1)
    (s₁ := (93978603/250000000)) (s₂ := (375914413/1000000000)) (e₁ := (93178253529/100000000000)) (e₂ := (9317825353/10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem up3 : midCost (21/8) - 1 ≤ (89157633/100000000) := by
  have he := exp_box (y := (9261/1048576)) (a := (9912069095037/10000000000000)) (b := (1239008636881/1250000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(9261/1048576) = (9261/8192)/2 by norm_num] at he
  exact step_up (21/8) (by norm_num) (x := (9261/8192)) (by norm_num) 9 (r' := (1598153/10000000))
    (by rw [show ((21/8):ℝ)/2 = (21/16) by norm_num]; exact up2)
    (s₁ := (26581163/25000000)) (s₂ := (1063246521/1000000000)) (e₁ := (56822001663/100000000000)) (e₂ := (14205500417/25000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

theorem up4 : midCost (21/4) - 1 ≤ (55630553/20000000) := by
  have he := exp_box (y := (9261/131072)) (a := (9317825321863/10000000000000)) (b := (9317825674049/10000000000000)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (64:ℝ)*(9261/131072) = (9261/1024)/2 by norm_num] at he
  exact step_up (21/4) (by norm_num) (x := (9261/1024)) (by norm_num) 24 (r' := (89157633/100000000))
    (by rw [show ((21/4):ℝ)/2 = (21/8) by norm_num]; exact up3)
    (s₁ := (3007315299/1000000000)) (s₂ := (30073153/10000000)) (e₁ := (543378111/50000000000)) (e₂ := (271689713/25000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) he.1) (he.2.trans (by norm_num))
    (by norm_num [series, odds]) (by norm_num [series, odds])

end OracleCount.RandomCuts
