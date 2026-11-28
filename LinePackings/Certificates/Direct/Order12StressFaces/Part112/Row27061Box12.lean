module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27061_12_start : Option (Grid 12) := box27061_12_startRows.map Grid.ofRows
private theorem box27061_12_start_eq : (some (angleStart row27061Pattern row27061Cuts (208221114021707, 208590549928640))) = box27061_12_start := by decide +kernel

private def box27061_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_start.bind (run row27061Orientation.signs 9 0xa041b4a961a4a964a653a0439043b0619041))).map Grid.toRows)
private def box27061_12_gram0_run0 : Option (Grid 12) := box27061_12_gram0_run0Rows.map Grid.ofRows
private theorem box27061_12_gram0_run0_eq : (box27061_12_start.bind (run row27061Orientation.signs 9 0xa041b4a961a4a964a653a0439043b0619041)) = box27061_12_gram0_run0 := by decide +kernel

private theorem box27061_12_gram0_run : box27061_12_start.bind (run row27061Orientation.signs 9 0xa041b4a961a4a964a653a0439043b0619041) = box27061_12_gram0_run0 :=
  box27061_12_gram0_run0_eq

private def box27061_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram0_run0 0 0 4 11 (-108306466540954) false).map Grid.toRows)
private def box27061_12_gram0_left : Option (Grid 12) := box27061_12_gram0_leftRows.map Grid.ofRows
private theorem box27061_12_gram0_left_eq : splitChild? row27061Orientation.signs box27061_12_gram0_run0 0 0 4 11 (-108306466540954) false = box27061_12_gram0_left := by decide +kernel

private def box27061_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram0_run0 0 0 4 11 (-108306466540954) true).map Grid.toRows)
private def box27061_12_gram0_right : Option (Grid 12) := box27061_12_gram0_rightRows.map Grid.ofRows
private theorem box27061_12_gram0_right_eq : splitChild? row27061Orientation.signs box27061_12_gram0_run0 0 0 4 11 (-108306466540954) true = box27061_12_gram0_right := by decide +kernel

private def box27061_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_12_gram1_run0 : Option (Grid 12) := box27061_12_gram1_run0Rows.map Grid.ofRows
private theorem box27061_12_gram1_run0_eq : (box27061_12_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_12_gram1_run0 := by decide +kernel

private theorem box27061_12_gram1_run : box27061_12_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_12_gram1_run0 :=
  box27061_12_gram1_run0_eq

def box27061_12_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_12_gram1_checked : box27061_12_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_12_gram1_run (by decide +kernel)

private theorem box27061_12_gram2_run : box27061_12_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_12_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_12_gram0_right

private def box27061_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram0_right 0 0 1 11 (78153229123815) false).map Grid.toRows)
private def box27061_12_gram2_left : Option (Grid 12) := box27061_12_gram2_leftRows.map Grid.ofRows
private theorem box27061_12_gram2_left_eq : splitChild? row27061Orientation.signs box27061_12_gram0_right 0 0 1 11 (78153229123815) false = box27061_12_gram2_left := by decide +kernel

private def box27061_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram0_right 0 0 1 11 (78153229123815) true).map Grid.toRows)
private def box27061_12_gram2_right : Option (Grid 12) := box27061_12_gram2_rightRows.map Grid.ofRows
private theorem box27061_12_gram2_right_eq : splitChild? row27061Orientation.signs box27061_12_gram0_right 0 0 1 11 (78153229123815) true = box27061_12_gram2_right := by decide +kernel

private def box27061_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_12_gram3_run0 : Option (Grid 12) := box27061_12_gram3_run0Rows.map Grid.ofRows
private theorem box27061_12_gram3_run0_eq : (box27061_12_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_12_gram3_run0 := by decide +kernel

private theorem box27061_12_gram3_run : box27061_12_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_12_gram3_run0 :=
  box27061_12_gram3_run0_eq

def box27061_12_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_12_gram3_checked : box27061_12_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_12_gram3_run (by decide +kernel)

private def box27061_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram2_right.bind (run row27061Orientation.signs 2 0xb261b061))).map Grid.toRows)
private def box27061_12_gram4_run0 : Option (Grid 12) := box27061_12_gram4_run0Rows.map Grid.ofRows
private theorem box27061_12_gram4_run0_eq : (box27061_12_gram2_right.bind (run row27061Orientation.signs 2 0xb261b061)) = box27061_12_gram4_run0 := by decide +kernel

private theorem box27061_12_gram4_run : box27061_12_gram2_right.bind (run row27061Orientation.signs 2 0xb261b061) = box27061_12_gram4_run0 :=
  box27061_12_gram4_run0_eq

private def box27061_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram4_run0 0 0 4 11 (-67447314012706) false).map Grid.toRows)
private def box27061_12_gram4_left : Option (Grid 12) := box27061_12_gram4_leftRows.map Grid.ofRows
private theorem box27061_12_gram4_left_eq : splitChild? row27061Orientation.signs box27061_12_gram4_run0 0 0 4 11 (-67447314012706) false = box27061_12_gram4_left := by decide +kernel

private def box27061_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram4_run0 0 0 4 11 (-67447314012706) true).map Grid.toRows)
private def box27061_12_gram4_right : Option (Grid 12) := box27061_12_gram4_rightRows.map Grid.ofRows
private theorem box27061_12_gram4_right_eq : splitChild? row27061Orientation.signs box27061_12_gram4_run0 0 0 4 11 (-67447314012706) true = box27061_12_gram4_right := by decide +kernel

private def box27061_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394))).map Grid.toRows)
private def box27061_12_gram5_run0 : Option (Grid 12) := box27061_12_gram5_run0Rows.map Grid.ofRows
private theorem box27061_12_gram5_run0_eq : (box27061_12_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394)) = box27061_12_gram5_run0 := by decide +kernel

private theorem box27061_12_gram5_run : box27061_12_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394) = box27061_12_gram5_run0 :=
  box27061_12_gram5_run0_eq

private def box27061_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram5_run0 0 0 1 11 (103935762943493) false).map Grid.toRows)
private def box27061_12_gram5_left : Option (Grid 12) := box27061_12_gram5_leftRows.map Grid.ofRows
private theorem box27061_12_gram5_left_eq : splitChild? row27061Orientation.signs box27061_12_gram5_run0 0 0 1 11 (103935762943493) false = box27061_12_gram5_left := by decide +kernel

private def box27061_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram5_run0 0 0 1 11 (103935762943493) true).map Grid.toRows)
private def box27061_12_gram5_right : Option (Grid 12) := box27061_12_gram5_rightRows.map Grid.ofRows
private theorem box27061_12_gram5_right_eq : splitChild? row27061Orientation.signs box27061_12_gram5_run0 0 0 1 11 (103935762943493) true = box27061_12_gram5_right := by decide +kernel

private def box27061_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram5_left.bind (run row27061Orientation.signs 7 0x61a490a4a964a6536031639496b1))).map Grid.toRows)
private def box27061_12_gram6_run0 : Option (Grid 12) := box27061_12_gram6_run0Rows.map Grid.ofRows
private theorem box27061_12_gram6_run0_eq : (box27061_12_gram5_left.bind (run row27061Orientation.signs 7 0x61a490a4a964a6536031639496b1)) = box27061_12_gram6_run0 := by decide +kernel

private theorem box27061_12_gram6_run : box27061_12_gram5_left.bind (run row27061Orientation.signs 7 0x61a490a4a964a6536031639496b1) = box27061_12_gram6_run0 :=
  box27061_12_gram6_run0_eq

private def box27061_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram6_run0 0 0 4 11 (-87876890276830) false).map Grid.toRows)
private def box27061_12_gram6_left : Option (Grid 12) := box27061_12_gram6_leftRows.map Grid.ofRows
private theorem box27061_12_gram6_left_eq : splitChild? row27061Orientation.signs box27061_12_gram6_run0 0 0 4 11 (-87876890276830) false = box27061_12_gram6_left := by decide +kernel

private def box27061_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_12_gram6_run0 0 0 4 11 (-87876890276830) true).map Grid.toRows)
private def box27061_12_gram6_right : Option (Grid 12) := box27061_12_gram6_rightRows.map Grid.ofRows
private theorem box27061_12_gram6_right_eq : splitChild? row27061Orientation.signs box27061_12_gram6_run0 0 0 4 11 (-87876890276830) true = box27061_12_gram6_right := by decide +kernel

private def box27061_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram6_left.bind (run row27061Orientation.signs 32 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b196b1ba918691a1402130b210321075a997a8a0b461a46394b094a964ba53326191402130321032b6a6b496b4a3b493b490b4b3a4b0a4b3946394b09496b12160))).map Grid.toRows)
private def box27061_12_gram7_run0 : Option (Grid 12) := box27061_12_gram7_run0Rows.map Grid.ofRows
private theorem box27061_12_gram7_run0_eq : (box27061_12_gram6_left.bind (run row27061Orientation.signs 32 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b196b1ba918691a1402130b210321075a997a8a0b461a46394b094a964ba53326191402130321032b6a6b496b4a3b493b490b4b3a4b0a4b3946394b09496b12160)) = box27061_12_gram7_run0 := by decide +kernel

private def box27061_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram7_run0.bind (run row27061Orientation.signs 20 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b1))).map Grid.toRows)
private def box27061_12_gram7_run32 : Option (Grid 12) := box27061_12_gram7_run32Rows.map Grid.ofRows
private theorem box27061_12_gram7_run32_eq : (box27061_12_gram7_run0.bind (run row27061Orientation.signs 20 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b1)) = box27061_12_gram7_run32 := by decide +kernel

private theorem box27061_12_gram7_run : box27061_12_gram6_left.bind (run row27061Orientation.signs 52 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b196b1ba918691a1402130b210321075a997a8a0b461a46394b094a964ba53326191402130321032b6a6b496b4a3b493b490b4b3a4b0a4b3946394b09496b12160) = box27061_12_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 20 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b196b1ba918691a1402130b210321075a997a8a0b461a46394b094a964ba53326191402130321032b6a6b496b4a3b493b490b4b3a4b0a4b3946394b09496b12160 box27061_12_gram7_run0_eq (box27061_12_gram7_run32_eq)

def box27061_12_gram7 : Tree 12 := .close 52 0x82919281827192612130321091ba71bab7a9b1a997a8a89792b632b671a56394a194a8938163a9b196b1ba918691a1402130b210321075a997a8a0b461a46394b094a964ba53326191402130321032b6a6b496b4a3b493b490b4b3a4b0a4b3946394b09496b12160
private theorem box27061_12_gram7_checked : box27061_12_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_12_gram7_run (by decide +kernel)

private def box27061_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram6_right.bind (run row27061Orientation.signs 28 0x20a9a28790b4a094a964a86396b18691a29182919261b04191402130321092b632b6a6b496b463b490b461a4b364a6b3b04396b1b3412160))).map Grid.toRows)
private def box27061_12_gram8_run0 : Option (Grid 12) := box27061_12_gram8_run0Rows.map Grid.ofRows
private theorem box27061_12_gram8_run0_eq : (box27061_12_gram6_right.bind (run row27061Orientation.signs 28 0x20a9a28790b4a094a964a86396b18691a29182919261b04191402130321092b632b6a6b496b463b490b461a4b364a6b3b04396b1b3412160)) = box27061_12_gram8_run0 := by decide +kernel

private theorem box27061_12_gram8_run : box27061_12_gram6_right.bind (run row27061Orientation.signs 28 0x20a9a28790b4a094a964a86396b18691a29182919261b04191402130321092b632b6a6b496b463b490b461a4b364a6b3b04396b1b3412160) = box27061_12_gram8_run0 :=
  box27061_12_gram8_run0_eq

def box27061_12_gram8 : Tree 12 := .close 28 0x20a9a28790b4a094a964a86396b18691a29182919261b04191402130321092b632b6a6b496b463b490b461a4b364a6b3b04396b1b3412160
private theorem box27061_12_gram8_checked : box27061_12_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_12_gram8_run (by decide +kernel)

def box27061_12_gram6 : Tree 12 := .split 7 0x61a490a4a964a6536031639496b1 4 11 (-87876890276830) box27061_12_gram7 box27061_12_gram8
private theorem box27061_12_gram6_checked : box27061_12_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_12_gram6_run box27061_12_gram6_left_eq box27061_12_gram6_right_eq box27061_12_gram7_checked box27061_12_gram8_checked

private def box27061_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram5_right.bind (run row27061Orientation.signs 32 0xa287a863a6538691a29182915361926186216321924042302130321082a7a19465b1a2918291926132619240423021303210b16565b1326121303210b16532612130321065b132612160b1658691603192b632b6a1b561b5b261))).map Grid.toRows)
private def box27061_12_gram9_run0 : Option (Grid 12) := box27061_12_gram9_run0Rows.map Grid.ofRows
private theorem box27061_12_gram9_run0_eq : (box27061_12_gram5_right.bind (run row27061Orientation.signs 32 0xa287a863a6538691a29182915361926186216321924042302130321082a7a19465b1a2918291926132619240423021303210b16565b1326121303210b16532612130321065b132612160b1658691603192b632b6a1b561b5b261)) = box27061_12_gram9_run0 := by decide +kernel

private def box27061_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram9_run0.bind (run row27061Orientation.signs 13 0xa287a863a6538691a29182915361926186216321924042302130))).map Grid.toRows)
private def box27061_12_gram9_run32 : Option (Grid 12) := box27061_12_gram9_run32Rows.map Grid.ofRows
private theorem box27061_12_gram9_run32_eq : (box27061_12_gram9_run0.bind (run row27061Orientation.signs 13 0xa287a863a6538691a29182915361926186216321924042302130)) = box27061_12_gram9_run32 := by decide +kernel

private theorem box27061_12_gram9_run : box27061_12_gram5_right.bind (run row27061Orientation.signs 45 0xa287a863a6538691a29182915361926186216321924042302130321082a7a19465b1a2918291926132619240423021303210b16565b1326121303210b16532612130321065b132612160b1658691603192b632b6a1b561b5b261) = box27061_12_gram9_run32 :=
  run_from_eq row27061Orientation.signs 32 13 0xa287a863a6538691a29182915361926186216321924042302130321082a7a19465b1a2918291926132619240423021303210b16565b1326121303210b16532612130321065b132612160b1658691603192b632b6a1b561b5b261 box27061_12_gram9_run0_eq (box27061_12_gram9_run32_eq)

def box27061_12_gram9 : Tree 12 := .close 45 0xa287a863a6538691a29182915361926186216321924042302130321082a7a19465b1a2918291926132619240423021303210b16565b1326121303210b16532612130321065b132612160b1658691603192b632b6a1b561b5b261
private theorem box27061_12_gram9_checked : box27061_12_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_12_gram9_run (by decide +kernel)

def box27061_12_gram5 : Tree 12 := .split 2 0xb3a4b394 1 11 (103935762943493) box27061_12_gram6 box27061_12_gram9
private theorem box27061_12_gram5_checked : box27061_12_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_12_gram5_run box27061_12_gram5_left_eq box27061_12_gram5_right_eq box27061_12_gram6_checked box27061_12_gram9_checked

private def box27061_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_12_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4))).map Grid.toRows)
private def box27061_12_gram10_run0 : Option (Grid 12) := box27061_12_gram10_run0Rows.map Grid.ofRows
private theorem box27061_12_gram10_run0_eq : (box27061_12_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4)) = box27061_12_gram10_run0 := by decide +kernel

private theorem box27061_12_gram10_run : box27061_12_gram4_right.bind (run row27061Orientation.signs 2 0xb49696b4) = box27061_12_gram10_run0 :=
  box27061_12_gram10_run0_eq

def box27061_12_gram10 : Tree 12 := .close 2 0xb49696b4
private theorem box27061_12_gram10_checked : box27061_12_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_12_gram10_run (by decide +kernel)

def box27061_12_gram4 : Tree 12 := .split 2 0xb261b061 4 11 (-67447314012706) box27061_12_gram5 box27061_12_gram10
private theorem box27061_12_gram4_checked : box27061_12_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_12_gram4_run box27061_12_gram4_left_eq box27061_12_gram4_right_eq box27061_12_gram5_checked box27061_12_gram10_checked

def box27061_12_gram2 : Tree 12 := .split 0 0x0 1 11 (78153229123815) box27061_12_gram3 box27061_12_gram4
private theorem box27061_12_gram2_checked : box27061_12_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_12_gram2_run box27061_12_gram2_left_eq box27061_12_gram2_right_eq box27061_12_gram3_checked box27061_12_gram4_checked

def box27061_12_gram0 : Tree 12 := .split 9 0xa041b4a961a4a964a653a0439043b0619041 4 11 (-108306466540954) box27061_12_gram1 box27061_12_gram2
private theorem box27061_12_gram0_checked : box27061_12_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_12_start = true :=
  Tree.checkToFrom_split_eq box27061_12_gram0_run box27061_12_gram0_left_eq box27061_12_gram0_right_eq box27061_12_gram1_checked box27061_12_gram2_checked

def box27061_12 : CoherenceTree 12 := .box box27061_12_gram0

theorem box27061_12_checked : box27061_12.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27061_12_gram0)
    box27061_12_start_eq box27061_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
