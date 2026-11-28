module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12.Bounds

/-! # Gram checks for row 11138 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11138_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram0_left.bind (run row11138Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box11138_12_gram1_run0 : Option (Grid 12) := box11138_12_gram1_run0Rows.map Grid.ofRows
private theorem box11138_12_gram1_run0_eq : (box11138_12_gram0_left.bind (run row11138Orientation.signs 1 0x43a7)) = box11138_12_gram1_run0 := by decide +kernel

private theorem box11138_12_gram1_run : box11138_12_gram0_left.bind (run row11138Orientation.signs 1 0x43a7) = box11138_12_gram1_run0 :=
  box11138_12_gram1_run0_eq

private def box11138_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram1_run0 0 0 3 4 (72155035982992) false).map Grid.toRows)
private def box11138_12_gram1_left : Option (Grid 12) := box11138_12_gram1_leftRows.map Grid.ofRows
private theorem box11138_12_gram1_left_eq : splitChild? row11138Orientation.signs box11138_12_gram1_run0 0 0 3 4 (72155035982992) false = box11138_12_gram1_left := by decide +kernel

private def box11138_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram1_run0 0 0 3 4 (72155035982992) true).map Grid.toRows)
private def box11138_12_gram1_right : Option (Grid 12) := box11138_12_gram1_rightRows.map Grid.ofRows
private theorem box11138_12_gram1_right_eq : splitChild? row11138Orientation.signs box11138_12_gram1_run0 0 0 3 4 (72155035982992) true = box11138_12_gram1_right := by decide +kernel

private def box11138_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram1_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_12_gram2_run0 : Option (Grid 12) := box11138_12_gram2_run0Rows.map Grid.ofRows
private theorem box11138_12_gram2_run0_eq : (box11138_12_gram1_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_12_gram2_run0 := by decide +kernel

private theorem box11138_12_gram2_run : box11138_12_gram1_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_12_gram2_run0 :=
  box11138_12_gram2_run0_eq

private def box11138_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram2_run0 0 0 4 7 (-168903466976277) false).map Grid.toRows)
private def box11138_12_gram2_left : Option (Grid 12) := box11138_12_gram2_leftRows.map Grid.ofRows
private theorem box11138_12_gram2_left_eq : splitChild? row11138Orientation.signs box11138_12_gram2_run0 0 0 4 7 (-168903466976277) false = box11138_12_gram2_left := by decide +kernel

private def box11138_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram2_run0 0 0 4 7 (-168903466976277) true).map Grid.toRows)
private def box11138_12_gram2_right : Option (Grid 12) := box11138_12_gram2_rightRows.map Grid.ofRows
private theorem box11138_12_gram2_right_eq : splitChild? row11138Orientation.signs box11138_12_gram2_run0 0 0 4 7 (-168903466976277) true = box11138_12_gram2_right := by decide +kernel

private def box11138_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram2_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_12_gram3_run0 : Option (Grid 12) := box11138_12_gram3_run0Rows.map Grid.ofRows
private theorem box11138_12_gram3_run0_eq : (box11138_12_gram2_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_12_gram3_run0 := by decide +kernel

private theorem box11138_12_gram3_run : box11138_12_gram2_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_12_gram3_run0 :=
  box11138_12_gram3_run0_eq

def box11138_12_gram3 : Tree 12 := .close 1 0x7041
private theorem box11138_12_gram3_checked : box11138_12_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram3_run (by decide +kernel)

private theorem box11138_12_gram4_run : box11138_12_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_12_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_12_gram2_right

private def box11138_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram2_right 0 0 3 4 (49371598733725) false).map Grid.toRows)
private def box11138_12_gram4_left : Option (Grid 12) := box11138_12_gram4_leftRows.map Grid.ofRows
private theorem box11138_12_gram4_left_eq : splitChild? row11138Orientation.signs box11138_12_gram2_right 0 0 3 4 (49371598733725) false = box11138_12_gram4_left := by decide +kernel

private def box11138_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram2_right 0 0 3 4 (49371598733725) true).map Grid.toRows)
private def box11138_12_gram4_right : Option (Grid 12) := box11138_12_gram4_rightRows.map Grid.ofRows
private theorem box11138_12_gram4_right_eq : splitChild? row11138Orientation.signs box11138_12_gram2_right 0 0 3 4 (49371598733725) true = box11138_12_gram4_right := by decide +kernel

private def box11138_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram4_left.bind (run row11138Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11138_12_gram5_run0 : Option (Grid 12) := box11138_12_gram5_run0Rows.map Grid.ofRows
private theorem box11138_12_gram5_run0_eq : (box11138_12_gram4_left.bind (run row11138Orientation.signs 2 0x32404031)) = box11138_12_gram5_run0 := by decide +kernel

private theorem box11138_12_gram5_run : box11138_12_gram4_left.bind (run row11138Orientation.signs 2 0x32404031) = box11138_12_gram5_run0 :=
  box11138_12_gram5_run0_eq

private def box11138_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram5_run0 0 0 4 7 (-149059925500096) false).map Grid.toRows)
private def box11138_12_gram5_left : Option (Grid 12) := box11138_12_gram5_leftRows.map Grid.ofRows
private theorem box11138_12_gram5_left_eq : splitChild? row11138Orientation.signs box11138_12_gram5_run0 0 0 4 7 (-149059925500096) false = box11138_12_gram5_left := by decide +kernel

private def box11138_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram5_run0 0 0 4 7 (-149059925500096) true).map Grid.toRows)
private def box11138_12_gram5_right : Option (Grid 12) := box11138_12_gram5_rightRows.map Grid.ofRows
private theorem box11138_12_gram5_right_eq : splitChild? row11138Orientation.signs box11138_12_gram5_run0 0 0 4 7 (-149059925500096) true = box11138_12_gram5_right := by decide +kernel

private def box11138_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram5_left.bind (run row11138Orientation.signs 9 0xb4a984a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_12_gram6_run0 : Option (Grid 12) := box11138_12_gram6_run0Rows.map Grid.ofRows
private theorem box11138_12_gram6_run0_eq : (box11138_12_gram5_left.bind (run row11138Orientation.signs 9 0xb4a984a7a964a86363a763a4a67497648473)) = box11138_12_gram6_run0 := by decide +kernel

private theorem box11138_12_gram6_run : box11138_12_gram5_left.bind (run row11138Orientation.signs 9 0xb4a984a7a964a86363a763a4a67497648473) = box11138_12_gram6_run0 :=
  box11138_12_gram6_run0_eq

private def box11138_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram6_run0 0 0 3 4 (37979880109091) false).map Grid.toRows)
private def box11138_12_gram6_left : Option (Grid 12) := box11138_12_gram6_leftRows.map Grid.ofRows
private theorem box11138_12_gram6_left_eq : splitChild? row11138Orientation.signs box11138_12_gram6_run0 0 0 3 4 (37979880109091) false = box11138_12_gram6_left := by decide +kernel

private def box11138_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram6_run0 0 0 3 4 (37979880109091) true).map Grid.toRows)
private def box11138_12_gram6_right : Option (Grid 12) := box11138_12_gram6_rightRows.map Grid.ofRows
private theorem box11138_12_gram6_right_eq : splitChild? row11138Orientation.signs box11138_12_gram6_run0 0 0 3 4 (37979880109091) true = box11138_12_gram6_right := by decide +kernel

private def box11138_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram6_left.bind (run row11138Orientation.signs 6 0xa84384b998a78473a8434031))).map Grid.toRows)
private def box11138_12_gram7_run0 : Option (Grid 12) := box11138_12_gram7_run0Rows.map Grid.ofRows
private theorem box11138_12_gram7_run0_eq : (box11138_12_gram6_left.bind (run row11138Orientation.signs 6 0xa84384b998a78473a8434031)) = box11138_12_gram7_run0 := by decide +kernel

private theorem box11138_12_gram7_run : box11138_12_gram6_left.bind (run row11138Orientation.signs 6 0xa84384b998a78473a8434031) = box11138_12_gram7_run0 :=
  box11138_12_gram7_run0_eq

private def box11138_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram7_run0 0 0 4 7 (-158981696238187) false).map Grid.toRows)
private def box11138_12_gram7_left : Option (Grid 12) := box11138_12_gram7_leftRows.map Grid.ofRows
private theorem box11138_12_gram7_left_eq : splitChild? row11138Orientation.signs box11138_12_gram7_run0 0 0 4 7 (-158981696238187) false = box11138_12_gram7_left := by decide +kernel

private def box11138_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram7_run0 0 0 4 7 (-158981696238187) true).map Grid.toRows)
private def box11138_12_gram7_right : Option (Grid 12) := box11138_12_gram7_rightRows.map Grid.ofRows
private theorem box11138_12_gram7_right_eq : splitChild? row11138Orientation.signs box11138_12_gram7_run0 0 0 4 7 (-158981696238187) true = box11138_12_gram7_right := by decide +kernel

private def box11138_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram7_left.bind (run row11138Orientation.signs 32 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4b384a8648264b493b2438043213084b998a793a7a39732b4b384a964a864a164b493b24384b9b498b39898a793a76194a974a874a6749374a174917497648473))).map Grid.toRows)
private def box11138_12_gram8_run0 : Option (Grid 12) := box11138_12_gram8_run0Rows.map Grid.ofRows
private theorem box11138_12_gram8_run0_eq : (box11138_12_gram7_left.bind (run row11138Orientation.signs 32 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4b384a8648264b493b2438043213084b998a793a7a39732b4b384a964a864a164b493b24384b9b498b39898a793a76194a974a874a6749374a174917497648473)) = box11138_12_gram8_run0 := by decide +kernel

private def box11138_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram8_run0.bind (run row11138Orientation.signs 18 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4))).map Grid.toRows)
private def box11138_12_gram8_run32 : Option (Grid 12) := box11138_12_gram8_run32Rows.map Grid.ofRows
private theorem box11138_12_gram8_run32_eq : (box11138_12_gram8_run0.bind (run row11138Orientation.signs 18 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4)) = box11138_12_gram8_run32 := by decide +kernel

private theorem box11138_12_gram8_run : box11138_12_gram7_left.bind (run row11138Orientation.signs 50 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4b384a8648264b493b2438043213084b998a793a7a39732b4b384a964a864a164b493b24384b9b498b39898a793a76194a974a874a6749374a174917497648473) = box11138_12_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 18 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4b384a8648264b493b2438043213084b998a793a7a39732b4b384a964a864a164b493b24384b9b498b39898a793a76194a974a874a6749374a174917497648473 box11138_12_gram8_run0_eq (box11138_12_gram8_run32_eq)

def box11138_12_gram8 : Tree 12 := .close 50 0x42b8b2a582b4ba93b4938243b342a26142802130321084b998a793a7a397a38782b432b4b384a8648264b493b2438043213084b998a793a7a39732b4b384a964a864a164b493b24384b9b498b39898a793a76194a974a874a6749374a174917497648473
private theorem box11138_12_gram8_checked : box11138_12_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram8_run (by decide +kernel)

private def box11138_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram7_right.bind (run row11138Orientation.signs 32 0xb2a5b284ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493a843b243213084b998a793a7a38732b4b384a864b493a84384b9b39898a7a964a8649364826484b998a763a4a974a67493749764))).map Grid.toRows)
private def box11138_12_gram9_run0 : Option (Grid 12) := box11138_12_gram9_run0Rows.map Grid.ofRows
private theorem box11138_12_gram9_run0_eq : (box11138_12_gram7_right.bind (run row11138Orientation.signs 32 0xb2a5b284ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493a843b243213084b998a793a7a38732b4b384a864b493a84384b9b39898a7a964a8649364826484b998a763a4a974a67493749764)) = box11138_12_gram9_run0 := by decide +kernel

private def box11138_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram9_run0.bind (run row11138Orientation.signs 10 0xb2a5b284ba93b493a2438243b342321084b998a7))).map Grid.toRows)
private def box11138_12_gram9_run32 : Option (Grid 12) := box11138_12_gram9_run32Rows.map Grid.ofRows
private theorem box11138_12_gram9_run32_eq : (box11138_12_gram9_run0.bind (run row11138Orientation.signs 10 0xb2a5b284ba93b493a2438243b342321084b998a7)) = box11138_12_gram9_run32 := by decide +kernel

private theorem box11138_12_gram9_run : box11138_12_gram7_right.bind (run row11138Orientation.signs 42 0xb2a5b284ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493a843b243213084b998a793a7a38732b4b384a864b493a84384b9b39898a7a964a8649364826484b998a763a4a974a67493749764) = box11138_12_gram9_run32 :=
  run_from_eq row11138Orientation.signs 32 10 0xb2a5b284ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493a843b243213084b998a793a7a38732b4b384a864b493a84384b9b39898a7a964a8649364826484b998a763a4a974a67493749764 box11138_12_gram9_run0_eq (box11138_12_gram9_run32_eq)

def box11138_12_gram9 : Tree 12 := .close 42 0xb2a5b284ba93b493a2438243b342321084b998a793a7a38782b4b384a864b493a843b243213084b998a793a7a38732b4b384a864b493a84384b9b39898a7a964a8649364826484b998a763a4a974a67493749764
private theorem box11138_12_gram9_checked : box11138_12_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram9_run (by decide +kernel)

def box11138_12_gram7 : Tree 12 := .split 6 0xa84384b998a78473a8434031 4 7 (-158981696238187) box11138_12_gram8 box11138_12_gram9
private theorem box11138_12_gram7_checked : box11138_12_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram7_run box11138_12_gram7_left_eq box11138_12_gram7_right_eq box11138_12_gram8_checked box11138_12_gram9_checked

private def box11138_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram6_right.bind (run row11138Orientation.signs 32 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031))).map Grid.toRows)
private def box11138_12_gram10_run0 : Option (Grid 12) := box11138_12_gram10_run0Rows.map Grid.ofRows
private theorem box11138_12_gram10_run0_eq : (box11138_12_gram6_right.bind (run row11138Orientation.signs 32 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031)) = box11138_12_gram10_run0 := by decide +kernel

private def box11138_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram10_run0.bind (run row11138Orientation.signs 4 0x42b8b497b2a5b493))).map Grid.toRows)
private def box11138_12_gram10_run32 : Option (Grid 12) := box11138_12_gram10_run32Rows.map Grid.ofRows
private theorem box11138_12_gram10_run32_eq : (box11138_12_gram10_run0.bind (run row11138Orientation.signs 4 0x42b8b497b2a5b493)) = box11138_12_gram10_run32 := by decide +kernel

private theorem box11138_12_gram10_run : box11138_12_gram6_right.bind (run row11138Orientation.signs 36 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031) = box11138_12_gram10_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031 box11138_12_gram10_run0_eq (box11138_12_gram10_run32_eq)

def box11138_12_gram10 : Tree 12 := .close 36 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031
private theorem box11138_12_gram10_checked : box11138_12_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram10_run (by decide +kernel)

def box11138_12_gram6 : Tree 12 := .split 9 0xb4a984a7a964a86363a763a4a67497648473 3 4 (37979880109091) box11138_12_gram7 box11138_12_gram10
private theorem box11138_12_gram6_checked : box11138_12_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram6_run box11138_12_gram6_left_eq box11138_12_gram6_right_eq box11138_12_gram7_checked box11138_12_gram10_checked

private def box11138_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a964827363a472a4a6749764))).map Grid.toRows)
private def box11138_12_gram11_run0 : Option (Grid 12) := box11138_12_gram11_run0Rows.map Grid.ofRows
private theorem box11138_12_gram11_run0_eq : (box11138_12_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a964827363a472a4a6749764)) = box11138_12_gram11_run0 := by decide +kernel

private theorem box11138_12_gram11_run : box11138_12_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a964827363a472a4a6749764) = box11138_12_gram11_run0 :=
  box11138_12_gram11_run0_eq

private def box11138_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram11_run0 0 0 3 4 (37979880109091) false).map Grid.toRows)
private def box11138_12_gram11_left : Option (Grid 12) := box11138_12_gram11_leftRows.map Grid.ofRows
private theorem box11138_12_gram11_left_eq : splitChild? row11138Orientation.signs box11138_12_gram11_run0 0 0 3 4 (37979880109091) false = box11138_12_gram11_left := by decide +kernel

private def box11138_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram11_run0 0 0 3 4 (37979880109091) true).map Grid.toRows)
private def box11138_12_gram11_right : Option (Grid 12) := box11138_12_gram11_rightRows.map Grid.ofRows
private theorem box11138_12_gram11_right_eq : splitChild? row11138Orientation.signs box11138_12_gram11_run0 0 0 3 4 (37979880109091) true = box11138_12_gram11_right := by decide +kernel

private def box11138_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram11_left.bind (run row11138Orientation.signs 9 0xa8439364847384a76374a863324063a44031))).map Grid.toRows)
private def box11138_12_gram12_run0 : Option (Grid 12) := box11138_12_gram12_run0Rows.map Grid.ofRows
private theorem box11138_12_gram12_run0_eq : (box11138_12_gram11_left.bind (run row11138Orientation.signs 9 0xa8439364847384a76374a863324063a44031)) = box11138_12_gram12_run0 := by decide +kernel

private theorem box11138_12_gram12_run : box11138_12_gram11_left.bind (run row11138Orientation.signs 9 0xa8439364847384a76374a863324063a44031) = box11138_12_gram12_run0 :=
  box11138_12_gram12_run0_eq

private def box11138_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram12_run0 0 0 4 7 (-139138154762005) false).map Grid.toRows)
private def box11138_12_gram12_left : Option (Grid 12) := box11138_12_gram12_leftRows.map Grid.ofRows
private theorem box11138_12_gram12_left_eq : splitChild? row11138Orientation.signs box11138_12_gram12_run0 0 0 4 7 (-139138154762005) false = box11138_12_gram12_left := by decide +kernel

private def box11138_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram12_run0 0 0 4 7 (-139138154762005) true).map Grid.toRows)
private def box11138_12_gram12_right : Option (Grid 12) := box11138_12_gram12_rightRows.map Grid.ofRows
private theorem box11138_12_gram12_right_eq : splitChild? row11138Orientation.signs box11138_12_gram12_run0 0 0 4 7 (-139138154762005) true = box11138_12_gram12_right := by decide +kernel

private def box11138_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram12_left.bind (run row11138Orientation.signs 14 0x42b8b2a582b4b284ba93b493a2438243b39898a7a397937497648264))).map Grid.toRows)
private def box11138_12_gram13_run0 : Option (Grid 12) := box11138_12_gram13_run0Rows.map Grid.ofRows
private theorem box11138_12_gram13_run0_eq : (box11138_12_gram12_left.bind (run row11138Orientation.signs 14 0x42b8b2a582b4b284ba93b493a2438243b39898a7a397937497648264)) = box11138_12_gram13_run0 := by decide +kernel

private theorem box11138_12_gram13_run : box11138_12_gram12_left.bind (run row11138Orientation.signs 14 0x42b8b2a582b4b284ba93b493a2438243b39898a7a397937497648264) = box11138_12_gram13_run0 :=
  box11138_12_gram13_run0_eq

def box11138_12_gram13 : Tree 12 := .close 14 0x42b8b2a582b4b284ba93b493a2438243b39898a7a397937497648264
private theorem box11138_12_gram13_checked : box11138_12_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram13_run (by decide +kernel)

private def box11138_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473))).map Grid.toRows)
private def box11138_12_gram14_run0 : Option (Grid 12) := box11138_12_gram14_run0Rows.map Grid.ofRows
private theorem box11138_12_gram14_run0_eq : (box11138_12_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473)) = box11138_12_gram14_run0 := by decide +kernel

private theorem box11138_12_gram14_run : box11138_12_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473) = box11138_12_gram14_run0 :=
  box11138_12_gram14_run0_eq

def box11138_12_gram14 : Tree 12 := .close 11 0xb2a5b284ba93b493a2438243a397b384937482648473
private theorem box11138_12_gram14_checked : box11138_12_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram14_run (by decide +kernel)

def box11138_12_gram12 : Tree 12 := .split 9 0xa8439364847384a76374a863324063a44031 4 7 (-139138154762005) box11138_12_gram13 box11138_12_gram14
private theorem box11138_12_gram12_checked : box11138_12_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram12_run box11138_12_gram12_left_eq box11138_12_gram12_right_eq box11138_12_gram13_checked box11138_12_gram14_checked

private def box11138_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram11_right.bind (run row11138Orientation.signs 30 0x824384b9b39898a7a8729372824384b998a7a872824384b998a79286a872824384b998a7a872824384a772a38273a863a24363423240937493644031))).map Grid.toRows)
private def box11138_12_gram15_run0 : Option (Grid 12) := box11138_12_gram15_run0Rows.map Grid.ofRows
private theorem box11138_12_gram15_run0_eq : (box11138_12_gram11_right.bind (run row11138Orientation.signs 30 0x824384b9b39898a7a8729372824384b998a7a872824384b998a79286a872824384b998a7a872824384a772a38273a863a24363423240937493644031)) = box11138_12_gram15_run0 := by decide +kernel

private theorem box11138_12_gram15_run : box11138_12_gram11_right.bind (run row11138Orientation.signs 30 0x824384b9b39898a7a8729372824384b998a7a872824384b998a79286a872824384b998a7a872824384a772a38273a863a24363423240937493644031) = box11138_12_gram15_run0 :=
  box11138_12_gram15_run0_eq

private def box11138_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram15_run0 0 0 4 7 (-139138154762005) false).map Grid.toRows)
private def box11138_12_gram15_left : Option (Grid 12) := box11138_12_gram15_leftRows.map Grid.ofRows
private theorem box11138_12_gram15_left_eq : splitChild? row11138Orientation.signs box11138_12_gram15_run0 0 0 4 7 (-139138154762005) false = box11138_12_gram15_left := by decide +kernel

private def box11138_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram15_run0 0 0 4 7 (-139138154762005) true).map Grid.toRows)
private def box11138_12_gram15_right : Option (Grid 12) := box11138_12_gram15_rightRows.map Grid.ofRows
private theorem box11138_12_gram15_right_eq : splitChild? row11138Orientation.signs box11138_12_gram15_run0 0 0 4 7 (-139138154762005) true = box11138_12_gram15_right := by decide +kernel

private def box11138_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram15_left.bind (run row11138Orientation.signs 31 0x82b992b898a7b2a5b284a8648264ba93b493a8438243b34284b9b39898a74286a9649364b493a843b243824384b9b39898a763a4a674937497648473a872))).map Grid.toRows)
private def box11138_12_gram16_run0 : Option (Grid 12) := box11138_12_gram16_run0Rows.map Grid.ofRows
private theorem box11138_12_gram16_run0_eq : (box11138_12_gram15_left.bind (run row11138Orientation.signs 31 0x82b992b898a7b2a5b284a8648264ba93b493a8438243b34284b9b39898a74286a9649364b493a843b243824384b9b39898a763a4a674937497648473a872)) = box11138_12_gram16_run0 := by decide +kernel

private theorem box11138_12_gram16_run : box11138_12_gram15_left.bind (run row11138Orientation.signs 31 0x82b992b898a7b2a5b284a8648264ba93b493a8438243b34284b9b39898a74286a9649364b493a843b243824384b9b39898a763a4a674937497648473a872) = box11138_12_gram16_run0 :=
  box11138_12_gram16_run0_eq

def box11138_12_gram16 : Tree 12 := .close 31 0x82b992b898a7b2a5b284a8648264ba93b493a8438243b34284b9b39898a74286a9649364b493a843b243824384b9b39898a763a4a674937497648473a872
private theorem box11138_12_gram16_checked : box11138_12_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram16_run (by decide +kernel)

private def box11138_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram15_right.bind (run row11138Orientation.signs 23 0xb493b482b342934282408420b498b39898a742869376b284328493746374a864976482648473b2438043a8728462))).map Grid.toRows)
private def box11138_12_gram17_run0 : Option (Grid 12) := box11138_12_gram17_run0Rows.map Grid.ofRows
private theorem box11138_12_gram17_run0_eq : (box11138_12_gram15_right.bind (run row11138Orientation.signs 23 0xb493b482b342934282408420b498b39898a742869376b284328493746374a864976482648473b2438043a8728462)) = box11138_12_gram17_run0 := by decide +kernel

private theorem box11138_12_gram17_run : box11138_12_gram15_right.bind (run row11138Orientation.signs 23 0xb493b482b342934282408420b498b39898a742869376b284328493746374a864976482648473b2438043a8728462) = box11138_12_gram17_run0 :=
  box11138_12_gram17_run0_eq

def box11138_12_gram17 : Tree 12 := .close 23 0xb493b482b342934282408420b498b39898a742869376b284328493746374a864976482648473b2438043a8728462
private theorem box11138_12_gram17_checked : box11138_12_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram17_run (by decide +kernel)

def box11138_12_gram15 : Tree 12 := .split 30 0x824384b9b39898a7a8729372824384b998a7a872824384b998a79286a872824384b998a7a872824384a772a38273a863a24363423240937493644031 4 7 (-139138154762005) box11138_12_gram16 box11138_12_gram17
private theorem box11138_12_gram15_checked : box11138_12_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram15_run box11138_12_gram15_left_eq box11138_12_gram15_right_eq box11138_12_gram16_checked box11138_12_gram17_checked

def box11138_12_gram11 : Tree 12 := .split 7 0xb4a9a964827363a472a4a6749764 3 4 (37979880109091) box11138_12_gram12 box11138_12_gram15
private theorem box11138_12_gram11_checked : box11138_12_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram11_run box11138_12_gram11_left_eq box11138_12_gram11_right_eq box11138_12_gram12_checked box11138_12_gram15_checked

def box11138_12_gram5 : Tree 12 := .split 2 0x32404031 4 7 (-149059925500096) box11138_12_gram6 box11138_12_gram11
private theorem box11138_12_gram5_checked : box11138_12_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram5_run box11138_12_gram5_left_eq box11138_12_gram5_right_eq box11138_12_gram6_checked box11138_12_gram11_checked

private def box11138_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram4_right.bind (run row11138Orientation.signs 4 0x8230324090414031))).map Grid.toRows)
private def box11138_12_gram18_run0 : Option (Grid 12) := box11138_12_gram18_run0Rows.map Grid.ofRows
private theorem box11138_12_gram18_run0_eq : (box11138_12_gram4_right.bind (run row11138Orientation.signs 4 0x8230324090414031)) = box11138_12_gram18_run0 := by decide +kernel

private theorem box11138_12_gram18_run : box11138_12_gram4_right.bind (run row11138Orientation.signs 4 0x8230324090414031) = box11138_12_gram18_run0 :=
  box11138_12_gram18_run0_eq

private def box11138_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram18_run0 0 0 4 7 (-149059925500096) false).map Grid.toRows)
private def box11138_12_gram18_left : Option (Grid 12) := box11138_12_gram18_leftRows.map Grid.ofRows
private theorem box11138_12_gram18_left_eq : splitChild? row11138Orientation.signs box11138_12_gram18_run0 0 0 4 7 (-149059925500096) false = box11138_12_gram18_left := by decide +kernel

private def box11138_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram18_run0 0 0 4 7 (-149059925500096) true).map Grid.toRows)
private def box11138_12_gram18_right : Option (Grid 12) := box11138_12_gram18_rightRows.map Grid.ofRows
private theorem box11138_12_gram18_right_eq : splitChild? row11138Orientation.signs box11138_12_gram18_run0 0 0 4 7 (-149059925500096) true = box11138_12_gram18_right := by decide +kernel

private def box11138_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram18_left.bind (run row11138Orientation.signs 32 0x4362324042b8b497b783b3423240b398b2849864b493b243824084b9b498b39898a784a7a96493644263a84063a7a0976394b384a974a674937490749764847380737043))).map Grid.toRows)
private def box11138_12_gram19_run0 : Option (Grid 12) := box11138_12_gram19_run0Rows.map Grid.ofRows
private theorem box11138_12_gram19_run0_eq : (box11138_12_gram18_left.bind (run row11138Orientation.signs 32 0x4362324042b8b497b783b3423240b398b2849864b493b243824084b9b498b39898a784a7a96493644263a84063a7a0976394b384a974a674937490749764847380737043)) = box11138_12_gram19_run0 := by decide +kernel

private def box11138_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram19_run0.bind (run row11138Orientation.signs 2 0x43623240))).map Grid.toRows)
private def box11138_12_gram19_run32 : Option (Grid 12) := box11138_12_gram19_run32Rows.map Grid.ofRows
private theorem box11138_12_gram19_run32_eq : (box11138_12_gram19_run0.bind (run row11138Orientation.signs 2 0x43623240)) = box11138_12_gram19_run32 := by decide +kernel

private theorem box11138_12_gram19_run : box11138_12_gram18_left.bind (run row11138Orientation.signs 34 0x4362324042b8b497b783b3423240b398b2849864b493b243824084b9b498b39898a784a7a96493644263a84063a7a0976394b384a974a674937490749764847380737043) = box11138_12_gram19_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0x4362324042b8b497b783b3423240b398b2849864b493b243824084b9b498b39898a784a7a96493644263a84063a7a0976394b384a974a674937490749764847380737043 box11138_12_gram19_run0_eq (box11138_12_gram19_run32_eq)

def box11138_12_gram19 : Tree 12 := .close 34 0x4362324042b8b497b783b3423240b398b2849864b493b243824084b9b498b39898a784a7a96493644263a84063a7a0976394b384a974a674937490749764847380737043
private theorem box11138_12_gram19_checked : box11138_12_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram19_run (by decide +kernel)

private def box11138_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram18_right.bind (run row11138Orientation.signs 11 0x84b9b4a998a784a7a964a863634263a7a67493749764))).map Grid.toRows)
private def box11138_12_gram20_run0 : Option (Grid 12) := box11138_12_gram20_run0Rows.map Grid.ofRows
private theorem box11138_12_gram20_run0_eq : (box11138_12_gram18_right.bind (run row11138Orientation.signs 11 0x84b9b4a998a784a7a964a863634263a7a67493749764)) = box11138_12_gram20_run0 := by decide +kernel

private theorem box11138_12_gram20_run : box11138_12_gram18_right.bind (run row11138Orientation.signs 11 0x84b9b4a998a784a7a964a863634263a7a67493749764) = box11138_12_gram20_run0 :=
  box11138_12_gram20_run0_eq

private def box11138_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram20_run0 0 0 3 4 (60763317358358) false).map Grid.toRows)
private def box11138_12_gram20_left : Option (Grid 12) := box11138_12_gram20_leftRows.map Grid.ofRows
private theorem box11138_12_gram20_left_eq : splitChild? row11138Orientation.signs box11138_12_gram20_run0 0 0 3 4 (60763317358358) false = box11138_12_gram20_left := by decide +kernel

private def box11138_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram20_run0 0 0 3 4 (60763317358358) true).map Grid.toRows)
private def box11138_12_gram20_right : Option (Grid 12) := box11138_12_gram20_rightRows.map Grid.ofRows
private theorem box11138_12_gram20_right_eq : splitChild? row11138Orientation.signs box11138_12_gram20_run0 0 0 3 4 (60763317358358) true = box11138_12_gram20_right := by decide +kernel

private def box11138_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9b39898a786a7428693648273a863214380438462906263428240324084b998a786a79286427660a4608472a384738273a863a2438243a0438043634240313240))).map Grid.toRows)
private def box11138_12_gram21_run0 : Option (Grid 12) := box11138_12_gram21_run0Rows.map Grid.ofRows
private theorem box11138_12_gram21_run0_eq : (box11138_12_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9b39898a786a7428693648273a863214380438462906263428240324084b998a786a79286427660a4608472a384738273a863a2438243a0438043634240313240)) = box11138_12_gram21_run0 := by decide +kernel

private def box11138_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram21_run0.bind (run row11138Orientation.signs 30 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9))).map Grid.toRows)
private def box11138_12_gram21_run32 : Option (Grid 12) := box11138_12_gram21_run32Rows.map Grid.ofRows
private theorem box11138_12_gram21_run32_eq : (box11138_12_gram21_run0.bind (run row11138Orientation.signs 30 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9)) = box11138_12_gram21_run32 := by decide +kernel

private theorem box11138_12_gram21_run : box11138_12_gram20_left.bind (run row11138Orientation.signs 62 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9b39898a786a7428693648273a863214380438462906263428240324084b998a786a79286427660a4608472a384738273a863a2438243a0438043634240313240) = box11138_12_gram21_run32 :=
  run_from_eq row11138Orientation.signs 32 30 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9b39898a786a7428693648273a863214380438462906263428240324084b998a786a79286427660a4608472a384738273a863a2438243a0438043634240313240 box11138_12_gram21_run0_eq (box11138_12_gram21_run32_eq)

def box11138_12_gram21 : Tree 12 := .close 62 0x43b993b8b39898a7b394a864b4829340824084b9b2439043b4828462906282403240b3989286428660848273b24380438462726193408240324084b9b39898a786a7428693648273a863214380438462906263428240324084b998a786a79286427660a4608472a384738273a863a2438243a0438043634240313240
private theorem box11138_12_gram21_checked : box11138_12_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram21_run (by decide +kernel)

private def box11138_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram20_right.bind (run row11138Orientation.signs 27 0x42b8b497b493b783b3423240b39898a74286b493b243a8408240324084b9b39898a786a79374936484738273a863a043804363424031))).map Grid.toRows)
private def box11138_12_gram22_run0 : Option (Grid 12) := box11138_12_gram22_run0Rows.map Grid.ofRows
private theorem box11138_12_gram22_run0_eq : (box11138_12_gram20_right.bind (run row11138Orientation.signs 27 0x42b8b497b493b783b3423240b39898a74286b493b243a8408240324084b9b39898a786a79374936484738273a863a043804363424031)) = box11138_12_gram22_run0 := by decide +kernel

private theorem box11138_12_gram22_run : box11138_12_gram20_right.bind (run row11138Orientation.signs 27 0x42b8b497b493b783b3423240b39898a74286b493b243a8408240324084b9b39898a786a79374936484738273a863a043804363424031) = box11138_12_gram22_run0 :=
  box11138_12_gram22_run0_eq

def box11138_12_gram22 : Tree 12 := .close 27 0x42b8b497b493b783b3423240b39898a74286b493b243a8408240324084b9b39898a786a79374936484738273a863a043804363424031
private theorem box11138_12_gram22_checked : box11138_12_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram22_run (by decide +kernel)

def box11138_12_gram20 : Tree 12 := .split 11 0x84b9b4a998a784a7a964a863634263a7a67493749764 3 4 (60763317358358) box11138_12_gram21 box11138_12_gram22
private theorem box11138_12_gram20_checked : box11138_12_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram20_run box11138_12_gram20_left_eq box11138_12_gram20_right_eq box11138_12_gram21_checked box11138_12_gram22_checked

def box11138_12_gram18 : Tree 12 := .split 4 0x8230324090414031 4 7 (-149059925500096) box11138_12_gram19 box11138_12_gram20
private theorem box11138_12_gram18_checked : box11138_12_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram18_run box11138_12_gram18_left_eq box11138_12_gram18_right_eq box11138_12_gram19_checked box11138_12_gram20_checked

def box11138_12_gram4 : Tree 12 := .split 0 0x0 3 4 (49371598733725) box11138_12_gram5 box11138_12_gram18
private theorem box11138_12_gram4_checked : box11138_12_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram4_run box11138_12_gram4_left_eq box11138_12_gram4_right_eq box11138_12_gram5_checked box11138_12_gram18_checked

def box11138_12_gram2 : Tree 12 := .split 1 0x3210 4 7 (-168903466976277) box11138_12_gram3 box11138_12_gram4
private theorem box11138_12_gram2_checked : box11138_12_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram2_run box11138_12_gram2_left_eq box11138_12_gram2_right_eq box11138_12_gram3_checked box11138_12_gram4_checked

private def box11138_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram1_right.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a043904370434031743084b998a74387a674976490414031743084b998a793a74387a9648473a863704340314387a674937463749764847374305397b3749374704353424031))).map Grid.toRows)
private def box11138_12_gram23_run0 : Option (Grid 12) := box11138_12_gram23_run0Rows.map Grid.ofRows
private theorem box11138_12_gram23_run0_eq : (box11138_12_gram1_right.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a043904370434031743084b998a74387a674976490414031743084b998a793a74387a9648473a863704340314387a674937463749764847374305397b3749374704353424031)) = box11138_12_gram23_run0 := by decide +kernel

private def box11138_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run0.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a04390437043))).map Grid.toRows)
private def box11138_12_gram23_run32 : Option (Grid 12) := box11138_12_gram23_run32Rows.map Grid.ofRows
private theorem box11138_12_gram23_run32_eq : (box11138_12_gram23_run0.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a04390437043)) = box11138_12_gram23_run32 := by decide +kernel

private def box11138_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run32.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a097))).map Grid.toRows)
private def box11138_12_gram23_run64 : Option (Grid 12) := box11138_12_gram23_run64Rows.map Grid.ofRows
private theorem box11138_12_gram23_run64_eq : (box11138_12_gram23_run32.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a097)) = box11138_12_gram23_run64 := by decide +kernel

private def box11138_12_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run64.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b398))).map Grid.toRows)
private def box11138_12_gram23_run96 : Option (Grid 12) := box11138_12_gram23_run96Rows.map Grid.ofRows
private theorem box11138_12_gram23_run96_eq : (box11138_12_gram23_run64.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b398)) = box11138_12_gram23_run96 := by decide +kernel

private def box11138_12_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run96.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a8408540))).map Grid.toRows)
private def box11138_12_gram23_run128 : Option (Grid 12) := box11138_12_gram23_run128Rows.map Grid.ofRows
private theorem box11138_12_gram23_run128_eq : (box11138_12_gram23_run96.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a8408540)) = box11138_12_gram23_run128 := by decide +kernel

private def box11138_12_gram23_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run128.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031))).map Grid.toRows)
private def box11138_12_gram23_run160 : Option (Grid 12) := box11138_12_gram23_run160Rows.map Grid.ofRows
private theorem box11138_12_gram23_run160_eq : (box11138_12_gram23_run128.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031)) = box11138_12_gram23_run160 := by decide +kernel

private def box11138_12_gram23_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run160.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a840))).map Grid.toRows)
private def box11138_12_gram23_run192 : Option (Grid 12) := box11138_12_gram23_run192Rows.map Grid.ofRows
private theorem box11138_12_gram23_run192_eq : (box11138_12_gram23_run160.bind (run row11138Orientation.signs 32 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a840)) = box11138_12_gram23_run192 := by decide +kernel

private def box11138_12_gram23_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_run192.bind (run row11138Orientation.signs 7 0xb09898a74263b243b0439043b062))).map Grid.toRows)
private def box11138_12_gram23_run224 : Option (Grid 12) := box11138_12_gram23_run224Rows.map Grid.ofRows
private theorem box11138_12_gram23_run224_eq : (box11138_12_gram23_run192.bind (run row11138Orientation.signs 7 0xb09898a74263b243b0439043b062)) = box11138_12_gram23_run224 := by decide +kernel

private theorem box11138_12_gram23_run : box11138_12_gram1_right.bind (run row11138Orientation.signs 231 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a043904370434031743084b998a74387a674976490414031743084b998a793a74387a9648473a863704340314387a674937463749764847374305397b3749374704353424031) = box11138_12_gram23_run224 :=
  run_from_eq row11138Orientation.signs 32 199 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a043904370434031743084b998a74387a674976490414031743084b998a793a74387a9648473a863704340314387a674937463749764847374305397b3749374704353424031 box11138_12_gram23_run0_eq (run_from_eq row11138Orientation.signs 32 167 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a04390437043 box11138_12_gram23_run32_eq (run_from_eq row11138Orientation.signs 32 135 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a097 box11138_12_gram23_run64_eq (run_from_eq row11138Orientation.signs 32 103 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b398 box11138_12_gram23_run96_eq (run_from_eq row11138Orientation.signs 32 71 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a8408540 box11138_12_gram23_run128_eq (run_from_eq row11138Orientation.signs 32 39 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031 box11138_12_gram23_run160_eq (run_from_eq row11138Orientation.signs 32 7 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a840 box11138_12_gram23_run192_eq (box11138_12_gram23_run224_eq)))))))

private def box11138_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram23_run224 0 0 3 4 (88293683486172) false).map Grid.toRows)
private def box11138_12_gram23_left : Option (Grid 12) := box11138_12_gram23_leftRows.map Grid.ofRows
private theorem box11138_12_gram23_left_eq : splitChild? row11138Orientation.signs box11138_12_gram23_run224 0 0 3 4 (88293683486172) false = box11138_12_gram23_left := by decide +kernel

private def box11138_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_12_gram23_run224 0 0 3 4 (88293683486172) true).map Grid.toRows)
private def box11138_12_gram23_right : Option (Grid 12) := box11138_12_gram23_rightRows.map Grid.ofRows
private theorem box11138_12_gram23_right_eq : splitChild? row11138Orientation.signs box11138_12_gram23_run224 0 0 3 4 (88293683486172) true = box11138_12_gram23_right := by decide +kernel

private def box11138_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_left.bind (run row11138Orientation.signs 17 0x9840983080b990b898a7937498649764936474838473807390437043b0424031b490))).map Grid.toRows)
private def box11138_12_gram24_run0 : Option (Grid 12) := box11138_12_gram24_run0Rows.map Grid.ofRows
private theorem box11138_12_gram24_run0_eq : (box11138_12_gram23_left.bind (run row11138Orientation.signs 17 0x9840983080b990b898a7937498649764936474838473807390437043b0424031b490)) = box11138_12_gram24_run0 := by decide +kernel

private theorem box11138_12_gram24_run : box11138_12_gram23_left.bind (run row11138Orientation.signs 17 0x9840983080b990b898a7937498649764936474838473807390437043b0424031b490) = box11138_12_gram24_run0 :=
  box11138_12_gram24_run0_eq

def box11138_12_gram24 : Tree 12 := .close 17 0x9840983080b990b898a7937498649764936474838473807390437043b0424031b490
private theorem box11138_12_gram24_checked : box11138_12_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box11138_12_gram24_run (by decide +kernel)

private def box11138_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_12_gram23_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_12_gram25_run0 : Option (Grid 12) := box11138_12_gram25_run0Rows.map Grid.ofRows
private theorem box11138_12_gram25_run0_eq : (box11138_12_gram23_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_12_gram25_run0 := by decide +kernel

private theorem box11138_12_gram25_run : box11138_12_gram23_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_12_gram25_run0 :=
  box11138_12_gram25_run0_eq

def box11138_12_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_12_gram25_checked : box11138_12_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box11138_12_gram25_run (by decide +kernel)

def box11138_12_gram23 : Tree 12 := .split 231 0xb09898a74263b243b0439043b0629062b052b3424031a840324084b9b39898a793a763a7a097a38743879286508660a46084a674a9649764b49384734263b243a04390435062b34265324031a84082403240743084b953b8b39898a786a793a763a7a097a387438763946084a6749374a9649764b4938473807385634263b243a043904370435362b34265324031a8403240743084b953b8b39898a786a793a763a7a097a38743876394a6749374a964976465a3b493847380734263b243a043904370435362b3424031a84085403240743084b9b39898a793a763a7a097a387438754766394a6749374a964976465a3b4938473b243a04390437043536250624031a8403240743084b953b8b39898a793a763a7a097a387438763946084a6749374a964976465a3b493847382738073a0439043704353624031a84085403240743084b9b39898a786a793a7a0974387a6749374a964976465a38473a0439043704350624031a840743084b998a793a763a7a0974387547663946084a6749374a964976484738073a043904370434031743084b998a74387a674976490414031743084b998a793a74387a9648473a863704340314387a674937463749764847374305397b3749374704353424031 3 4 (88293683486172) box11138_12_gram24 box11138_12_gram25
private theorem box11138_12_gram23_checked : box11138_12_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_12_gram23_run box11138_12_gram23_left_eq box11138_12_gram23_right_eq box11138_12_gram24_checked box11138_12_gram25_checked

def box11138_12_gram1 : Tree 12 := .split 1 0x43a7 3 4 (72155035982992) box11138_12_gram2 box11138_12_gram23
theorem box11138_12_gram1_checked : box11138_12_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_12_gram1_run box11138_12_gram1_left_eq box11138_12_gram1_right_eq box11138_12_gram2_checked box11138_12_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
