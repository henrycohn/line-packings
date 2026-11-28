module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14.Bounds

/-! # Gram checks for row 11138 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_14_gram1_run : box11138_14_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_14_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_14_gram0_left

private def box11138_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram0_left 0 0 3 4 (71124920697866) false).map Grid.toRows)
private def box11138_14_gram1_left : Option (Grid 12) := box11138_14_gram1_leftRows.map Grid.ofRows
private theorem box11138_14_gram1_left_eq : splitChild? row11138Orientation.signs box11138_14_gram0_left 0 0 3 4 (71124920697866) false = box11138_14_gram1_left := by decide +kernel

private def box11138_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram0_left 0 0 3 4 (71124920697866) true).map Grid.toRows)
private def box11138_14_gram1_right : Option (Grid 12) := box11138_14_gram1_rightRows.map Grid.ofRows
private theorem box11138_14_gram1_right_eq : splitChild? row11138Orientation.signs box11138_14_gram0_left 0 0 3 4 (71124920697866) true = box11138_14_gram1_right := by decide +kernel

private theorem box11138_14_gram2_run : box11138_14_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_14_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_14_gram1_left

private def box11138_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram1_left 0 0 4 7 (-170492661500142) false).map Grid.toRows)
private def box11138_14_gram2_left : Option (Grid 12) := box11138_14_gram2_leftRows.map Grid.ofRows
private theorem box11138_14_gram2_left_eq : splitChild? row11138Orientation.signs box11138_14_gram1_left 0 0 4 7 (-170492661500142) false = box11138_14_gram2_left := by decide +kernel

private def box11138_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram1_left 0 0 4 7 (-170492661500142) true).map Grid.toRows)
private def box11138_14_gram2_right : Option (Grid 12) := box11138_14_gram2_rightRows.map Grid.ofRows
private theorem box11138_14_gram2_right_eq : splitChild? row11138Orientation.signs box11138_14_gram1_left 0 0 4 7 (-170492661500142) true = box11138_14_gram2_right := by decide +kernel

private def box11138_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram2_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_14_gram3_run0 : Option (Grid 12) := box11138_14_gram3_run0Rows.map Grid.ofRows
private theorem box11138_14_gram3_run0_eq : (box11138_14_gram2_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_14_gram3_run0 := by decide +kernel

private theorem box11138_14_gram3_run : box11138_14_gram2_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_14_gram3_run0 :=
  box11138_14_gram3_run0_eq

def box11138_14_gram3 : Tree 12 := .close 1 0x7041
private theorem box11138_14_gram3_checked : box11138_14_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram3_run (by decide +kernel)

private def box11138_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram2_right.bind (run row11138Orientation.signs 1 0x72a4))).map Grid.toRows)
private def box11138_14_gram4_run0 : Option (Grid 12) := box11138_14_gram4_run0Rows.map Grid.ofRows
private theorem box11138_14_gram4_run0_eq : (box11138_14_gram2_right.bind (run row11138Orientation.signs 1 0x72a4)) = box11138_14_gram4_run0 := by decide +kernel

private theorem box11138_14_gram4_run : box11138_14_gram2_right.bind (run row11138Orientation.signs 1 0x72a4) = box11138_14_gram4_run0 :=
  box11138_14_gram4_run0_eq

private def box11138_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram4_run0 0 0 3 4 (49951641478288) false).map Grid.toRows)
private def box11138_14_gram4_left : Option (Grid 12) := box11138_14_gram4_leftRows.map Grid.ofRows
private theorem box11138_14_gram4_left_eq : splitChild? row11138Orientation.signs box11138_14_gram4_run0 0 0 3 4 (49951641478288) false = box11138_14_gram4_left := by decide +kernel

private def box11138_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram4_run0 0 0 3 4 (49951641478288) true).map Grid.toRows)
private def box11138_14_gram4_right : Option (Grid 12) := box11138_14_gram4_rightRows.map Grid.ofRows
private theorem box11138_14_gram4_right_eq : splitChild? row11138Orientation.signs box11138_14_gram4_run0 0 0 3 4 (49951641478288) true = box11138_14_gram4_right := by decide +kernel

private def box11138_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram4_left.bind (run row11138Orientation.signs 3 0x827332102140))).map Grid.toRows)
private def box11138_14_gram5_run0 : Option (Grid 12) := box11138_14_gram5_run0Rows.map Grid.ofRows
private theorem box11138_14_gram5_run0_eq : (box11138_14_gram4_left.bind (run row11138Orientation.signs 3 0x827332102140)) = box11138_14_gram5_run0 := by decide +kernel

private theorem box11138_14_gram5_run : box11138_14_gram4_left.bind (run row11138Orientation.signs 3 0x827332102140) = box11138_14_gram5_run0 :=
  box11138_14_gram5_run0_eq

private def box11138_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram5_run0 0 0 4 7 (-151074281378960) false).map Grid.toRows)
private def box11138_14_gram5_left : Option (Grid 12) := box11138_14_gram5_leftRows.map Grid.ofRows
private theorem box11138_14_gram5_left_eq : splitChild? row11138Orientation.signs box11138_14_gram5_run0 0 0 4 7 (-151074281378960) false = box11138_14_gram5_left := by decide +kernel

private def box11138_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram5_run0 0 0 4 7 (-151074281378960) true).map Grid.toRows)
private def box11138_14_gram5_right : Option (Grid 12) := box11138_14_gram5_rightRows.map Grid.ofRows
private theorem box11138_14_gram5_right_eq : splitChild? row11138Orientation.signs box11138_14_gram5_run0 0 0 4 7 (-151074281378960) true = box11138_14_gram5_right := by decide +kernel

private def box11138_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram5_left.bind (run row11138Orientation.signs 15 0x84b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_14_gram6_run0 : Option (Grid 12) := box11138_14_gram6_run0Rows.map Grid.ofRows
private theorem box11138_14_gram6_run0_eq : (box11138_14_gram5_left.bind (run row11138Orientation.signs 15 0x84b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473)) = box11138_14_gram6_run0 := by decide +kernel

private theorem box11138_14_gram6_run : box11138_14_gram5_left.bind (run row11138Orientation.signs 15 0x84b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473) = box11138_14_gram6_run0 :=
  box11138_14_gram6_run0_eq

private def box11138_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram6_run0 0 0 3 4 (39365001868499) false).map Grid.toRows)
private def box11138_14_gram6_left : Option (Grid 12) := box11138_14_gram6_leftRows.map Grid.ofRows
private theorem box11138_14_gram6_left_eq : splitChild? row11138Orientation.signs box11138_14_gram6_run0 0 0 3 4 (39365001868499) false = box11138_14_gram6_left := by decide +kernel

private def box11138_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram6_run0 0 0 3 4 (39365001868499) true).map Grid.toRows)
private def box11138_14_gram6_right : Option (Grid 12) := box11138_14_gram6_rightRows.map Grid.ofRows
private theorem box11138_14_gram6_right_eq : splitChild? row11138Orientation.signs box11138_14_gram6_run0 0 0 3 4 (39365001868499) true = box11138_14_gram6_right := by decide +kernel

private def box11138_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram6_left.bind (run row11138Orientation.signs 3 0x8473a8434031))).map Grid.toRows)
private def box11138_14_gram7_run0 : Option (Grid 12) := box11138_14_gram7_run0Rows.map Grid.ofRows
private theorem box11138_14_gram7_run0_eq : (box11138_14_gram6_left.bind (run row11138Orientation.signs 3 0x8473a8434031)) = box11138_14_gram7_run0 := by decide +kernel

private theorem box11138_14_gram7_run : box11138_14_gram6_left.bind (run row11138Orientation.signs 3 0x8473a8434031) = box11138_14_gram7_run0 :=
  box11138_14_gram7_run0_eq

private def box11138_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram7_run0 0 0 4 7 (-160783471439551) false).map Grid.toRows)
private def box11138_14_gram7_left : Option (Grid 12) := box11138_14_gram7_leftRows.map Grid.ofRows
private theorem box11138_14_gram7_left_eq : splitChild? row11138Orientation.signs box11138_14_gram7_run0 0 0 4 7 (-160783471439551) false = box11138_14_gram7_left := by decide +kernel

private def box11138_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram7_run0 0 0 4 7 (-160783471439551) true).map Grid.toRows)
private def box11138_14_gram7_right : Option (Grid 12) := box11138_14_gram7_rightRows.map Grid.ofRows
private theorem box11138_14_gram7_right_eq : splitChild? row11138Orientation.signs box11138_14_gram7_run0 0 0 4 7 (-160783471439551) true = box11138_14_gram7_right := by decide +kernel

private def box11138_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram7_left.bind (run row11138Orientation.signs 32 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284a864b4938261213084b998a793a732b4b394b384a964a164b493b743b243824384b9b498b39898a793a76194b384a974a874a674a3749374a174917497648473))).map Grid.toRows)
private def box11138_14_gram8_run0 : Option (Grid 12) := box11138_14_gram8_run0Rows.map Grid.ofRows
private theorem box11138_14_gram8_run0_eq : (box11138_14_gram7_left.bind (run row11138Orientation.signs 32 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284a864b4938261213084b998a793a732b4b394b384a964a164b493b743b243824384b9b498b39898a793a76194b384a974a874a674a3749374a174917497648473)) = box11138_14_gram8_run0 := by decide +kernel

private def box11138_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram8_run0.bind (run row11138Orientation.signs 17 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284))).map Grid.toRows)
private def box11138_14_gram8_run32 : Option (Grid 12) := box11138_14_gram8_run32Rows.map Grid.ofRows
private theorem box11138_14_gram8_run32_eq : (box11138_14_gram8_run0.bind (run row11138Orientation.signs 17 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284)) = box11138_14_gram8_run32 := by decide +kernel

private theorem box11138_14_gram8_run : box11138_14_gram7_left.bind (run row11138Orientation.signs 49 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284a864b4938261213084b998a793a732b4b394b384a964a164b493b743b243824384b9b498b39898a793a76194b384a974a874a674a3749374a174917497648473) = box11138_14_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284a864b4938261213084b998a793a732b4b394b384a964a164b493b743b243824384b9b498b39898a793a76194b384a974a874a674a3749374a174917497648473 box11138_14_gram8_run0_eq (box11138_14_gram8_run32_eq)

def box11138_14_gram8 : Tree 12 := .close 49 0x42b8b2a5b4938243a2612130321084b998a793a7ba97a38732b4b394b784b384b284a864b4938261213084b998a793a732b4b394b384a964a164b493b743b243824384b9b498b39898a793a76194b384a974a874a674a3749374a174917497648473
private theorem box11138_14_gram8_checked : box11138_14_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram8_run (by decide +kernel)

private def box11138_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram7_right.bind (run row11138Orientation.signs 32 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b432b4b384b284a8648264b493213084b998a793a7a38732b4b384b284a8648264b493b243824384b9b39898a793a7a964a864a84384b998a7a974a67493749764))).map Grid.toRows)
private def box11138_14_gram9_run0 : Option (Grid 12) := box11138_14_gram9_run0Rows.map Grid.ofRows
private theorem box11138_14_gram9_run0_eq : (box11138_14_gram7_right.bind (run row11138Orientation.signs 32 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b432b4b384b284a8648264b493213084b998a793a7a38732b4b384b284a8648264b493b243824384b9b39898a793a7a964a864a84384b998a7a974a67493749764)) = box11138_14_gram9_run0 := by decide +kernel

private def box11138_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram9_run0.bind (run row11138Orientation.signs 23 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b4))).map Grid.toRows)
private def box11138_14_gram9_run32 : Option (Grid 12) := box11138_14_gram9_run32Rows.map Grid.ofRows
private theorem box11138_14_gram9_run32_eq : (box11138_14_gram9_run0.bind (run row11138Orientation.signs 23 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b4)) = box11138_14_gram9_run32 := by decide +kernel

private theorem box11138_14_gram9_run : box11138_14_gram7_right.bind (run row11138Orientation.signs 55 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b432b4b384b284a8648264b493213084b998a793a7a38732b4b384b284a8648264b493b243824384b9b39898a793a7a964a864a84384b998a7a974a67493749764) = box11138_14_gram9_run32 :=
  run_from_eq row11138Orientation.signs 32 23 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b432b4b384b284a8648264b493213084b998a793a7a38732b4b384b284a8648264b493b243824384b9b39898a793a7a964a864a84384b998a7a974a67493749764 box11138_14_gram9_run0_eq (box11138_14_gram9_run32_eq)

def box11138_14_gram9 : Tree 12 := .close 55 0xb843b342b4324280321084b998a782b432b4b384b284a864b493a843824380432130321084b998a793a7a38782b432b4b384b284a8648264b493213084b998a793a7a38732b4b384b284a8648264b493b243824384b9b39898a793a7a964a864a84384b998a7a974a67493749764
private theorem box11138_14_gram9_checked : box11138_14_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram9_run (by decide +kernel)

def box11138_14_gram7 : Tree 12 := .split 3 0x8473a8434031 4 7 (-160783471439551) box11138_14_gram8 box11138_14_gram9
private theorem box11138_14_gram7_checked : box11138_14_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram7_run box11138_14_gram7_left_eq box11138_14_gram7_right_eq box11138_14_gram8_checked box11138_14_gram9_checked

private def box11138_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram6_right.bind (run row11138Orientation.signs 32 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7ba97a2b5ba93b493b783b243b342a840b39898a7a097b49370838273a843b243a243824390438043324084b9b39898a7b384937493648473a843704390414031))).map Grid.toRows)
private def box11138_14_gram10_run0 : Option (Grid 12) := box11138_14_gram10_run0Rows.map Grid.ofRows
private theorem box11138_14_gram10_run0_eq : (box11138_14_gram6_right.bind (run row11138Orientation.signs 32 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7ba97a2b5ba93b493b783b243b342a840b39898a7a097b49370838273a843b243a243824390438043324084b9b39898a7b384937493648473a843704390414031)) = box11138_14_gram10_run0 := by decide +kernel

private def box11138_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram10_run0.bind (run row11138Orientation.signs 11 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7))).map Grid.toRows)
private def box11138_14_gram10_run32 : Option (Grid 12) := box11138_14_gram10_run32Rows.map Grid.ofRows
private theorem box11138_14_gram10_run32_eq : (box11138_14_gram10_run0.bind (run row11138Orientation.signs 11 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7)) = box11138_14_gram10_run32 := by decide +kernel

private theorem box11138_14_gram10_run : box11138_14_gram6_right.bind (run row11138Orientation.signs 43 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7ba97a2b5ba93b493b783b243b342a840b39898a7a097b49370838273a843b243a243824390438043324084b9b39898a7b384937493648473a843704390414031) = box11138_14_gram10_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7ba97a2b5ba93b493b783b243b342a840b39898a7a097b49370838273a843b243a243824390438043324084b9b39898a7b384937493648473a843704390414031 box11138_14_gram10_run0_eq (box11138_14_gram10_run32_eq)

def box11138_14_gram10 : Tree 12 := .close 43 0xa432324042b8b497a2b5b2a5b783ba52b342b39898a7ba97a2b5ba93b493b783b243b342a840b39898a7a097b49370838273a843b243a243824390438043324084b9b39898a7b384937493648473a843704390414031
private theorem box11138_14_gram10_checked : box11138_14_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram10_run (by decide +kernel)

def box11138_14_gram6 : Tree 12 := .split 15 0x84b998a7a84384b998a7a843b4a984a7a964a86363a763a4a67497648473 3 4 (39365001868499) box11138_14_gram7 box11138_14_gram10
private theorem box11138_14_gram6_checked : box11138_14_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram6_run box11138_14_gram6_left_eq box11138_14_gram6_right_eq box11138_14_gram7_checked box11138_14_gram10_checked

private def box11138_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674))).map Grid.toRows)
private def box11138_14_gram11_run0 : Option (Grid 12) := box11138_14_gram11_run0Rows.map Grid.ofRows
private theorem box11138_14_gram11_run0_eq : (box11138_14_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674)) = box11138_14_gram11_run0 := by decide +kernel

private theorem box11138_14_gram11_run : box11138_14_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674) = box11138_14_gram11_run0 :=
  box11138_14_gram11_run0_eq

private def box11138_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram11_run0 0 0 3 4 (39365001868499) false).map Grid.toRows)
private def box11138_14_gram11_left : Option (Grid 12) := box11138_14_gram11_leftRows.map Grid.ofRows
private theorem box11138_14_gram11_left_eq : splitChild? row11138Orientation.signs box11138_14_gram11_run0 0 0 3 4 (39365001868499) false = box11138_14_gram11_left := by decide +kernel

private def box11138_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram11_run0 0 0 3 4 (39365001868499) true).map Grid.toRows)
private def box11138_14_gram11_right : Option (Grid 12) := box11138_14_gram11_rightRows.map Grid.ofRows
private theorem box11138_14_gram11_right_eq : splitChild? row11138Orientation.signs box11138_14_gram11_run0 0 0 3 4 (39365001868499) true = box11138_14_gram11_right := by decide +kernel

private def box11138_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram11_left.bind (run row11138Orientation.signs 7 0x824384a7a863324063a484734031))).map Grid.toRows)
private def box11138_14_gram12_run0 : Option (Grid 12) := box11138_14_gram12_run0Rows.map Grid.ofRows
private theorem box11138_14_gram12_run0_eq : (box11138_14_gram11_left.bind (run row11138Orientation.signs 7 0x824384a7a863324063a484734031)) = box11138_14_gram12_run0 := by decide +kernel

private theorem box11138_14_gram12_run : box11138_14_gram11_left.bind (run row11138Orientation.signs 7 0x824384a7a863324063a484734031) = box11138_14_gram12_run0 :=
  box11138_14_gram12_run0_eq

private def box11138_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram12_run0 0 0 4 7 (-141365091318369) false).map Grid.toRows)
private def box11138_14_gram12_left : Option (Grid 12) := box11138_14_gram12_leftRows.map Grid.ofRows
private theorem box11138_14_gram12_left_eq : splitChild? row11138Orientation.signs box11138_14_gram12_run0 0 0 4 7 (-141365091318369) false = box11138_14_gram12_left := by decide +kernel

private def box11138_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram12_run0 0 0 4 7 (-141365091318369) true).map Grid.toRows)
private def box11138_14_gram12_right : Option (Grid 12) := box11138_14_gram12_rightRows.map Grid.ofRows
private theorem box11138_14_gram12_right_eq : splitChild? row11138Orientation.signs box11138_14_gram12_run0 0 0 4 7 (-141365091318369) true = box11138_14_gram12_right := by decide +kernel

private def box11138_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram12_left.bind (run row11138Orientation.signs 14 0x312032b4b384b493b384b493b39898a793749364a843637497648473))).map Grid.toRows)
private def box11138_14_gram13_run0 : Option (Grid 12) := box11138_14_gram13_run0Rows.map Grid.ofRows
private theorem box11138_14_gram13_run0_eq : (box11138_14_gram12_left.bind (run row11138Orientation.signs 14 0x312032b4b384b493b384b493b39898a793749364a843637497648473)) = box11138_14_gram13_run0 := by decide +kernel

private theorem box11138_14_gram13_run : box11138_14_gram12_left.bind (run row11138Orientation.signs 14 0x312032b4b384b493b384b493b39898a793749364a843637497648473) = box11138_14_gram13_run0 :=
  box11138_14_gram13_run0_eq

def box11138_14_gram13 : Tree 12 := .close 14 0x312032b4b384b493b384b493b39898a793749364a843637497648473
private theorem box11138_14_gram13_checked : box11138_14_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram13_run (by decide +kernel)

private def box11138_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram12_right.bind (run row11138Orientation.signs 22 0xb394b384b493b483b34232104286b384b2849374b4938673824321309376b384328493746374976482648473))).map Grid.toRows)
private def box11138_14_gram14_run0 : Option (Grid 12) := box11138_14_gram14_run0Rows.map Grid.ofRows
private theorem box11138_14_gram14_run0_eq : (box11138_14_gram12_right.bind (run row11138Orientation.signs 22 0xb394b384b493b483b34232104286b384b2849374b4938673824321309376b384328493746374976482648473)) = box11138_14_gram14_run0 := by decide +kernel

private theorem box11138_14_gram14_run : box11138_14_gram12_right.bind (run row11138Orientation.signs 22 0xb394b384b493b483b34232104286b384b2849374b4938673824321309376b384328493746374976482648473) = box11138_14_gram14_run0 :=
  box11138_14_gram14_run0_eq

def box11138_14_gram14 : Tree 12 := .close 22 0xb394b384b493b483b34232104286b384b2849374b4938673824321309376b384328493746374976482648473
private theorem box11138_14_gram14_checked : box11138_14_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram14_run (by decide +kernel)

def box11138_14_gram12 : Tree 12 := .split 7 0x824384a7a863324063a484734031 4 7 (-141365091318369) box11138_14_gram13 box11138_14_gram14
private theorem box11138_14_gram12_checked : box11138_14_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram12_run box11138_14_gram12_left_eq box11138_14_gram12_right_eq box11138_14_gram13_checked box11138_14_gram14_checked

private def box11138_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram11_right.bind (run row11138Orientation.signs 10 0x804384a7b254a84384a7a863324063a484734031))).map Grid.toRows)
private def box11138_14_gram15_run0 : Option (Grid 12) := box11138_14_gram15_run0Rows.map Grid.ofRows
private theorem box11138_14_gram15_run0_eq : (box11138_14_gram11_right.bind (run row11138Orientation.signs 10 0x804384a7b254a84384a7a863324063a484734031)) = box11138_14_gram15_run0 := by decide +kernel

private theorem box11138_14_gram15_run : box11138_14_gram11_right.bind (run row11138Orientation.signs 10 0x804384a7b254a84384a7a863324063a484734031) = box11138_14_gram15_run0 :=
  box11138_14_gram15_run0_eq

private def box11138_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram15_run0 0 0 4 7 (-141365091318369) false).map Grid.toRows)
private def box11138_14_gram15_left : Option (Grid 12) := box11138_14_gram15_leftRows.map Grid.ofRows
private theorem box11138_14_gram15_left_eq : splitChild? row11138Orientation.signs box11138_14_gram15_run0 0 0 4 7 (-141365091318369) false = box11138_14_gram15_left := by decide +kernel

private def box11138_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram15_run0 0 0 4 7 (-141365091318369) true).map Grid.toRows)
private def box11138_14_gram15_right : Option (Grid 12) := box11138_14_gram15_rightRows.map Grid.ofRows
private theorem box11138_14_gram15_right_eq : splitChild? row11138Orientation.signs box11138_14_gram15_run0 0 0 4 7 (-141365091318369) true = box11138_14_gram15_right := by decide +kernel

private def box11138_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram15_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34284b982b992b8b39898a793a7a38792864286b284a8648264b493a843b243824384b9b39898a786a7a9649364a84384a763a7a674937497648473))).map Grid.toRows)
private def box11138_14_gram16_run0 : Option (Grid 12) := box11138_14_gram16_run0Rows.map Grid.ofRows
private theorem box11138_14_gram16_run0_eq : (box11138_14_gram15_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34284b982b992b8b39898a793a7a38792864286b284a8648264b493a843b243824384b9b39898a786a7a9649364a84384a763a7a674937497648473)) = box11138_14_gram16_run0 := by decide +kernel

private def box11138_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram16_run0.bind (run row11138Orientation.signs 2 0xb394b384))).map Grid.toRows)
private def box11138_14_gram16_run32 : Option (Grid 12) := box11138_14_gram16_run32Rows.map Grid.ofRows
private theorem box11138_14_gram16_run32_eq : (box11138_14_gram16_run0.bind (run row11138Orientation.signs 2 0xb394b384)) = box11138_14_gram16_run32 := by decide +kernel

private theorem box11138_14_gram16_run : box11138_14_gram15_left.bind (run row11138Orientation.signs 34 0xb394b384b493b482b34284b982b992b8b39898a793a7a38792864286b284a8648264b493a843b243824384b9b39898a786a7a9649364a84384a763a7a674937497648473) = box11138_14_gram16_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0xb394b384b493b482b34284b982b992b8b39898a793a7a38792864286b284a8648264b493a843b243824384b9b39898a786a7a9649364a84384a763a7a674937497648473 box11138_14_gram16_run0_eq (box11138_14_gram16_run32_eq)

def box11138_14_gram16 : Tree 12 := .close 34 0xb394b384b493b482b34284b982b992b8b39898a793a7a38792864286b284a8648264b493a843b243824384b9b39898a786a7a9649364a84384a763a7a674937497648473
private theorem box11138_14_gram16_checked : box11138_14_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram16_run (by decide +kernel)

private def box11138_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram15_right.bind (run row11138Orientation.signs 16 0x8642824084b998a74286a84382438043b48282404286a8649764826484738243))).map Grid.toRows)
private def box11138_14_gram17_run0 : Option (Grid 12) := box11138_14_gram17_run0Rows.map Grid.ofRows
private theorem box11138_14_gram17_run0_eq : (box11138_14_gram15_right.bind (run row11138Orientation.signs 16 0x8642824084b998a74286a84382438043b48282404286a8649764826484738243)) = box11138_14_gram17_run0 := by decide +kernel

private theorem box11138_14_gram17_run : box11138_14_gram15_right.bind (run row11138Orientation.signs 16 0x8642824084b998a74286a84382438043b48282404286a8649764826484738243) = box11138_14_gram17_run0 :=
  box11138_14_gram17_run0_eq

def box11138_14_gram17 : Tree 12 := .close 16 0x8642824084b998a74286a84382438043b48282404286a8649764826484738243
private theorem box11138_14_gram17_checked : box11138_14_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram17_run (by decide +kernel)

def box11138_14_gram15 : Tree 12 := .split 10 0x804384a7b254a84384a7a863324063a484734031 4 7 (-141365091318369) box11138_14_gram16 box11138_14_gram17
private theorem box11138_14_gram15_checked : box11138_14_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram15_run box11138_14_gram15_left_eq box11138_14_gram15_right_eq box11138_14_gram16_checked box11138_14_gram17_checked

def box11138_14_gram11 : Tree 12 := .split 5 0xb4a9a964827372a4a674 3 4 (39365001868499) box11138_14_gram12 box11138_14_gram15
private theorem box11138_14_gram11_checked : box11138_14_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram11_run box11138_14_gram11_left_eq box11138_14_gram11_right_eq box11138_14_gram12_checked box11138_14_gram15_checked

def box11138_14_gram5 : Tree 12 := .split 3 0x827332102140 4 7 (-151074281378960) box11138_14_gram6 box11138_14_gram11
private theorem box11138_14_gram5_checked : box11138_14_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram5_run box11138_14_gram5_left_eq box11138_14_gram5_right_eq box11138_14_gram6_checked box11138_14_gram11_checked

private def box11138_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram4_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_14_gram18_run0 : Option (Grid 12) := box11138_14_gram18_run0Rows.map Grid.ofRows
private theorem box11138_14_gram18_run0_eq : (box11138_14_gram4_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_14_gram18_run0 := by decide +kernel

private theorem box11138_14_gram18_run : box11138_14_gram4_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_14_gram18_run0 :=
  box11138_14_gram18_run0_eq

private def box11138_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram18_run0 0 0 4 7 (-151074281378960) false).map Grid.toRows)
private def box11138_14_gram18_left : Option (Grid 12) := box11138_14_gram18_leftRows.map Grid.ofRows
private theorem box11138_14_gram18_left_eq : splitChild? row11138Orientation.signs box11138_14_gram18_run0 0 0 4 7 (-151074281378960) false = box11138_14_gram18_left := by decide +kernel

private def box11138_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram18_run0 0 0 4 7 (-151074281378960) true).map Grid.toRows)
private def box11138_14_gram18_right : Option (Grid 12) := box11138_14_gram18_rightRows.map Grid.ofRows
private theorem box11138_14_gram18_right_eq : splitChild? row11138Orientation.signs box11138_14_gram18_run0 0 0 4 7 (-151074281378960) true = box11138_14_gram18_right := by decide +kernel

private def box11138_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram18_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_14_gram19_run0 : Option (Grid 12) := box11138_14_gram19_run0Rows.map Grid.ofRows
private theorem box11138_14_gram19_run0_eq : (box11138_14_gram18_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_14_gram19_run0 := by decide +kernel

private theorem box11138_14_gram19_run : box11138_14_gram18_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_14_gram19_run0 :=
  box11138_14_gram19_run0_eq

def box11138_14_gram19 : Tree 12 := .close 1 0x7043
private theorem box11138_14_gram19_checked : box11138_14_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram19_run (by decide +kernel)

private def box11138_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram18_right.bind (run row11138Orientation.signs 14 0x9243b4a984a7a9649364a8636342324063a75476a674937491749764))).map Grid.toRows)
private def box11138_14_gram20_run0 : Option (Grid 12) := box11138_14_gram20_run0Rows.map Grid.ofRows
private theorem box11138_14_gram20_run0_eq : (box11138_14_gram18_right.bind (run row11138Orientation.signs 14 0x9243b4a984a7a9649364a8636342324063a75476a674937491749764)) = box11138_14_gram20_run0 := by decide +kernel

private theorem box11138_14_gram20_run : box11138_14_gram18_right.bind (run row11138Orientation.signs 14 0x9243b4a984a7a9649364a8636342324063a75476a674937491749764) = box11138_14_gram20_run0 :=
  box11138_14_gram20_run0_eq

private def box11138_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram20_run0 0 0 3 4 (60538281088077) false).map Grid.toRows)
private def box11138_14_gram20_left : Option (Grid 12) := box11138_14_gram20_leftRows.map Grid.ofRows
private theorem box11138_14_gram20_left_eq : splitChild? row11138Orientation.signs box11138_14_gram20_run0 0 0 3 4 (60538281088077) false = box11138_14_gram20_left := by decide +kernel

private def box11138_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_14_gram20_run0 0 0 3 4 (60538281088077) true).map Grid.toRows)
private def box11138_14_gram20_right : Option (Grid 12) := box11138_14_gram20_rightRows.map Grid.ofRows
private theorem box11138_14_gram20_right_eq : splitChild? row11138Orientation.signs box11138_14_gram20_run0 0 0 3 4 (60538281088077) true = box11138_14_gram20_right := by decide +kernel

private def box11138_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a8408240324086a792864276608465a372a3a243824380435362a840324084b953b8b39898a786a7a84084b998a760a4936465a384738273a863a04380435362634240313240))).map Grid.toRows)
private def box11138_14_gram21_run0 : Option (Grid 12) := box11138_14_gram21_run0Rows.map Grid.ofRows
private theorem box11138_14_gram21_run0_eq : (box11138_14_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a8408240324086a792864276608465a372a3a243824380435362a840324084b953b8b39898a786a7a84084b998a760a4936465a384738273a863a04380435362634240313240)) = box11138_14_gram21_run0 := by decide +kernel

private def box11138_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram21_run0.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a84082403240))).map Grid.toRows)
private def box11138_14_gram21_run32 : Option (Grid 12) := box11138_14_gram21_run32Rows.map Grid.ofRows
private theorem box11138_14_gram21_run32_eq : (box11138_14_gram21_run0.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a84082403240)) = box11138_14_gram21_run32 := by decide +kernel

private def box11138_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram21_run32.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b2439043))).map Grid.toRows)
private def box11138_14_gram21_run64 : Option (Grid 12) := box11138_14_gram21_run64Rows.map Grid.ofRows
private theorem box11138_14_gram21_run64_eq : (box11138_14_gram21_run32.bind (run row11138Orientation.signs 32 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b2439043)) = box11138_14_gram21_run64 := by decide +kernel

private def box11138_14_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram21_run64.bind (run row11138Orientation.signs 14 0x43b993b8b394b482824084b9428682b5b243b482b342854032404286))).map Grid.toRows)
private def box11138_14_gram21_run96 : Option (Grid 12) := box11138_14_gram21_run96Rows.map Grid.ofRows
private theorem box11138_14_gram21_run96_eq : (box11138_14_gram21_run64.bind (run row11138Orientation.signs 14 0x43b993b8b394b482824084b9428682b5b243b482b342854032404286)) = box11138_14_gram21_run96 := by decide +kernel

private theorem box11138_14_gram21_run : box11138_14_gram20_left.bind (run row11138Orientation.signs 110 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a8408240324086a792864276608465a372a3a243824380435362a840324084b953b8b39898a786a7a84084b998a760a4936465a384738273a863a04380435362634240313240) = box11138_14_gram21_run96 :=
  run_from_eq row11138Orientation.signs 32 78 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a8408240324086a792864276608465a372a3a243824380435362a840324084b953b8b39898a786a7a84084b998a760a4936465a384738273a863a04380435362634240313240 box11138_14_gram21_run0_eq (run_from_eq row11138Orientation.signs 32 46 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a84082403240 box11138_14_gram21_run32_eq (run_from_eq row11138Orientation.signs 32 14 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b2439043 box11138_14_gram21_run64_eq (box11138_14_gram21_run96_eq)))

def box11138_14_gram21 : Tree 12 := .close 110 0x43b993b8b394b482824084b9428682b5b243b482b34285403240428682b554a3b2435362854053b865a354a3b4935362b34253b865a3b493b2435362b34253b8b39865a3b493b2435362b342634285409340b39865a3b493b243904353629062506250429340324053b8b3989286608465a3b49353629062934053b8b39898a786a792864276608465a372a3a2439043536290626342a8408240324086a792864276608465a372a3a243824380435362a840324084b953b8b39898a786a7a84084b998a760a4936465a384738273a863a04380435362634240313240
private theorem box11138_14_gram21_checked : box11138_14_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_14_gram21_run (by decide +kernel)

private def box11138_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram20_right.bind (run row11138Orientation.signs 32 0x42b8b497b78382734263b3426342726182403240b39898a7b49382734263b243214380436342a840324084b9b39898a7a097937493648473a863a043904380437043906263426032934140313240))).map Grid.toRows)
private def box11138_14_gram22_run0 : Option (Grid 12) := box11138_14_gram22_run0Rows.map Grid.ofRows
private theorem box11138_14_gram22_run0_eq : (box11138_14_gram20_right.bind (run row11138Orientation.signs 32 0x42b8b497b78382734263b3426342726182403240b39898a7b49382734263b243214380436342a840324084b9b39898a7a097937493648473a863a043904380437043906263426032934140313240)) = box11138_14_gram22_run0 := by decide +kernel

private def box11138_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram22_run0.bind (run row11138Orientation.signs 7 0x42b8b497b78382734263b3426342))).map Grid.toRows)
private def box11138_14_gram22_run32 : Option (Grid 12) := box11138_14_gram22_run32Rows.map Grid.ofRows
private theorem box11138_14_gram22_run32_eq : (box11138_14_gram22_run0.bind (run row11138Orientation.signs 7 0x42b8b497b78382734263b3426342)) = box11138_14_gram22_run32 := by decide +kernel

private theorem box11138_14_gram22_run : box11138_14_gram20_right.bind (run row11138Orientation.signs 39 0x42b8b497b78382734263b3426342726182403240b39898a7b49382734263b243214380436342a840324084b9b39898a7a097937493648473a863a043904380437043906263426032934140313240) = box11138_14_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 7 0x42b8b497b78382734263b3426342726182403240b39898a7b49382734263b243214380436342a840324084b9b39898a7a097937493648473a863a043904380437043906263426032934140313240 box11138_14_gram22_run0_eq (box11138_14_gram22_run32_eq)

def box11138_14_gram22 : Tree 12 := .close 39 0x42b8b497b78382734263b3426342726182403240b39898a7b49382734263b243214380436342a840324084b9b39898a7a097937493648473a863a043904380437043906263426032934140313240
private theorem box11138_14_gram22_checked : box11138_14_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram22_run (by decide +kernel)

def box11138_14_gram20 : Tree 12 := .split 14 0x9243b4a984a7a9649364a8636342324063a75476a674937491749764 3 4 (60538281088077) box11138_14_gram21 box11138_14_gram22
private theorem box11138_14_gram20_checked : box11138_14_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram20_run box11138_14_gram20_left_eq box11138_14_gram20_right_eq box11138_14_gram21_checked box11138_14_gram22_checked

def box11138_14_gram18 : Tree 12 := .split 1 0x4031 4 7 (-151074281378960) box11138_14_gram19 box11138_14_gram20
private theorem box11138_14_gram18_checked : box11138_14_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram18_run box11138_14_gram18_left_eq box11138_14_gram18_right_eq box11138_14_gram19_checked box11138_14_gram20_checked

def box11138_14_gram4 : Tree 12 := .split 1 0x72a4 3 4 (49951641478288) box11138_14_gram5 box11138_14_gram18
private theorem box11138_14_gram4_checked : box11138_14_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_14_gram4_run box11138_14_gram4_left_eq box11138_14_gram4_right_eq box11138_14_gram5_checked box11138_14_gram18_checked

def box11138_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-170492661500142) box11138_14_gram3 box11138_14_gram4
private theorem box11138_14_gram2_checked : box11138_14_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram2_run box11138_14_gram2_left_eq box11138_14_gram2_right_eq box11138_14_gram3_checked box11138_14_gram4_checked

private def box11138_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_14_gram1_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_14_gram23_run0 : Option (Grid 12) := box11138_14_gram23_run0Rows.map Grid.ofRows
private theorem box11138_14_gram23_run0_eq : (box11138_14_gram1_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_14_gram23_run0 := by decide +kernel

private theorem box11138_14_gram23_run : box11138_14_gram1_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_14_gram23_run0 :=
  box11138_14_gram23_run0_eq

def box11138_14_gram23 : Tree 12 := .close 1 0x7043
private theorem box11138_14_gram23_checked : box11138_14_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11138_14_gram23_run (by decide +kernel)

def box11138_14_gram1 : Tree 12 := .split 0 0x0 3 4 (71124920697866) box11138_14_gram2 box11138_14_gram23
theorem box11138_14_gram1_checked : box11138_14_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_14_gram1_run box11138_14_gram1_left_eq box11138_14_gram1_right_eq box11138_14_gram2_checked box11138_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
