module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box9456_9_start : Option (Grid 12) := box9456_9_startRows.map Grid.ofRows
private theorem box9456_9_start_eq : (some (angleStart row9456Pattern row9456Cuts (207482242207841, 207851678114774))) = box9456_9_start := by decide +kernel

private def box9456_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_start.bind (run row9456Orientation.signs 4 0x9674908390425042))).map Grid.toRows)
private def box9456_9_gram0_run0 : Option (Grid 12) := box9456_9_gram0_run0Rows.map Grid.ofRows
private theorem box9456_9_gram0_run0_eq : (box9456_9_start.bind (run row9456Orientation.signs 4 0x9674908390425042)) = box9456_9_gram0_run0 := by decide +kernel

private theorem box9456_9_gram0_run : box9456_9_start.bind (run row9456Orientation.signs 4 0x9674908390425042) = box9456_9_gram0_run0 :=
  box9456_9_gram0_run0_eq

private def box9456_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram0_run0 0 0 5 6 (112774395681763) false).map Grid.toRows)
private def box9456_9_gram0_left : Option (Grid 12) := box9456_9_gram0_leftRows.map Grid.ofRows
private theorem box9456_9_gram0_left_eq : splitChild? row9456Orientation.signs box9456_9_gram0_run0 0 0 5 6 (112774395681763) false = box9456_9_gram0_left := by decide +kernel

private def box9456_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram0_run0 0 0 5 6 (112774395681763) true).map Grid.toRows)
private def box9456_9_gram0_right : Option (Grid 12) := box9456_9_gram0_rightRows.map Grid.ofRows
private theorem box9456_9_gram0_right_eq : splitChild? row9456Orientation.signs box9456_9_gram0_run0 0 0 5 6 (112774395681763) true = box9456_9_gram0_right := by decide +kernel

private def box9456_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram0_left.bind (run row9456Orientation.signs 9 0x76b940314380431040314380431040314380))).map Grid.toRows)
private def box9456_9_gram1_run0 : Option (Grid 12) := box9456_9_gram1_run0Rows.map Grid.ofRows
private theorem box9456_9_gram1_run0_eq : (box9456_9_gram0_left.bind (run row9456Orientation.signs 9 0x76b940314380431040314380431040314380)) = box9456_9_gram1_run0 := by decide +kernel

private theorem box9456_9_gram1_run : box9456_9_gram0_left.bind (run row9456Orientation.signs 9 0x76b940314380431040314380431040314380) = box9456_9_gram1_run0 :=
  box9456_9_gram1_run0_eq

private def box9456_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram1_run0 0 0 6 9 (-116432206954672) false).map Grid.toRows)
private def box9456_9_gram1_left : Option (Grid 12) := box9456_9_gram1_leftRows.map Grid.ofRows
private theorem box9456_9_gram1_left_eq : splitChild? row9456Orientation.signs box9456_9_gram1_run0 0 0 6 9 (-116432206954672) false = box9456_9_gram1_left := by decide +kernel

private def box9456_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram1_run0 0 0 6 9 (-116432206954672) true).map Grid.toRows)
private def box9456_9_gram1_right : Option (Grid 12) := box9456_9_gram1_rightRows.map Grid.ofRows
private theorem box9456_9_gram1_right_eq : splitChild? row9456Orientation.signs box9456_9_gram1_run0 0 0 6 9 (-116432206954672) true = box9456_9_gram1_right := by decide +kernel

private def box9456_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_9_gram2_run0 : Option (Grid 12) := box9456_9_gram2_run0Rows.map Grid.ofRows
private theorem box9456_9_gram2_run0_eq : (box9456_9_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_9_gram2_run0 := by decide +kernel

private theorem box9456_9_gram2_run : box9456_9_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_9_gram2_run0 :=
  box9456_9_gram2_run0_eq

def box9456_9_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_9_gram2_checked : box9456_9_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram2_run (by decide +kernel)

private def box9456_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310))).map Grid.toRows)
private def box9456_9_gram3_run0 : Option (Grid 12) := box9456_9_gram3_run0Rows.map Grid.ofRows
private theorem box9456_9_gram3_run0_eq : (box9456_9_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310)) = box9456_9_gram3_run0 := by decide +kernel

private theorem box9456_9_gram3_run : box9456_9_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310) = box9456_9_gram3_run0 :=
  box9456_9_gram3_run0_eq

private def box9456_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram3_run0 0 0 5 6 (68590057273006) false).map Grid.toRows)
private def box9456_9_gram3_left : Option (Grid 12) := box9456_9_gram3_leftRows.map Grid.ofRows
private theorem box9456_9_gram3_left_eq : splitChild? row9456Orientation.signs box9456_9_gram3_run0 0 0 5 6 (68590057273006) false = box9456_9_gram3_left := by decide +kernel

private def box9456_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram3_run0 0 0 5 6 (68590057273006) true).map Grid.toRows)
private def box9456_9_gram3_right : Option (Grid 12) := box9456_9_gram3_rightRows.map Grid.ofRows
private theorem box9456_9_gram3_right_eq : splitChild? row9456Orientation.signs box9456_9_gram3_run0 0 0 5 6 (68590057273006) true = box9456_9_gram3_right := by decide +kernel

private def box9456_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box9456_9_gram4_run0 : Option (Grid 12) := box9456_9_gram4_run0Rows.map Grid.ofRows
private theorem box9456_9_gram4_run0_eq : (box9456_9_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265)) = box9456_9_gram4_run0 := by decide +kernel

private theorem box9456_9_gram4_run : box9456_9_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265) = box9456_9_gram4_run0 :=
  box9456_9_gram4_run0_eq

def box9456_9_gram4 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box9456_9_gram4_checked : box9456_9_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram4_run (by decide +kernel)

private def box9456_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265))).map Grid.toRows)
private def box9456_9_gram5_run0 : Option (Grid 12) := box9456_9_gram5_run0Rows.map Grid.ofRows
private theorem box9456_9_gram5_run0_eq : (box9456_9_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265)) = box9456_9_gram5_run0 := by decide +kernel

private theorem box9456_9_gram5_run : box9456_9_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265) = box9456_9_gram5_run0 :=
  box9456_9_gram5_run0_eq

private def box9456_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram5_run0 0 0 6 9 (-85052935696197) false).map Grid.toRows)
private def box9456_9_gram5_left : Option (Grid 12) := box9456_9_gram5_leftRows.map Grid.ofRows
private theorem box9456_9_gram5_left_eq : splitChild? row9456Orientation.signs box9456_9_gram5_run0 0 0 6 9 (-85052935696197) false = box9456_9_gram5_left := by decide +kernel

private def box9456_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram5_run0 0 0 6 9 (-85052935696197) true).map Grid.toRows)
private def box9456_9_gram5_right : Option (Grid 12) := box9456_9_gram5_rightRows.map Grid.ofRows
private theorem box9456_9_gram5_right_eq : splitChild? row9456Orientation.signs box9456_9_gram5_run0 0 0 6 9 (-85052935696197) true = box9456_9_gram5_right := by decide +kernel

private def box9456_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram5_left.bind (run row9456Orientation.signs 18 0x87939387817687648793867193878176879393878764867187939041917676b974b9b496))).map Grid.toRows)
private def box9456_9_gram6_run0 : Option (Grid 12) := box9456_9_gram6_run0Rows.map Grid.ofRows
private theorem box9456_9_gram6_run0_eq : (box9456_9_gram5_left.bind (run row9456Orientation.signs 18 0x87939387817687648793867193878176879393878764867187939041917676b974b9b496)) = box9456_9_gram6_run0 := by decide +kernel

private theorem box9456_9_gram6_run : box9456_9_gram5_left.bind (run row9456Orientation.signs 18 0x87939387817687648793867193878176879393878764867187939041917676b974b9b496) = box9456_9_gram6_run0 :=
  box9456_9_gram6_run0_eq

private def box9456_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram6_run0 0 0 5 6 (90682226477384) false).map Grid.toRows)
private def box9456_9_gram6_left : Option (Grid 12) := box9456_9_gram6_leftRows.map Grid.ofRows
private theorem box9456_9_gram6_left_eq : splitChild? row9456Orientation.signs box9456_9_gram6_run0 0 0 5 6 (90682226477384) false = box9456_9_gram6_left := by decide +kernel

private def box9456_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram6_run0 0 0 5 6 (90682226477384) true).map Grid.toRows)
private def box9456_9_gram6_right : Option (Grid 12) := box9456_9_gram6_rightRows.map Grid.ofRows
private theorem box9456_9_gram6_right_eq : splitChild? row9456Orientation.signs box9456_9_gram6_run0 0 0 5 6 (90682226477384) true = box9456_9_gram6_right := by decide +kernel

private def box9456_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram6_left.bind (run row9456Orientation.signs 7 0x82a686718176b2a5a26587648671))).map Grid.toRows)
private def box9456_9_gram7_run0 : Option (Grid 12) := box9456_9_gram7_run0Rows.map Grid.ofRows
private theorem box9456_9_gram7_run0_eq : (box9456_9_gram6_left.bind (run row9456Orientation.signs 7 0x82a686718176b2a5a26587648671)) = box9456_9_gram7_run0 := by decide +kernel

private theorem box9456_9_gram7_run : box9456_9_gram6_left.bind (run row9456Orientation.signs 7 0x82a686718176b2a5a26587648671) = box9456_9_gram7_run0 :=
  box9456_9_gram7_run0_eq

private def box9456_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram7_run0 0 0 6 9 (-100742571325435) false).map Grid.toRows)
private def box9456_9_gram7_left : Option (Grid 12) := box9456_9_gram7_leftRows.map Grid.ofRows
private theorem box9456_9_gram7_left_eq : splitChild? row9456Orientation.signs box9456_9_gram7_run0 0 0 6 9 (-100742571325435) false = box9456_9_gram7_left := by decide +kernel

private def box9456_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram7_run0 0 0 6 9 (-100742571325435) true).map Grid.toRows)
private def box9456_9_gram7_right : Option (Grid 12) := box9456_9_gram7_rightRows.map Grid.ofRows
private theorem box9456_9_gram7_right_eq : splitChild? row9456Orientation.signs box9456_9_gram7_run0 0 0 6 9 (-100742571325435) true = box9456_9_gram7_right := by decide +kernel

private def box9456_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram7_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a6817621848174617487648671824176b974b942b6b496b296))).map Grid.toRows)
private def box9456_9_gram8_run0 : Option (Grid 12) := box9456_9_gram8_run0Rows.map Grid.ofRows
private theorem box9456_9_gram8_run0_eq : (box9456_9_gram7_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a6817621848174617487648671824176b974b942b6b496b296)) = box9456_9_gram8_run0 := by decide +kernel

private theorem box9456_9_gram8_run : box9456_9_gram7_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a6817621848174617487648671824176b974b942b6b496b296) = box9456_9_gram8_run0 :=
  box9456_9_gram8_run0_eq

def box9456_9_gram8 : Tree 12 := .close 21 0x8174879371838132823121303210938782a6817621848174617487648671824176b974b942b6b496b296
private theorem box9456_9_gram8_checked : box9456_9_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram8_run (by decide +kernel)

private def box9456_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram7_right.bind (run row9456Orientation.signs 20 0x765272612130321072b6b265218461747183759672968176b2a58764867176b975b974b9b596b496))).map Grid.toRows)
private def box9456_9_gram9_run0 : Option (Grid 12) := box9456_9_gram9_run0Rows.map Grid.ofRows
private theorem box9456_9_gram9_run0_eq : (box9456_9_gram7_right.bind (run row9456Orientation.signs 20 0x765272612130321072b6b265218461747183759672968176b2a58764867176b975b974b9b596b496)) = box9456_9_gram9_run0 := by decide +kernel

private theorem box9456_9_gram9_run : box9456_9_gram7_right.bind (run row9456Orientation.signs 20 0x765272612130321072b6b265218461747183759672968176b2a58764867176b975b974b9b596b496) = box9456_9_gram9_run0 :=
  box9456_9_gram9_run0_eq

def box9456_9_gram9 : Tree 12 := .close 20 0x765272612130321072b6b265218461747183759672968176b2a58764867176b975b974b9b596b496
private theorem box9456_9_gram9_checked : box9456_9_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_9_gram9_run (by decide +kernel)

def box9456_9_gram7 : Tree 12 := .split 7 0x82a686718176b2a5a26587648671 6 9 (-100742571325435) box9456_9_gram8 box9456_9_gram9
private theorem box9456_9_gram7_checked : box9456_9_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_9_gram7_run box9456_9_gram7_left_eq box9456_9_gram7_right_eq box9456_9_gram8_checked box9456_9_gram9_checked

private def box9456_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram6_right.bind (run row9456Orientation.signs 9 0x987382a68764867172b68176b2a5a2659265))).map Grid.toRows)
private def box9456_9_gram10_run0 : Option (Grid 12) := box9456_9_gram10_run0Rows.map Grid.ofRows
private theorem box9456_9_gram10_run0_eq : (box9456_9_gram6_right.bind (run row9456Orientation.signs 9 0x987382a68764867172b68176b2a5a2659265)) = box9456_9_gram10_run0 := by decide +kernel

private theorem box9456_9_gram10_run : box9456_9_gram6_right.bind (run row9456Orientation.signs 9 0x987382a68764867172b68176b2a5a2659265) = box9456_9_gram10_run0 :=
  box9456_9_gram10_run0_eq

private def box9456_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram10_run0 0 0 6 9 (-100742571325435) false).map Grid.toRows)
private def box9456_9_gram10_left : Option (Grid 12) := box9456_9_gram10_leftRows.map Grid.ofRows
private theorem box9456_9_gram10_left_eq : splitChild? row9456Orientation.signs box9456_9_gram10_run0 0 0 6 9 (-100742571325435) false = box9456_9_gram10_left := by decide +kernel

private def box9456_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram10_run0 0 0 6 9 (-100742571325435) true).map Grid.toRows)
private def box9456_9_gram10_right : Option (Grid 12) := box9456_9_gram10_rightRows.map Grid.ofRows
private theorem box9456_9_gram10_right_eq : splitChild? row9456Orientation.signs box9456_9_gram10_run0 0 0 6 9 (-100742571325435) true = box9456_9_gram10_right := by decide +kernel

private def box9456_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram10_left.bind (run row9456Orientation.signs 23 0x657275627281726182312130321076b996b7817621848174617487648671829076b974b942b6b496b29672969265))).map Grid.toRows)
private def box9456_9_gram11_run0 : Option (Grid 12) := box9456_9_gram11_run0Rows.map Grid.ofRows
private theorem box9456_9_gram11_run0_eq : (box9456_9_gram10_left.bind (run row9456Orientation.signs 23 0x657275627281726182312130321076b996b7817621848174617487648671829076b974b942b6b496b29672969265)) = box9456_9_gram11_run0 := by decide +kernel

private theorem box9456_9_gram11_run : box9456_9_gram10_left.bind (run row9456Orientation.signs 23 0x657275627281726182312130321076b996b7817621848174617487648671829076b974b942b6b496b29672969265) = box9456_9_gram11_run0 :=
  box9456_9_gram11_run0_eq

def box9456_9_gram11 : Tree 12 := .close 23 0x657275627281726182312130321076b996b7817621848174617487648671829076b974b942b6b496b29672969265
private theorem box9456_9_gram11_checked : box9456_9_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram11_run (by decide +kernel)

private def box9456_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram10_right.bind (run row9456Orientation.signs 32 0x108481748793718381434382408280428271726140312130321043b9b397938782a68694218461748764879371839873867182909387729681766174876490828671904176b974b982a6b496819691768694))).map Grid.toRows)
private def box9456_9_gram12_run0 : Option (Grid 12) := box9456_9_gram12_run0Rows.map Grid.ofRows
private theorem box9456_9_gram12_run0_eq : (box9456_9_gram10_right.bind (run row9456Orientation.signs 32 0x108481748793718381434382408280428271726140312130321043b9b397938782a68694218461748764879371839873867182909387729681766174876490828671904176b974b982a6b496819691768694)) = box9456_9_gram12_run0 := by decide +kernel

private def box9456_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram12_run0.bind (run row9456Orientation.signs 9 0x108481748793718381434382408280428271))).map Grid.toRows)
private def box9456_9_gram12_run32 : Option (Grid 12) := box9456_9_gram12_run32Rows.map Grid.ofRows
private theorem box9456_9_gram12_run32_eq : (box9456_9_gram12_run0.bind (run row9456Orientation.signs 9 0x108481748793718381434382408280428271)) = box9456_9_gram12_run32 := by decide +kernel

private theorem box9456_9_gram12_run : box9456_9_gram10_right.bind (run row9456Orientation.signs 41 0x108481748793718381434382408280428271726140312130321043b9b397938782a68694218461748764879371839873867182909387729681766174876490828671904176b974b982a6b496819691768694) = box9456_9_gram12_run32 :=
  run_from_eq row9456Orientation.signs 32 9 0x108481748793718381434382408280428271726140312130321043b9b397938782a68694218461748764879371839873867182909387729681766174876490828671904176b974b982a6b496819691768694 box9456_9_gram12_run0_eq (box9456_9_gram12_run32_eq)

def box9456_9_gram12 : Tree 12 := .close 41 0x108481748793718381434382408280428271726140312130321043b9b397938782a68694218461748764879371839873867182909387729681766174876490828671904176b974b982a6b496819691768694
private theorem box9456_9_gram12_checked : box9456_9_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_9_gram12_run (by decide +kernel)

def box9456_9_gram10 : Tree 12 := .split 9 0x987382a68764867172b68176b2a5a2659265 6 9 (-100742571325435) box9456_9_gram11 box9456_9_gram12
private theorem box9456_9_gram10_checked : box9456_9_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_9_gram10_run box9456_9_gram10_left_eq box9456_9_gram10_right_eq box9456_9_gram11_checked box9456_9_gram12_checked

def box9456_9_gram6 : Tree 12 := .split 18 0x87939387817687648793867193878176879393878764867187939041917676b974b9b496 5 6 (90682226477384) box9456_9_gram7 box9456_9_gram10
private theorem box9456_9_gram6_checked : box9456_9_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_9_gram6_run box9456_9_gram6_left_eq box9456_9_gram6_right_eq box9456_9_gram7_checked box9456_9_gram10_checked

private def box9456_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram5_right.bind (run row9456Orientation.signs 32 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184b8648764879382312130321076b9938782a681968694218496748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164))).map Grid.toRows)
private def box9456_9_gram13_run0 : Option (Grid 12) := box9456_9_gram13_run0Rows.map Grid.ofRows
private theorem box9456_9_gram13_run0_eq : (box9456_9_gram5_right.bind (run row9456Orientation.signs 32 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184b8648764879382312130321076b9938782a681968694218496748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164)) = box9456_9_gram13_run0 := by decide +kernel

private def box9456_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram13_run0.bind (run row9456Orientation.signs 26 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184))).map Grid.toRows)
private def box9456_9_gram13_run32 : Option (Grid 12) := box9456_9_gram13_run32Rows.map Grid.ofRows
private theorem box9456_9_gram13_run32_eq : (box9456_9_gram13_run0.bind (run row9456Orientation.signs 26 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184)) = box9456_9_gram13_run32 := by decide +kernel

private theorem box9456_9_gram13_run : box9456_9_gram5_right.bind (run row9456Orientation.signs 58 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184b8648764879382312130321076b9938782a681968694218496748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164) = box9456_9_gram13_run32 :=
  run_from_eq row9456Orientation.signs 32 26 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184b8648764879382312130321076b9938782a681968694218496748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164 box9456_9_gram13_run0_eq (box9456_9_gram13_run32_eq)

def box9456_9_gram13 : Tree 12 := .close 58 0x829592636392823163212130321085ba63b993b7928521846174b89371839873813282312130321085bab3986398b39793872184b8648764879382312130321076b9938782a681968694218496748793987374b99387b4968196967491748764632074b9609885a682a6b4968694769463949164
private theorem box9456_9_gram13_checked : box9456_9_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_9_gram13_run (by decide +kernel)

def box9456_9_gram5 : Tree 12 := .split 2 0x92a5a265 6 9 (-85052935696197) box9456_9_gram6 box9456_9_gram13
private theorem box9456_9_gram5_checked : box9456_9_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_9_gram5_run box9456_9_gram5_left_eq box9456_9_gram5_right_eq box9456_9_gram6_checked box9456_9_gram13_checked

def box9456_9_gram3 : Tree 12 := .split 3 0x814321404310 5 6 (68590057273006) box9456_9_gram4 box9456_9_gram5
private theorem box9456_9_gram3_checked : box9456_9_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_9_gram3_run box9456_9_gram3_left_eq box9456_9_gram3_right_eq box9456_9_gram4_checked box9456_9_gram5_checked

def box9456_9_gram1 : Tree 12 := .split 9 0x76b940314380431040314380431040314380 6 9 (-116432206954672) box9456_9_gram2 box9456_9_gram3
private theorem box9456_9_gram1_checked : box9456_9_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_9_gram1_run box9456_9_gram1_left_eq box9456_9_gram1_right_eq box9456_9_gram2_checked box9456_9_gram3_checked

private def box9456_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram0_right.bind (run row9456Orientation.signs 32 0x403143804031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box9456_9_gram14_run0 : Option (Grid 12) := box9456_9_gram14_run0Rows.map Grid.ofRows
private theorem box9456_9_gram14_run0_eq : (box9456_9_gram0_right.bind (run row9456Orientation.signs 32 0x403143804031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438040314380)) = box9456_9_gram14_run0 := by decide +kernel

private def box9456_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram14_run0.bind (run row9456Orientation.signs 1 0x4031))).map Grid.toRows)
private def box9456_9_gram14_run32 : Option (Grid 12) := box9456_9_gram14_run32Rows.map Grid.ofRows
private theorem box9456_9_gram14_run32_eq : (box9456_9_gram14_run0.bind (run row9456Orientation.signs 1 0x4031)) = box9456_9_gram14_run32 := by decide +kernel

private theorem box9456_9_gram14_run : box9456_9_gram0_right.bind (run row9456Orientation.signs 33 0x403143804031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438040314380) = box9456_9_gram14_run32 :=
  run_from_eq row9456Orientation.signs 32 1 0x403143804031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438040314380 box9456_9_gram14_run0_eq (box9456_9_gram14_run32_eq)

private def box9456_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram14_run32 0 0 6 9 (-107150532913840) false).map Grid.toRows)
private def box9456_9_gram14_left : Option (Grid 12) := box9456_9_gram14_leftRows.map Grid.ofRows
private theorem box9456_9_gram14_left_eq : splitChild? row9456Orientation.signs box9456_9_gram14_run32 0 0 6 9 (-107150532913840) false = box9456_9_gram14_left := by decide +kernel

private def box9456_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram14_run32 0 0 6 9 (-107150532913840) true).map Grid.toRows)
private def box9456_9_gram14_right : Option (Grid 12) := box9456_9_gram14_rightRows.map Grid.ofRows
private theorem box9456_9_gram14_right_eq : splitChild? row9456Orientation.signs box9456_9_gram14_run32 0 0 6 9 (-107150532913840) true = box9456_9_gram14_right := by decide +kernel

private def box9456_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram14_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_9_gram15_run0 : Option (Grid 12) := box9456_9_gram15_run0Rows.map Grid.ofRows
private theorem box9456_9_gram15_run0_eq : (box9456_9_gram14_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_9_gram15_run0 := by decide +kernel

private theorem box9456_9_gram15_run : box9456_9_gram14_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_9_gram15_run0 :=
  box9456_9_gram15_run0_eq

def box9456_9_gram15 : Tree 12 := .close 1 0x9065
private theorem box9456_9_gram15_checked : box9456_9_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram15_run (by decide +kernel)

private def box9456_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram14_right.bind (run row9456Orientation.signs 20 0x87939674605274b965979387b496967491748764879376b974b99387b49686948241403121404310))).map Grid.toRows)
private def box9456_9_gram16_run0 : Option (Grid 12) := box9456_9_gram16_run0Rows.map Grid.ofRows
private theorem box9456_9_gram16_run0_eq : (box9456_9_gram14_right.bind (run row9456Orientation.signs 20 0x87939674605274b965979387b496967491748764879376b974b99387b49686948241403121404310)) = box9456_9_gram16_run0 := by decide +kernel

private theorem box9456_9_gram16_run : box9456_9_gram14_right.bind (run row9456Orientation.signs 20 0x87939674605274b965979387b496967491748764879376b974b99387b49686948241403121404310) = box9456_9_gram16_run0 :=
  box9456_9_gram16_run0_eq

private def box9456_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram16_run0 0 0 5 6 (148847473970233) false).map Grid.toRows)
private def box9456_9_gram16_left : Option (Grid 12) := box9456_9_gram16_leftRows.map Grid.ofRows
private theorem box9456_9_gram16_left_eq : splitChild? row9456Orientation.signs box9456_9_gram16_run0 0 0 5 6 (148847473970233) false = box9456_9_gram16_left := by decide +kernel

private def box9456_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram16_run0 0 0 5 6 (148847473970233) true).map Grid.toRows)
private def box9456_9_gram16_right : Option (Grid 12) := box9456_9_gram16_rightRows.map Grid.ofRows
private theorem box9456_9_gram16_right_eq : splitChild? row9456Orientation.signs box9456_9_gram16_run0 0 0 5 6 (148847473970233) true = box9456_9_gram16_right := by decide +kernel

private def box9456_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram16_left.bind (run row9456Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box9456_9_gram17_run0 : Option (Grid 12) := box9456_9_gram17_run0Rows.map Grid.ofRows
private theorem box9456_9_gram17_run0_eq : (box9456_9_gram16_left.bind (run row9456Orientation.signs 2 0x82a6a265)) = box9456_9_gram17_run0 := by decide +kernel

private theorem box9456_9_gram17_run : box9456_9_gram16_left.bind (run row9456Orientation.signs 2 0x82a6a265) = box9456_9_gram17_run0 :=
  box9456_9_gram17_run0_eq

private def box9456_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram17_run0 0 0 6 9 (-81051575915107) false).map Grid.toRows)
private def box9456_9_gram17_left : Option (Grid 12) := box9456_9_gram17_leftRows.map Grid.ofRows
private theorem box9456_9_gram17_left_eq : splitChild? row9456Orientation.signs box9456_9_gram17_run0 0 0 6 9 (-81051575915107) false = box9456_9_gram17_left := by decide +kernel

private def box9456_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_9_gram17_run0 0 0 6 9 (-81051575915107) true).map Grid.toRows)
private def box9456_9_gram17_right : Option (Grid 12) := box9456_9_gram17_rightRows.map Grid.ofRows
private theorem box9456_9_gram17_right_eq : splitChild? row9456Orientation.signs box9456_9_gram17_run0 0 0 6 9 (-81051575915107) true = box9456_9_gram17_right := by decide +kernel

private def box9456_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram17_left.bind (run row9456Orientation.signs 32 0x4082805240525042823121905480928085402130321085a682a68096817686a52184987390825062605250428690829054808540609885a682a6817687648793987390825062904186906098938782a6917687649082867176b9549681969265))).map Grid.toRows)
private def box9456_9_gram18_run0 : Option (Grid 12) := box9456_9_gram18_run0Rows.map Grid.ofRows
private theorem box9456_9_gram18_run0_eq : (box9456_9_gram17_left.bind (run row9456Orientation.signs 32 0x4082805240525042823121905480928085402130321085a682a68096817686a52184987390825062605250428690829054808540609885a682a6817687648793987390825062904186906098938782a6917687649082867176b9549681969265)) = box9456_9_gram18_run0 := by decide +kernel

private def box9456_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram18_run0.bind (run row9456Orientation.signs 16 0x4082805240525042823121905480928085402130321085a682a68096817686a5))).map Grid.toRows)
private def box9456_9_gram18_run32 : Option (Grid 12) := box9456_9_gram18_run32Rows.map Grid.ofRows
private theorem box9456_9_gram18_run32_eq : (box9456_9_gram18_run0.bind (run row9456Orientation.signs 16 0x4082805240525042823121905480928085402130321085a682a68096817686a5)) = box9456_9_gram18_run32 := by decide +kernel

private theorem box9456_9_gram18_run : box9456_9_gram17_left.bind (run row9456Orientation.signs 48 0x4082805240525042823121905480928085402130321085a682a68096817686a52184987390825062605250428690829054808540609885a682a6817687648793987390825062904186906098938782a6917687649082867176b9549681969265) = box9456_9_gram18_run32 :=
  run_from_eq row9456Orientation.signs 32 16 0x4082805240525042823121905480928085402130321085a682a68096817686a52184987390825062605250428690829054808540609885a682a6817687648793987390825062904186906098938782a6917687649082867176b9549681969265 box9456_9_gram18_run0_eq (box9456_9_gram18_run32_eq)

def box9456_9_gram18 : Tree 12 := .close 48 0x4082805240525042823121905480928085402130321085a682a68096817686a52184987390825062605250428690829054808540609885a682a6817687648793987390825062904186906098938782a6917687649082867176b9549681969265
private theorem box9456_9_gram18_checked : box9456_9_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box9456_9_gram18_run (by decide +kernel)

private def box9456_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram17_right.bind (run row9456Orientation.signs 25 0x509885a68096908686a5908586949873605250425480854085ba54969674b86487645062904174b96098b496917686947694))).map Grid.toRows)
private def box9456_9_gram19_run0 : Option (Grid 12) := box9456_9_gram19_run0Rows.map Grid.ofRows
private theorem box9456_9_gram19_run0_eq : (box9456_9_gram17_right.bind (run row9456Orientation.signs 25 0x509885a68096908686a5908586949873605250425480854085ba54969674b86487645062904174b96098b496917686947694)) = box9456_9_gram19_run0 := by decide +kernel

private theorem box9456_9_gram19_run : box9456_9_gram17_right.bind (run row9456Orientation.signs 25 0x509885a68096908686a5908586949873605250425480854085ba54969674b86487645062904174b96098b496917686947694) = box9456_9_gram19_run0 :=
  box9456_9_gram19_run0_eq

def box9456_9_gram19 : Tree 12 := .close 25 0x509885a68096908686a5908586949873605250425480854085ba54969674b86487645062904174b96098b496917686947694
private theorem box9456_9_gram19_checked : box9456_9_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box9456_9_gram19_run (by decide +kernel)

def box9456_9_gram17 : Tree 12 := .split 2 0x82a6a265 6 9 (-81051575915107) box9456_9_gram18 box9456_9_gram19
private theorem box9456_9_gram17_checked : box9456_9_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box9456_9_gram17_run box9456_9_gram17_left_eq box9456_9_gram17_right_eq box9456_9_gram18_checked box9456_9_gram19_checked

private def box9456_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_9_gram16_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_9_gram20_run0 : Option (Grid 12) := box9456_9_gram20_run0Rows.map Grid.ofRows
private theorem box9456_9_gram20_run0_eq : (box9456_9_gram16_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_9_gram20_run0 := by decide +kernel

private theorem box9456_9_gram20_run : box9456_9_gram16_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_9_gram20_run0 :=
  box9456_9_gram20_run0_eq

def box9456_9_gram20 : Tree 12 := .close 1 0x9065
private theorem box9456_9_gram20_checked : box9456_9_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box9456_9_gram20_run (by decide +kernel)

def box9456_9_gram16 : Tree 12 := .split 20 0x87939674605274b965979387b496967491748764879376b974b99387b49686948241403121404310 5 6 (148847473970233) box9456_9_gram17 box9456_9_gram20
private theorem box9456_9_gram16_checked : box9456_9_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box9456_9_gram16_run box9456_9_gram16_left_eq box9456_9_gram16_right_eq box9456_9_gram17_checked box9456_9_gram20_checked

def box9456_9_gram14 : Tree 12 := .split 33 0x403143804031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438040314380 6 9 (-107150532913840) box9456_9_gram15 box9456_9_gram16
private theorem box9456_9_gram14_checked : box9456_9_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_9_gram14_run box9456_9_gram14_left_eq box9456_9_gram14_right_eq box9456_9_gram15_checked box9456_9_gram16_checked

def box9456_9_gram0 : Tree 12 := .split 4 0x9674908390425042 5 6 (112774395681763) box9456_9_gram1 box9456_9_gram14
private theorem box9456_9_gram0_checked : box9456_9_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_9_start = true :=
  Tree.checkToFrom_split_eq box9456_9_gram0_run box9456_9_gram0_left_eq box9456_9_gram0_right_eq box9456_9_gram1_checked box9456_9_gram14_checked

def box9456_9 : CoherenceTree 12 := .box box9456_9_gram0

theorem box9456_9_checked : box9456_9.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box9456_9_gram0)
    box9456_9_start_eq box9456_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
