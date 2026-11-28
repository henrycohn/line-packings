module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27087_12_start : Option (Grid 12) := box27087_12_startRows.map Grid.ofRows
private theorem box27087_12_start_eq : (some (angleStart row27087Pattern row27087Cuts (208221114021707, 208590549928640))) = box27087_12_start := by decide +kernel

private def box27087_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150))).map Grid.toRows)
private def box27087_12_gram0_run0 : Option (Grid 12) := box27087_12_gram0_run0Rows.map Grid.ofRows
private theorem box27087_12_gram0_run0_eq : (box27087_12_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150)) = box27087_12_gram0_run0 := by decide +kernel

private theorem box27087_12_gram0_run : box27087_12_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150) = box27087_12_gram0_run0 :=
  box27087_12_gram0_run0_eq

private def box27087_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram0_run0 0 0 3 7 (115134239152676) false).map Grid.toRows)
private def box27087_12_gram0_left : Option (Grid 12) := box27087_12_gram0_leftRows.map Grid.ofRows
private theorem box27087_12_gram0_left_eq : splitChild? row27087Orientation.signs box27087_12_gram0_run0 0 0 3 7 (115134239152676) false = box27087_12_gram0_left := by decide +kernel

private def box27087_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram0_run0 0 0 3 7 (115134239152676) true).map Grid.toRows)
private def box27087_12_gram0_right : Option (Grid 12) := box27087_12_gram0_rightRows.map Grid.ofRows
private theorem box27087_12_gram0_right_eq : splitChild? row27087Orientation.signs box27087_12_gram0_run0 0 0 3 7 (115134239152676) true = box27087_12_gram0_right := by decide +kernel

private theorem box27087_12_gram1_run : box27087_12_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_12_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_12_gram0_left

private def box27087_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram0_left 0 0 0 7 (109919051035207) false).map Grid.toRows)
private def box27087_12_gram1_left : Option (Grid 12) := box27087_12_gram1_leftRows.map Grid.ofRows
private theorem box27087_12_gram1_left_eq : splitChild? row27087Orientation.signs box27087_12_gram0_left 0 0 0 7 (109919051035207) false = box27087_12_gram1_left := by decide +kernel

private def box27087_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram0_left 0 0 0 7 (109919051035207) true).map Grid.toRows)
private def box27087_12_gram1_right : Option (Grid 12) := box27087_12_gram1_rightRows.map Grid.ofRows
private theorem box27087_12_gram1_right_eq : splitChild? row27087Orientation.signs box27087_12_gram0_left 0 0 0 7 (109919051035207) true = box27087_12_gram1_right := by decide +kernel

private theorem box27087_12_gram2_run : box27087_12_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_12_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_12_gram1_left

private def box27087_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram1_left 0 0 3 7 (70861200318567) false).map Grid.toRows)
private def box27087_12_gram2_left : Option (Grid 12) := box27087_12_gram2_leftRows.map Grid.ofRows
private theorem box27087_12_gram2_left_eq : splitChild? row27087Orientation.signs box27087_12_gram1_left 0 0 3 7 (70861200318567) false = box27087_12_gram2_left := by decide +kernel

private def box27087_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram1_left 0 0 3 7 (70861200318567) true).map Grid.toRows)
private def box27087_12_gram2_right : Option (Grid 12) := box27087_12_gram2_rightRows.map Grid.ofRows
private theorem box27087_12_gram2_right_eq : splitChild? row27087Orientation.signs box27087_12_gram1_left 0 0 3 7 (70861200318567) true = box27087_12_gram2_right := by decide +kernel

private def box27087_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram2_left.bind (run row27087Orientation.signs 19 0xa54353a2a372a532542121303210a573a2734231532142302130321032a7a253213032a7a573))).map Grid.toRows)
private def box27087_12_gram3_run0 : Option (Grid 12) := box27087_12_gram3_run0Rows.map Grid.ofRows
private theorem box27087_12_gram3_run0_eq : (box27087_12_gram2_left.bind (run row27087Orientation.signs 19 0xa54353a2a372a532542121303210a573a2734231532142302130321032a7a253213032a7a573)) = box27087_12_gram3_run0 := by decide +kernel

private theorem box27087_12_gram3_run : box27087_12_gram2_left.bind (run row27087Orientation.signs 19 0xa54353a2a372a532542121303210a573a2734231532142302130321032a7a253213032a7a573) = box27087_12_gram3_run0 :=
  box27087_12_gram3_run0_eq

def box27087_12_gram3 : Tree 12 := .close 19 0xa54353a2a372a532542121303210a573a2734231532142302130321032a7a253213032a7a573
private theorem box27087_12_gram3_checked : box27087_12_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram3_run (by decide +kernel)

private def box27087_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram2_right.bind (run row27087Orientation.signs 7 0x9241423150214210321021303270))).map Grid.toRows)
private def box27087_12_gram4_run0 : Option (Grid 12) := box27087_12_gram4_run0Rows.map Grid.ofRows
private theorem box27087_12_gram4_run0_eq : (box27087_12_gram2_right.bind (run row27087Orientation.signs 7 0x9241423150214210321021303270)) = box27087_12_gram4_run0 := by decide +kernel

private theorem box27087_12_gram4_run : box27087_12_gram2_right.bind (run row27087Orientation.signs 7 0x9241423150214210321021303270) = box27087_12_gram4_run0 :=
  box27087_12_gram4_run0_eq

private def box27087_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram4_run0 0 0 0 7 (68253606259832) false).map Grid.toRows)
private def box27087_12_gram4_left : Option (Grid 12) := box27087_12_gram4_leftRows.map Grid.ofRows
private theorem box27087_12_gram4_left_eq : splitChild? row27087Orientation.signs box27087_12_gram4_run0 0 0 0 7 (68253606259832) false = box27087_12_gram4_left := by decide +kernel

private def box27087_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram4_run0 0 0 0 7 (68253606259832) true).map Grid.toRows)
private def box27087_12_gram4_right : Option (Grid 12) := box27087_12_gram4_rightRows.map Grid.ofRows
private theorem box27087_12_gram4_right_eq : splitChild? row27087Orientation.signs box27087_12_gram4_run0 0 0 0 7 (68253606259832) true = box27087_12_gram4_right := by decide +kernel

private def box27087_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270))).map Grid.toRows)
private def box27087_12_gram5_run0 : Option (Grid 12) := box27087_12_gram5_run0Rows.map Grid.ofRows
private theorem box27087_12_gram5_run0_eq : (box27087_12_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270)) = box27087_12_gram5_run0 := by decide +kernel

private theorem box27087_12_gram5_run : box27087_12_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270) = box27087_12_gram5_run0 :=
  box27087_12_gram5_run0_eq

def box27087_12_gram5 : Tree 12 := .close 10 0xa073a043a372a072703273203210a25321303270
private theorem box27087_12_gram5_checked : box27087_12_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram5_run (by decide +kernel)

private def box27087_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram4_right.bind (run row27087Orientation.signs 6 0xa072a25374a0a530a0727430))).map Grid.toRows)
private def box27087_12_gram6_run0 : Option (Grid 12) := box27087_12_gram6_run0Rows.map Grid.ofRows
private theorem box27087_12_gram6_run0_eq : (box27087_12_gram4_right.bind (run row27087Orientation.signs 6 0xa072a25374a0a530a0727430)) = box27087_12_gram6_run0 := by decide +kernel

private theorem box27087_12_gram6_run : box27087_12_gram4_right.bind (run row27087Orientation.signs 6 0xa072a25374a0a530a0727430) = box27087_12_gram6_run0 :=
  box27087_12_gram6_run0_eq

private def box27087_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram6_run0 0 0 3 7 (92997719735621) false).map Grid.toRows)
private def box27087_12_gram6_left : Option (Grid 12) := box27087_12_gram6_leftRows.map Grid.ofRows
private theorem box27087_12_gram6_left_eq : splitChild? row27087Orientation.signs box27087_12_gram6_run0 0 0 3 7 (92997719735621) false = box27087_12_gram6_left := by decide +kernel

private def box27087_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram6_run0 0 0 3 7 (92997719735621) true).map Grid.toRows)
private def box27087_12_gram6_right : Option (Grid 12) := box27087_12_gram6_rightRows.map Grid.ofRows
private theorem box27087_12_gram6_right_eq : splitChild? row27087Orientation.signs box27087_12_gram6_run0 0 0 3 7 (92997719735621) true = box27087_12_gram6_right := by decide +kernel

private def box27087_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430))).map Grid.toRows)
private def box27087_12_gram7_run0 : Option (Grid 12) := box27087_12_gram7_run0Rows.map Grid.ofRows
private theorem box27087_12_gram7_run0_eq : (box27087_12_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430)) = box27087_12_gram7_run0 := by decide +kernel

private theorem box27087_12_gram7_run : box27087_12_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430) = box27087_12_gram7_run0 :=
  box27087_12_gram7_run0_eq

def box27087_12_gram7 : Tree 12 := .close 3 0x70a4a0737430
private theorem box27087_12_gram7_checked : box27087_12_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram7_run (by decide +kernel)

private def box27087_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270))).map Grid.toRows)
private def box27087_12_gram8_run0 : Option (Grid 12) := box27087_12_gram8_run0Rows.map Grid.ofRows
private theorem box27087_12_gram8_run0_eq : (box27087_12_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270)) = box27087_12_gram8_run0 := by decide +kernel

private theorem box27087_12_gram8_run : box27087_12_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270) = box27087_12_gram8_run0 :=
  box27087_12_gram8_run0_eq

private def box27087_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram8_run0 0 0 0 7 (89086328647519) false).map Grid.toRows)
private def box27087_12_gram8_left : Option (Grid 12) := box27087_12_gram8_leftRows.map Grid.ofRows
private theorem box27087_12_gram8_left_eq : splitChild? row27087Orientation.signs box27087_12_gram8_run0 0 0 0 7 (89086328647519) false = box27087_12_gram8_left := by decide +kernel

private def box27087_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram8_run0 0 0 0 7 (89086328647519) true).map Grid.toRows)
private def box27087_12_gram8_right : Option (Grid 12) := box27087_12_gram8_rightRows.map Grid.ofRows
private theorem box27087_12_gram8_right_eq : splitChild? row27087Orientation.signs box27087_12_gram8_run0 0 0 0 7 (89086328647519) true = box27087_12_gram8_right := by decide +kernel

private def box27087_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram8_left.bind (run row27087Orientation.signs 32 0x823181949162829192819261962184702130321061a882738132928186212130321061a8814374a08470a1408430a130213086208273a0738073a07260525032827132707130))).map Grid.toRows)
private def box27087_12_gram9_run0 : Option (Grid 12) := box27087_12_gram9_run0Rows.map Grid.ofRows
private theorem box27087_12_gram9_run0_eq : (box27087_12_gram8_left.bind (run row27087Orientation.signs 32 0x823181949162829192819261962184702130321061a882738132928186212130321061a8814374a08470a1408430a130213086208273a0738073a07260525032827132707130)) = box27087_12_gram9_run0 := by decide +kernel

private def box27087_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram9_run0.bind (run row27087Orientation.signs 3 0x823181949162))).map Grid.toRows)
private def box27087_12_gram9_run32 : Option (Grid 12) := box27087_12_gram9_run32Rows.map Grid.ofRows
private theorem box27087_12_gram9_run32_eq : (box27087_12_gram9_run0.bind (run row27087Orientation.signs 3 0x823181949162)) = box27087_12_gram9_run32 := by decide +kernel

private theorem box27087_12_gram9_run : box27087_12_gram8_left.bind (run row27087Orientation.signs 35 0x823181949162829192819261962184702130321061a882738132928186212130321061a8814374a08470a1408430a130213086208273a0738073a07260525032827132707130) = box27087_12_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 3 0x823181949162829192819261962184702130321061a882738132928186212130321061a8814374a08470a1408430a130213086208273a0738073a07260525032827132707130 box27087_12_gram9_run0_eq (box27087_12_gram9_run32_eq)

def box27087_12_gram9 : Tree 12 := .close 35 0x823181949162829192819261962184702130321061a882738132928186212130321061a8814374a08470a1408430a130213086208273a0738073a07260525032827132707130
private theorem box27087_12_gram9_checked : box27087_12_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram9_run (by decide +kernel)

private def box27087_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram8_right.bind (run row27087Orientation.signs 11 0xa074a073a072703273403240742042a774a042707430))).map Grid.toRows)
private def box27087_12_gram10_run0 : Option (Grid 12) := box27087_12_gram10_run0Rows.map Grid.ofRows
private theorem box27087_12_gram10_run0_eq : (box27087_12_gram8_right.bind (run row27087Orientation.signs 11 0xa074a073a072703273403240742042a774a042707430)) = box27087_12_gram10_run0 := by decide +kernel

private theorem box27087_12_gram10_run : box27087_12_gram8_right.bind (run row27087Orientation.signs 11 0xa074a073a072703273403240742042a774a042707430) = box27087_12_gram10_run0 :=
  box27087_12_gram10_run0_eq

def box27087_12_gram10 : Tree 12 := .close 11 0xa074a073a072703273403240742042a774a042707430
private theorem box27087_12_gram10_checked : box27087_12_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram10_run (by decide +kernel)

def box27087_12_gram8 : Tree 12 := .split 5 0x3210a2532130a5733270 0 7 (89086328647519) box27087_12_gram9 box27087_12_gram10
private theorem box27087_12_gram8_checked : box27087_12_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram8_run box27087_12_gram8_left_eq box27087_12_gram8_right_eq box27087_12_gram9_checked box27087_12_gram10_checked

def box27087_12_gram6 : Tree 12 := .split 6 0xa072a25374a0a530a0727430 3 7 (92997719735621) box27087_12_gram7 box27087_12_gram8
private theorem box27087_12_gram6_checked : box27087_12_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram6_run box27087_12_gram6_left_eq box27087_12_gram6_right_eq box27087_12_gram7_checked box27087_12_gram8_checked

def box27087_12_gram4 : Tree 12 := .split 7 0x9241423150214210321021303270 0 7 (68253606259832) box27087_12_gram5 box27087_12_gram6
private theorem box27087_12_gram4_checked : box27087_12_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram4_run box27087_12_gram4_left_eq box27087_12_gram4_right_eq box27087_12_gram5_checked box27087_12_gram6_checked

def box27087_12_gram2 : Tree 12 := .split 0 0x0 3 7 (70861200318567) box27087_12_gram3 box27087_12_gram4
private theorem box27087_12_gram2_checked : box27087_12_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_12_gram2_run box27087_12_gram2_left_eq box27087_12_gram2_right_eq box27087_12_gram3_checked box27087_12_gram4_checked

private theorem box27087_12_gram11_run : box27087_12_gram1_right.bind (run row27087Orientation.signs 0 0x0) = box27087_12_gram1_right :=
  run_from_zero row27087Orientation.signs 0 box27087_12_gram1_right

private def box27087_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram1_right 0 0 3 7 (70861200318567) false).map Grid.toRows)
private def box27087_12_gram11_left : Option (Grid 12) := box27087_12_gram11_leftRows.map Grid.ofRows
private theorem box27087_12_gram11_left_eq : splitChild? row27087Orientation.signs box27087_12_gram1_right 0 0 3 7 (70861200318567) false = box27087_12_gram11_left := by decide +kernel

private def box27087_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram1_right 0 0 3 7 (70861200318567) true).map Grid.toRows)
private def box27087_12_gram11_right : Option (Grid 12) := box27087_12_gram11_rightRows.map Grid.ofRows
private theorem box27087_12_gram11_right_eq : splitChild? row27087Orientation.signs box27087_12_gram1_right 0 0 3 7 (70861200318567) true = box27087_12_gram11_right := by decide +kernel

private def box27087_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_12_gram12_run0 : Option (Grid 12) := box27087_12_gram12_run0Rows.map Grid.ofRows
private theorem box27087_12_gram12_run0_eq : (box27087_12_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_12_gram12_run0 := by decide +kernel

private theorem box27087_12_gram12_run : box27087_12_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_12_gram12_run0 :=
  box27087_12_gram12_run0_eq

def box27087_12_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_12_gram12_checked : box27087_12_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram12_run (by decide +kernel)

private def box27087_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram11_right.bind (run row27087Orientation.signs 6 0x7091a25332707130a5737091))).map Grid.toRows)
private def box27087_12_gram13_run0 : Option (Grid 12) := box27087_12_gram13_run0Rows.map Grid.ofRows
private theorem box27087_12_gram13_run0_eq : (box27087_12_gram11_right.bind (run row27087Orientation.signs 6 0x7091a25332707130a5737091)) = box27087_12_gram13_run0 := by decide +kernel

private theorem box27087_12_gram13_run : box27087_12_gram11_right.bind (run row27087Orientation.signs 6 0x7091a25332707130a5737091) = box27087_12_gram13_run0 :=
  box27087_12_gram13_run0_eq

private def box27087_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram13_run0 0 0 0 7 (149268499062940) false).map Grid.toRows)
private def box27087_12_gram13_left : Option (Grid 12) := box27087_12_gram13_leftRows.map Grid.ofRows
private theorem box27087_12_gram13_left_eq : splitChild? row27087Orientation.signs box27087_12_gram13_run0 0 0 0 7 (149268499062940) false = box27087_12_gram13_left := by decide +kernel

private def box27087_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram13_run0 0 0 0 7 (149268499062940) true).map Grid.toRows)
private def box27087_12_gram13_right : Option (Grid 12) := box27087_12_gram13_rightRows.map Grid.ofRows
private theorem box27087_12_gram13_right_eq : splitChild? row27087Orientation.signs box27087_12_gram13_run0 0 0 0 7 (149268499062940) true = box27087_12_gram13_right := by decide +kernel

private def box27087_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram13_left.bind (run row27087Orientation.signs 6 0xa140a041a130a072a2533270))).map Grid.toRows)
private def box27087_12_gram14_run0 : Option (Grid 12) := box27087_12_gram14_run0Rows.map Grid.ofRows
private theorem box27087_12_gram14_run0_eq : (box27087_12_gram13_left.bind (run row27087Orientation.signs 6 0xa140a041a130a072a2533270)) = box27087_12_gram14_run0 := by decide +kernel

private theorem box27087_12_gram14_run : box27087_12_gram13_left.bind (run row27087Orientation.signs 6 0xa140a041a130a072a2533270) = box27087_12_gram14_run0 :=
  box27087_12_gram14_run0_eq

private def box27087_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram14_run0 0 0 3 7 (92997719735621) false).map Grid.toRows)
private def box27087_12_gram14_left : Option (Grid 12) := box27087_12_gram14_leftRows.map Grid.ofRows
private theorem box27087_12_gram14_left_eq : splitChild? row27087Orientation.signs box27087_12_gram14_run0 0 0 3 7 (92997719735621) false = box27087_12_gram14_left := by decide +kernel

private def box27087_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram14_run0 0 0 3 7 (92997719735621) true).map Grid.toRows)
private def box27087_12_gram14_right : Option (Grid 12) := box27087_12_gram14_rightRows.map Grid.ofRows
private theorem box27087_12_gram14_right_eq : splitChild? row27087Orientation.signs box27087_12_gram14_run0 0 0 3 7 (92997719735621) true = box27087_12_gram14_right := by decide +kernel

private def box27087_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram14_left.bind (run row27087Orientation.signs 3 0x71a4a1747430))).map Grid.toRows)
private def box27087_12_gram15_run0 : Option (Grid 12) := box27087_12_gram15_run0Rows.map Grid.ofRows
private theorem box27087_12_gram15_run0_eq : (box27087_12_gram14_left.bind (run row27087Orientation.signs 3 0x71a4a1747430)) = box27087_12_gram15_run0 := by decide +kernel

private theorem box27087_12_gram15_run : box27087_12_gram14_left.bind (run row27087Orientation.signs 3 0x71a4a1747430) = box27087_12_gram15_run0 :=
  box27087_12_gram15_run0_eq

def box27087_12_gram15 : Tree 12 := .close 3 0x71a4a1747430
private theorem box27087_12_gram15_checked : box27087_12_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram15_run (by decide +kernel)

private def box27087_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram14_right.bind (run row27087Orientation.signs 12 0x71a4a17474a0a140741071a4a041741071a4a17474307130))).map Grid.toRows)
private def box27087_12_gram16_run0 : Option (Grid 12) := box27087_12_gram16_run0Rows.map Grid.ofRows
private theorem box27087_12_gram16_run0_eq : (box27087_12_gram14_right.bind (run row27087Orientation.signs 12 0x71a4a17474a0a140741071a4a041741071a4a17474307130)) = box27087_12_gram16_run0 := by decide +kernel

private theorem box27087_12_gram16_run : box27087_12_gram14_right.bind (run row27087Orientation.signs 12 0x71a4a17474a0a140741071a4a041741071a4a17474307130) = box27087_12_gram16_run0 :=
  box27087_12_gram16_run0_eq

def box27087_12_gram16 : Tree 12 := .close 12 0x71a4a17474a0a140741071a4a041741071a4a17474307130
private theorem box27087_12_gram16_checked : box27087_12_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram16_run (by decide +kernel)

def box27087_12_gram14 : Tree 12 := .split 6 0xa140a041a130a072a2533270 3 7 (92997719735621) box27087_12_gram15 box27087_12_gram16
private theorem box27087_12_gram14_checked : box27087_12_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_12_gram14_run box27087_12_gram14_left_eq box27087_12_gram14_right_eq box27087_12_gram15_checked box27087_12_gram16_checked

private def box27087_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram13_right.bind (run row27087Orientation.signs 32 0x50425041423154215490218082708240324084305420541042a780a3a07270919781507174907190428082708430741080a342838273a253a053a0725072a532709197819071807132707130))).map Grid.toRows)
private def box27087_12_gram17_run0 : Option (Grid 12) := box27087_12_gram17_run0Rows.map Grid.ofRows
private theorem box27087_12_gram17_run0_eq : (box27087_12_gram13_right.bind (run row27087Orientation.signs 32 0x50425041423154215490218082708240324084305420541042a780a3a07270919781507174907190428082708430741080a342838273a253a053a0725072a532709197819071807132707130)) = box27087_12_gram17_run0 := by decide +kernel

private def box27087_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram17_run0.bind (run row27087Orientation.signs 6 0x504250414231542154902180))).map Grid.toRows)
private def box27087_12_gram17_run32 : Option (Grid 12) := box27087_12_gram17_run32Rows.map Grid.ofRows
private theorem box27087_12_gram17_run32_eq : (box27087_12_gram17_run0.bind (run row27087Orientation.signs 6 0x504250414231542154902180)) = box27087_12_gram17_run32 := by decide +kernel

private theorem box27087_12_gram17_run : box27087_12_gram13_right.bind (run row27087Orientation.signs 38 0x50425041423154215490218082708240324084305420541042a780a3a07270919781507174907190428082708430741080a342838273a253a053a0725072a532709197819071807132707130) = box27087_12_gram17_run32 :=
  run_from_eq row27087Orientation.signs 32 6 0x50425041423154215490218082708240324084305420541042a780a3a07270919781507174907190428082708430741080a342838273a253a053a0725072a532709197819071807132707130 box27087_12_gram17_run0_eq (box27087_12_gram17_run32_eq)

def box27087_12_gram17 : Tree 12 := .close 38 0x50425041423154215490218082708240324084305420541042a780a3a07270919781507174907190428082708430741080a342838273a253a053a0725072a532709197819071807132707130
private theorem box27087_12_gram17_checked : box27087_12_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram17_run (by decide +kernel)

def box27087_12_gram13 : Tree 12 := .split 6 0x7091a25332707130a5737091 0 7 (149268499062940) box27087_12_gram14 box27087_12_gram17
private theorem box27087_12_gram13_checked : box27087_12_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram13_run box27087_12_gram13_left_eq box27087_12_gram13_right_eq box27087_12_gram14_checked box27087_12_gram17_checked

def box27087_12_gram11 : Tree 12 := .split 0 0x0 3 7 (70861200318567) box27087_12_gram12 box27087_12_gram13
private theorem box27087_12_gram11_checked : box27087_12_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram11_run box27087_12_gram11_left_eq box27087_12_gram11_right_eq box27087_12_gram12_checked box27087_12_gram13_checked

def box27087_12_gram1 : Tree 12 := .split 0 0x0 0 7 (109919051035207) box27087_12_gram2 box27087_12_gram11
private theorem box27087_12_gram1_checked : box27087_12_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_12_gram1_run box27087_12_gram1_left_eq box27087_12_gram1_right_eq box27087_12_gram2_checked box27087_12_gram11_checked

private def box27087_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram0_right.bind (run row27087Orientation.signs 8 0x924142314210213063753275a265a573))).map Grid.toRows)
private def box27087_12_gram18_run0 : Option (Grid 12) := box27087_12_gram18_run0Rows.map Grid.ofRows
private theorem box27087_12_gram18_run0_eq : (box27087_12_gram0_right.bind (run row27087Orientation.signs 8 0x924142314210213063753275a265a573)) = box27087_12_gram18_run0 := by decide +kernel

private theorem box27087_12_gram18_run : box27087_12_gram0_right.bind (run row27087Orientation.signs 8 0x924142314210213063753275a265a573) = box27087_12_gram18_run0 :=
  box27087_12_gram18_run0_eq

private def box27087_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram18_run0 0 0 0 7 (122393961444439) false).map Grid.toRows)
private def box27087_12_gram18_left : Option (Grid 12) := box27087_12_gram18_leftRows.map Grid.ofRows
private theorem box27087_12_gram18_left_eq : splitChild? row27087Orientation.signs box27087_12_gram18_run0 0 0 0 7 (122393961444439) false = box27087_12_gram18_left := by decide +kernel

private def box27087_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram18_run0 0 0 0 7 (122393961444439) true).map Grid.toRows)
private def box27087_12_gram18_right : Option (Grid 12) := box27087_12_gram18_rightRows.map Grid.ofRows
private theorem box27087_12_gram18_right_eq : splitChild? row27087Orientation.signs box27087_12_gram18_run0 0 0 0 7 (122393961444439) true = box27087_12_gram18_right := by decide +kernel

private def box27087_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032103270))).map Grid.toRows)
private def box27087_12_gram19_run0 : Option (Grid 12) := box27087_12_gram19_run0Rows.map Grid.ofRows
private theorem box27087_12_gram19_run0_eq : (box27087_12_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032103270)) = box27087_12_gram19_run0 := by decide +kernel

private theorem box27087_12_gram19_run : box27087_12_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032103270) = box27087_12_gram19_run0 :=
  box27087_12_gram19_run0_eq

private def box27087_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram19_run0 0 0 0 7 (87796163627149) false).map Grid.toRows)
private def box27087_12_gram19_left : Option (Grid 12) := box27087_12_gram19_leftRows.map Grid.ofRows
private theorem box27087_12_gram19_left_eq : splitChild? row27087Orientation.signs box27087_12_gram19_run0 0 0 0 7 (87796163627149) false = box27087_12_gram19_left := by decide +kernel

private def box27087_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram19_run0 0 0 0 7 (87796163627149) true).map Grid.toRows)
private def box27087_12_gram19_right : Option (Grid 12) := box27087_12_gram19_rightRows.map Grid.ofRows
private theorem box27087_12_gram19_right_eq : splitChild? row27087Orientation.signs box27087_12_gram19_run0 0 0 0 7 (87796163627149) true = box27087_12_gram19_right := by decide +kernel

private def box27087_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_12_gram20_run0 : Option (Grid 12) := box27087_12_gram20_run0Rows.map Grid.ofRows
private theorem box27087_12_gram20_run0_eq : (box27087_12_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_12_gram20_run0 := by decide +kernel

private theorem box27087_12_gram20_run : box27087_12_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_12_gram20_run0 :=
  box27087_12_gram20_run0_eq

def box27087_12_gram20 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_12_gram20_checked : box27087_12_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram20_run (by decide +kernel)

private def box27087_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram19_right.bind (run row27087Orientation.signs 32 0xa041a174a98174a063203210a2536052a041532121303210a17474a02130321050a3a04121303210a174a14021303210a1302130a07297813270974074307130))).map Grid.toRows)
private def box27087_12_gram21_run0 : Option (Grid 12) := box27087_12_gram21_run0Rows.map Grid.ofRows
private theorem box27087_12_gram21_run0_eq : (box27087_12_gram19_right.bind (run row27087Orientation.signs 32 0xa041a174a98174a063203210a2536052a041532121303210a17474a02130321050a3a04121303210a174a14021303210a1302130a07297813270974074307130)) = box27087_12_gram21_run0 := by decide +kernel

private theorem box27087_12_gram21_run : box27087_12_gram19_right.bind (run row27087Orientation.signs 32 0xa041a174a98174a063203210a2536052a041532121303210a17474a02130321050a3a04121303210a174a14021303210a1302130a07297813270974074307130) = box27087_12_gram21_run0 :=
  box27087_12_gram21_run0_eq

private def box27087_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram21_run0 0 0 3 7 (136556401595938) false).map Grid.toRows)
private def box27087_12_gram21_left : Option (Grid 12) := box27087_12_gram21_leftRows.map Grid.ofRows
private theorem box27087_12_gram21_left_eq : splitChild? row27087Orientation.signs box27087_12_gram21_run0 0 0 3 7 (136556401595938) false = box27087_12_gram21_left := by decide +kernel

private def box27087_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram21_run0 0 0 3 7 (136556401595938) true).map Grid.toRows)
private def box27087_12_gram21_right : Option (Grid 12) := box27087_12_gram21_rightRows.map Grid.ofRows
private theorem box27087_12_gram21_right_eq : splitChild? row27087Orientation.signs box27087_12_gram21_run0 0 0 3 7 (136556401595938) true = box27087_12_gram21_right := by decide +kernel

private def box27087_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram21_left.bind (run row27087Orientation.signs 30 0x61a89621862161a892a69621862161a892a69621862161a89281967186217621a94061a88143908186218430862061a790748473827380737653a140))).map Grid.toRows)
private def box27087_12_gram22_run0 : Option (Grid 12) := box27087_12_gram22_run0Rows.map Grid.ofRows
private theorem box27087_12_gram22_run0_eq : (box27087_12_gram21_left.bind (run row27087Orientation.signs 30 0x61a89621862161a892a69621862161a892a69621862161a89281967186217621a94061a88143908186218430862061a790748473827380737653a140)) = box27087_12_gram22_run0 := by decide +kernel

private theorem box27087_12_gram22_run : box27087_12_gram21_left.bind (run row27087Orientation.signs 30 0x61a89621862161a892a69621862161a892a69621862161a89281967186217621a94061a88143908186218430862061a790748473827380737653a140) = box27087_12_gram22_run0 :=
  box27087_12_gram22_run0_eq

private def box27087_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram22_run0 0 0 0 7 (105095062535794) false).map Grid.toRows)
private def box27087_12_gram22_left : Option (Grid 12) := box27087_12_gram22_leftRows.map Grid.ofRows
private theorem box27087_12_gram22_left_eq : splitChild? row27087Orientation.signs box27087_12_gram22_run0 0 0 0 7 (105095062535794) false = box27087_12_gram22_left := by decide +kernel

private def box27087_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram22_run0 0 0 0 7 (105095062535794) true).map Grid.toRows)
private def box27087_12_gram22_right : Option (Grid 12) := box27087_12_gram22_rightRows.map Grid.ofRows
private theorem box27087_12_gram22_right_eq : splitChild? row27087Orientation.signs box27087_12_gram22_run0 0 0 0 7 (105095062535794) true = box27087_12_gram22_right := by decide +kernel

private def box27087_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram22_left.bind (run row27087Orientation.signs 21 0x619291629281926196212130612092a660a482738143a07292816471827176218470a270327074307130))).map Grid.toRows)
private def box27087_12_gram23_run0 : Option (Grid 12) := box27087_12_gram23_run0Rows.map Grid.ofRows
private theorem box27087_12_gram23_run0_eq : (box27087_12_gram22_left.bind (run row27087Orientation.signs 21 0x619291629281926196212130612092a660a482738143a07292816471827176218470a270327074307130)) = box27087_12_gram23_run0 := by decide +kernel

private theorem box27087_12_gram23_run : box27087_12_gram22_left.bind (run row27087Orientation.signs 21 0x619291629281926196212130612092a660a482738143a07292816471827176218470a270327074307130) = box27087_12_gram23_run0 :=
  box27087_12_gram23_run0_eq

def box27087_12_gram23 : Tree 12 := .close 21 0x619291629281926196212130612092a660a482738143a07292816471827176218470a270327074307130
private theorem box27087_12_gram23_checked : box27087_12_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram23_run (by decide +kernel)

private def box27087_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram22_right.bind (run row27087Orientation.signs 25 0x619861826172916286919281862186a076a082702130612060a480738143a0726072769197816471762174a0847032707130))).map Grid.toRows)
private def box27087_12_gram24_run0 : Option (Grid 12) := box27087_12_gram24_run0Rows.map Grid.ofRows
private theorem box27087_12_gram24_run0_eq : (box27087_12_gram22_right.bind (run row27087Orientation.signs 25 0x619861826172916286919281862186a076a082702130612060a480738143a0726072769197816471762174a0847032707130)) = box27087_12_gram24_run0 := by decide +kernel

private theorem box27087_12_gram24_run : box27087_12_gram22_right.bind (run row27087Orientation.signs 25 0x619861826172916286919281862186a076a082702130612060a480738143a0726072769197816471762174a0847032707130) = box27087_12_gram24_run0 :=
  box27087_12_gram24_run0_eq

def box27087_12_gram24 : Tree 12 := .close 25 0x619861826172916286919281862186a076a082702130612060a480738143a0726072769197816471762174a0847032707130
private theorem box27087_12_gram24_checked : box27087_12_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram24_run (by decide +kernel)

def box27087_12_gram22 : Tree 12 := .split 30 0x61a89621862161a892a69621862161a892a69621862161a89281967186217621a94061a88143908186218430862061a790748473827380737653a140 0 7 (105095062535794) box27087_12_gram23 box27087_12_gram24
private theorem box27087_12_gram22_checked : box27087_12_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_12_gram22_run box27087_12_gram22_left_eq box27087_12_gram22_right_eq box27087_12_gram23_checked box27087_12_gram24_checked

private def box27087_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_12_gram25_run0 : Option (Grid 12) := box27087_12_gram25_run0Rows.map Grid.ofRows
private theorem box27087_12_gram25_run0_eq : (box27087_12_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_12_gram25_run0 := by decide +kernel

private theorem box27087_12_gram25_run : box27087_12_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_12_gram25_run0 :=
  box27087_12_gram25_run0_eq

def box27087_12_gram25 : Tree 12 := .close 2 0xa065a573
private theorem box27087_12_gram25_checked : box27087_12_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram25_run (by decide +kernel)

def box27087_12_gram21 : Tree 12 := .split 32 0xa041a174a98174a063203210a2536052a041532121303210a17474a02130321050a3a04121303210a174a14021303210a1302130a07297813270974074307130 3 7 (136556401595938) box27087_12_gram22 box27087_12_gram25
private theorem box27087_12_gram21_checked : box27087_12_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram21_run box27087_12_gram21_left_eq box27087_12_gram21_right_eq box27087_12_gram22_checked box27087_12_gram25_checked

def box27087_12_gram19 : Tree 12 := .split 4 0x3210213032103270 0 7 (87796163627149) box27087_12_gram20 box27087_12_gram21
private theorem box27087_12_gram19_checked : box27087_12_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27087_12_gram19_run box27087_12_gram19_left_eq box27087_12_gram19_right_eq box27087_12_gram20_checked box27087_12_gram21_checked

private def box27087_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram18_right.bind (run row27087Orientation.signs 5 0x60727091807197407130))).map Grid.toRows)
private def box27087_12_gram26_run0 : Option (Grid 12) := box27087_12_gram26_run0Rows.map Grid.ofRows
private theorem box27087_12_gram26_run0_eq : (box27087_12_gram18_right.bind (run row27087Orientation.signs 5 0x60727091807197407130)) = box27087_12_gram26_run0 := by decide +kernel

private theorem box27087_12_gram26_run : box27087_12_gram18_right.bind (run row27087Orientation.signs 5 0x60727091807197407130) = box27087_12_gram26_run0 :=
  box27087_12_gram26_run0_eq

private def box27087_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram26_run0 0 0 0 7 (154244268908505) false).map Grid.toRows)
private def box27087_12_gram26_left : Option (Grid 12) := box27087_12_gram26_leftRows.map Grid.ofRows
private theorem box27087_12_gram26_left_eq : splitChild? row27087Orientation.signs box27087_12_gram26_run0 0 0 0 7 (154244268908505) false = box27087_12_gram26_left := by decide +kernel

private def box27087_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_12_gram26_run0 0 0 0 7 (154244268908505) true).map Grid.toRows)
private def box27087_12_gram26_right : Option (Grid 12) := box27087_12_gram26_rightRows.map Grid.ofRows
private theorem box27087_12_gram26_right_eq : splitChild? row27087Orientation.signs box27087_12_gram26_run0 0 0 0 7 (154244268908505) true = box27087_12_gram26_right := by decide +kernel

private def box27087_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram26_left.bind (run row27087Orientation.signs 32 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a14054105087a17465a38043a0726052a5715341504184a074a054a0a14063205087a26585a380a3605254a1a571a0413270a140a130a174a07285715471734174307130))).map Grid.toRows)
private def box27087_12_gram27_run0 : Option (Grid 12) := box27087_12_gram27_run0Rows.map Grid.ofRows
private theorem box27087_12_gram27_run0_eq : (box27087_12_gram26_left.bind (run row27087Orientation.signs 32 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a14054105087a17465a38043a0726052a5715341504184a074a054a0a14063205087a26585a380a3605254a1a571a0413270a140a130a174a07285715471734174307130)) = box27087_12_gram27_run0 := by decide +kernel

private def box27087_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram27_run0.bind (run row27087Orientation.signs 32 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a1405410))).map Grid.toRows)
private def box27087_12_gram27_run32 : Option (Grid 12) := box27087_12_gram27_run32Rows.map Grid.ofRows
private theorem box27087_12_gram27_run32_eq : (box27087_12_gram27_run0.bind (run row27087Orientation.signs 32 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a1405410)) = box27087_12_gram27_run32 := by decide +kernel

private def box27087_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram27_run32.bind (run row27087Orientation.signs 21 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a0))).map Grid.toRows)
private def box27087_12_gram27_run64 : Option (Grid 12) := box27087_12_gram27_run64Rows.map Grid.ofRows
private theorem box27087_12_gram27_run64_eq : (box27087_12_gram27_run32.bind (run row27087Orientation.signs 21 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a0)) = box27087_12_gram27_run64 := by decide +kernel

private theorem box27087_12_gram27_run : box27087_12_gram26_left.bind (run row27087Orientation.signs 85 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a14054105087a17465a38043a0726052a5715341504184a074a054a0a14063205087a26585a380a3605254a1a571a0413270a140a130a174a07285715471734174307130) = box27087_12_gram27_run64 :=
  run_from_eq row27087Orientation.signs 32 53 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a14054105087a17465a38043a0726052a5715341504184a074a054a0a14063205087a26585a380a3605254a1a571a0413270a140a130a174a07285715471734174307130 box27087_12_gram27_run0_eq (run_from_eq row27087Orientation.signs 32 21 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a1405410 box27087_12_gram27_run32_eq (box27087_12_gram27_run64_eq))

def box27087_12_gram27 : Tree 12 := .close 85 0x60a4a0646072a04176a064a0647060a4a1746072647176a074a061a860a460726471a041862176a074a021808270a14061a760a4a174765380438672a072647184a074a0a27082706350a14061a765a3765380436052a571a3415341a041504184a054a06350a14054105087a17465a38043a0726052a5715341504184a074a054a0a14063205087a26585a380a3605254a1a571a0413270a140a130a174a07285715471734174307130
private theorem box27087_12_gram27_checked : box27087_12_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27087_12_gram27_run (by decide +kernel)

private def box27087_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_12_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410))).map Grid.toRows)
private def box27087_12_gram28_run0 : Option (Grid 12) := box27087_12_gram28_run0Rows.map Grid.ofRows
private theorem box27087_12_gram28_run0_eq : (box27087_12_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410)) = box27087_12_gram28_run0 := by decide +kernel

private theorem box27087_12_gram28_run : box27087_12_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410) = box27087_12_gram28_run0 :=
  box27087_12_gram28_run0_eq

def box27087_12_gram28 : Tree 12 := .close 8 0xa074a053a07250717041743171307410
private theorem box27087_12_gram28_checked : box27087_12_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27087_12_gram28_run (by decide +kernel)

def box27087_12_gram26 : Tree 12 := .split 5 0x60727091807197407130 0 7 (154244268908505) box27087_12_gram27 box27087_12_gram28
private theorem box27087_12_gram26_checked : box27087_12_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram26_run box27087_12_gram26_left_eq box27087_12_gram26_right_eq box27087_12_gram27_checked box27087_12_gram28_checked

def box27087_12_gram18 : Tree 12 := .split 8 0x924142314210213063753275a265a573 0 7 (122393961444439) box27087_12_gram19 box27087_12_gram26
private theorem box27087_12_gram18_checked : box27087_12_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_12_gram18_run box27087_12_gram18_left_eq box27087_12_gram18_right_eq box27087_12_gram19_checked box27087_12_gram26_checked

def box27087_12_gram0 : Tree 12 := .split 7 0xa2533210a0436152827190412150 3 7 (115134239152676) box27087_12_gram1 box27087_12_gram18
private theorem box27087_12_gram0_checked : box27087_12_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_12_start = true :=
  Tree.checkToFrom_split_eq box27087_12_gram0_run box27087_12_gram0_left_eq box27087_12_gram0_right_eq box27087_12_gram1_checked box27087_12_gram18_checked

def box27087_12 : CoherenceTree 12 := .box box27087_12_gram0

theorem box27087_12_checked : box27087_12.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27087_12_gram0)
    box27087_12_start_eq box27087_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
