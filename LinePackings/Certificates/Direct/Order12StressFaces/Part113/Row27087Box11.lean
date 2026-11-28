module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27087_11_start : Option (Grid 12) := box27087_11_startRows.map Grid.ofRows
private theorem box27087_11_start_eq : (some (angleStart row27087Pattern row27087Cuts (207851678114774, 208221114021707))) = box27087_11_start := by decide +kernel

private def box27087_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615282719041))).map Grid.toRows)
private def box27087_11_gram0_run0 : Option (Grid 12) := box27087_11_gram0_run0Rows.map Grid.ofRows
private theorem box27087_11_gram0_run0_eq : (box27087_11_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615282719041)) = box27087_11_gram0_run0 := by decide +kernel

private theorem box27087_11_gram0_run : box27087_11_start.bind (run row27087Orientation.signs 8 0xa253321021505021a043615282719041) = box27087_11_gram0_run0 :=
  box27087_11_gram0_run0_eq

private def box27087_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram0_run0 0 0 3 7 (115052523533644) false).map Grid.toRows)
private def box27087_11_gram0_left : Option (Grid 12) := box27087_11_gram0_leftRows.map Grid.ofRows
private theorem box27087_11_gram0_left_eq : splitChild? row27087Orientation.signs box27087_11_gram0_run0 0 0 3 7 (115052523533644) false = box27087_11_gram0_left := by decide +kernel

private def box27087_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram0_run0 0 0 3 7 (115052523533644) true).map Grid.toRows)
private def box27087_11_gram0_right : Option (Grid 12) := box27087_11_gram0_rightRows.map Grid.ofRows
private theorem box27087_11_gram0_right_eq : splitChild? row27087Orientation.signs box27087_11_gram0_run0 0 0 3 7 (115052523533644) true = box27087_11_gram0_right := by decide +kernel

private theorem box27087_11_gram1_run : box27087_11_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_11_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_11_gram0_left

private def box27087_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram0_left 0 0 0 7 (109893539606568) false).map Grid.toRows)
private def box27087_11_gram1_left : Option (Grid 12) := box27087_11_gram1_leftRows.map Grid.ofRows
private theorem box27087_11_gram1_left_eq : splitChild? row27087Orientation.signs box27087_11_gram0_left 0 0 0 7 (109893539606568) false = box27087_11_gram1_left := by decide +kernel

private def box27087_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram0_left 0 0 0 7 (109893539606568) true).map Grid.toRows)
private def box27087_11_gram1_right : Option (Grid 12) := box27087_11_gram1_rightRows.map Grid.ofRows
private theorem box27087_11_gram1_right_eq : splitChild? row27087Orientation.signs box27087_11_gram0_left 0 0 0 7 (109893539606568) true = box27087_11_gram1_right := by decide +kernel

private theorem box27087_11_gram2_run : box27087_11_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_11_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_11_gram1_left

private def box27087_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram1_left 0 0 3 7 (70274246969371) false).map Grid.toRows)
private def box27087_11_gram2_left : Option (Grid 12) := box27087_11_gram2_leftRows.map Grid.ofRows
private theorem box27087_11_gram2_left_eq : splitChild? row27087Orientation.signs box27087_11_gram1_left 0 0 3 7 (70274246969371) false = box27087_11_gram2_left := by decide +kernel

private def box27087_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram1_left 0 0 3 7 (70274246969371) true).map Grid.toRows)
private def box27087_11_gram2_right : Option (Grid 12) := box27087_11_gram2_rightRows.map Grid.ofRows
private theorem box27087_11_gram2_right_eq : splitChild? row27087Orientation.signs box27087_11_gram1_left 0 0 3 7 (70274246969371) true = box27087_11_gram2_right := by decide +kernel

private def box27087_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram2_left.bind (run row27087Orientation.signs 16 0x10a3a143a043a372a152a53253212130321032a7a253a0535021213032a7a573))).map Grid.toRows)
private def box27087_11_gram3_run0 : Option (Grid 12) := box27087_11_gram3_run0Rows.map Grid.ofRows
private theorem box27087_11_gram3_run0_eq : (box27087_11_gram2_left.bind (run row27087Orientation.signs 16 0x10a3a143a043a372a152a53253212130321032a7a253a0535021213032a7a573)) = box27087_11_gram3_run0 := by decide +kernel

private theorem box27087_11_gram3_run : box27087_11_gram2_left.bind (run row27087Orientation.signs 16 0x10a3a143a043a372a152a53253212130321032a7a253a0535021213032a7a573) = box27087_11_gram3_run0 :=
  box27087_11_gram3_run0_eq

def box27087_11_gram3 : Tree 12 := .close 16 0x10a3a143a043a372a152a53253212130321032a7a253a0535021213032a7a573
private theorem box27087_11_gram3_checked : box27087_11_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram3_run (by decide +kernel)

private def box27087_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram2_right.bind (run row27087Orientation.signs 8 0x9241423142103210a2532130a5733270))).map Grid.toRows)
private def box27087_11_gram4_run0 : Option (Grid 12) := box27087_11_gram4_run0Rows.map Grid.ofRows
private theorem box27087_11_gram4_run0_eq : (box27087_11_gram2_right.bind (run row27087Orientation.signs 8 0x9241423142103210a2532130a5733270)) = box27087_11_gram4_run0 := by decide +kernel

private theorem box27087_11_gram4_run : box27087_11_gram2_right.bind (run row27087Orientation.signs 8 0x9241423142103210a2532130a5733270) = box27087_11_gram4_run0 :=
  box27087_11_gram4_run0_eq

private def box27087_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram4_run0 0 0 0 7 (67694755005833) false).map Grid.toRows)
private def box27087_11_gram4_left : Option (Grid 12) := box27087_11_gram4_leftRows.map Grid.ofRows
private theorem box27087_11_gram4_left_eq : splitChild? row27087Orientation.signs box27087_11_gram4_run0 0 0 0 7 (67694755005833) false = box27087_11_gram4_left := by decide +kernel

private def box27087_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram4_run0 0 0 0 7 (67694755005833) true).map Grid.toRows)
private def box27087_11_gram4_right : Option (Grid 12) := box27087_11_gram4_rightRows.map Grid.ofRows
private theorem box27087_11_gram4_right_eq : splitChild? row27087Orientation.signs box27087_11_gram4_run0 0 0 0 7 (67694755005833) true = box27087_11_gram4_right := by decide +kernel

private def box27087_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_11_gram5_run0 : Option (Grid 12) := box27087_11_gram5_run0Rows.map Grid.ofRows
private theorem box27087_11_gram5_run0_eq : (box27087_11_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_11_gram5_run0 := by decide +kernel

private theorem box27087_11_gram5_run : box27087_11_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_11_gram5_run0 :=
  box27087_11_gram5_run0_eq

def box27087_11_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_11_gram5_checked : box27087_11_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram5_run (by decide +kernel)

private def box27087_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram4_right.bind (run row27087Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27087_11_gram6_run0 : Option (Grid 12) := box27087_11_gram6_run0Rows.map Grid.ofRows
private theorem box27087_11_gram6_run0_eq : (box27087_11_gram4_right.bind (run row27087Orientation.signs 1 0xa072)) = box27087_11_gram6_run0 := by decide +kernel

private theorem box27087_11_gram6_run : box27087_11_gram4_right.bind (run row27087Orientation.signs 1 0xa072) = box27087_11_gram6_run0 :=
  box27087_11_gram6_run0_eq

private def box27087_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram6_run0 0 0 3 7 (92663385251507) false).map Grid.toRows)
private def box27087_11_gram6_left : Option (Grid 12) := box27087_11_gram6_leftRows.map Grid.ofRows
private theorem box27087_11_gram6_left_eq : splitChild? row27087Orientation.signs box27087_11_gram6_run0 0 0 3 7 (92663385251507) false = box27087_11_gram6_left := by decide +kernel

private def box27087_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram6_run0 0 0 3 7 (92663385251507) true).map Grid.toRows)
private def box27087_11_gram6_right : Option (Grid 12) := box27087_11_gram6_rightRows.map Grid.ofRows
private theorem box27087_11_gram6_right_eq : splitChild? row27087Orientation.signs box27087_11_gram6_run0 0 0 3 7 (92663385251507) true = box27087_11_gram6_right := by decide +kernel

private def box27087_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430))).map Grid.toRows)
private def box27087_11_gram7_run0 : Option (Grid 12) := box27087_11_gram7_run0Rows.map Grid.ofRows
private theorem box27087_11_gram7_run0_eq : (box27087_11_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430)) = box27087_11_gram7_run0 := by decide +kernel

private theorem box27087_11_gram7_run : box27087_11_gram6_left.bind (run row27087Orientation.signs 4 0x70a470a3a0737430) = box27087_11_gram7_run0 :=
  box27087_11_gram7_run0_eq

def box27087_11_gram7 : Tree 12 := .close 4 0x70a470a3a0737430
private theorem box27087_11_gram7_checked : box27087_11_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram7_run (by decide +kernel)

private def box27087_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270))).map Grid.toRows)
private def box27087_11_gram8_run0 : Option (Grid 12) := box27087_11_gram8_run0Rows.map Grid.ofRows
private theorem box27087_11_gram8_run0_eq : (box27087_11_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270)) = box27087_11_gram8_run0 := by decide +kernel

private theorem box27087_11_gram8_run : box27087_11_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270) = box27087_11_gram8_run0 :=
  box27087_11_gram8_run0_eq

private def box27087_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram8_run0 0 0 0 7 (88794147306200) false).map Grid.toRows)
private def box27087_11_gram8_left : Option (Grid 12) := box27087_11_gram8_leftRows.map Grid.ofRows
private theorem box27087_11_gram8_left_eq : splitChild? row27087Orientation.signs box27087_11_gram8_run0 0 0 0 7 (88794147306200) false = box27087_11_gram8_left := by decide +kernel

private def box27087_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram8_run0 0 0 0 7 (88794147306200) true).map Grid.toRows)
private def box27087_11_gram8_right : Option (Grid 12) := box27087_11_gram8_rightRows.map Grid.ofRows
private theorem box27087_11_gram8_right_eq : splitChild? row27087Orientation.signs box27087_11_gram8_run0 0 0 0 7 (88794147306200) true = box27087_11_gram8_right := by decide +kernel

private def box27087_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram8_left.bind (run row27087Orientation.signs 32 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba539281862153218470a5403240423021305410321061a842a7502174a0a270a140a130213086208273a0738073a2535043a072b352605250325471327074307130))).map Grid.toRows)
private def box27087_11_gram9_run0 : Option (Grid 12) := box27087_11_gram9_run0Rows.map Grid.ofRows
private theorem box27087_11_gram9_run0_eq : (box27087_11_gram8_left.bind (run row27087Orientation.signs 32 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba539281862153218470a5403240423021305410321061a842a7502174a0a270a140a130213086208273a0738073a2535043a072b352605250325471327074307130)) = box27087_11_gram9_run0 := by decide +kernel

private def box27087_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram9_run0.bind (run row27087Orientation.signs 16 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba53))).map Grid.toRows)
private def box27087_11_gram9_run32 : Option (Grid 12) := box27087_11_gram9_run32Rows.map Grid.ofRows
private theorem box27087_11_gram9_run32_eq : (box27087_11_gram9_run0.bind (run row27087Orientation.signs 16 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba53)) = box27087_11_gram9_run32 := by decide +kernel

private theorem box27087_11_gram9_run : box27087_11_gram8_left.bind (run row27087Orientation.signs 48 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba539281862153218470a5403240423021305410321061a842a7502174a0a270a140a130213086208273a0738073a2535043a072b352605250325471327074307130) = box27087_11_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 16 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba539281862153218470a5403240423021305410321061a842a7502174a0a270a140a130213086208273a0738073a2535043a072b352605250325471327074307130 box27087_11_gram9_run0_eq (box27087_11_gram9_run32_eq)

def box27087_11_gram9 : Tree 12 := .close 48 0x819491628132829192818271926196212130321061a892b6b2a6a2738273ba539281862153218470a5403240423021305410321061a842a7502174a0a270a140a130213086208273a0738073a2535043a072b352605250325471327074307130
private theorem box27087_11_gram9_checked : box27087_11_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram9_run (by decide +kernel)

private def box27087_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram8_right.bind (run row27087Orientation.signs 5 0x7043742042a774a07430))).map Grid.toRows)
private def box27087_11_gram10_run0 : Option (Grid 12) := box27087_11_gram10_run0Rows.map Grid.ofRows
private theorem box27087_11_gram10_run0_eq : (box27087_11_gram8_right.bind (run row27087Orientation.signs 5 0x7043742042a774a07430)) = box27087_11_gram10_run0 := by decide +kernel

private theorem box27087_11_gram10_run : box27087_11_gram8_right.bind (run row27087Orientation.signs 5 0x7043742042a774a07430) = box27087_11_gram10_run0 :=
  box27087_11_gram10_run0_eq

def box27087_11_gram10 : Tree 12 := .close 5 0x7043742042a774a07430
private theorem box27087_11_gram10_checked : box27087_11_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_11_gram10_run (by decide +kernel)

def box27087_11_gram8 : Tree 12 := .split 5 0x3210a2532130a5733270 0 7 (88794147306200) box27087_11_gram9 box27087_11_gram10
private theorem box27087_11_gram8_checked : box27087_11_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram8_run box27087_11_gram8_left_eq box27087_11_gram8_right_eq box27087_11_gram9_checked box27087_11_gram10_checked

def box27087_11_gram6 : Tree 12 := .split 1 0xa072 3 7 (92663385251507) box27087_11_gram7 box27087_11_gram8
private theorem box27087_11_gram6_checked : box27087_11_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram6_run box27087_11_gram6_left_eq box27087_11_gram6_right_eq box27087_11_gram7_checked box27087_11_gram8_checked

def box27087_11_gram4 : Tree 12 := .split 8 0x9241423142103210a2532130a5733270 0 7 (67694755005833) box27087_11_gram5 box27087_11_gram6
private theorem box27087_11_gram4_checked : box27087_11_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram4_run box27087_11_gram4_left_eq box27087_11_gram4_right_eq box27087_11_gram5_checked box27087_11_gram6_checked

def box27087_11_gram2 : Tree 12 := .split 0 0x0 3 7 (70274246969371) box27087_11_gram3 box27087_11_gram4
private theorem box27087_11_gram2_checked : box27087_11_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_11_gram2_run box27087_11_gram2_left_eq box27087_11_gram2_right_eq box27087_11_gram3_checked box27087_11_gram4_checked

private theorem box27087_11_gram11_run : box27087_11_gram1_right.bind (run row27087Orientation.signs 0 0x0) = box27087_11_gram1_right :=
  run_from_zero row27087Orientation.signs 0 box27087_11_gram1_right

private def box27087_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram1_right 0 0 3 7 (70274246969371) false).map Grid.toRows)
private def box27087_11_gram11_left : Option (Grid 12) := box27087_11_gram11_leftRows.map Grid.ofRows
private theorem box27087_11_gram11_left_eq : splitChild? row27087Orientation.signs box27087_11_gram1_right 0 0 3 7 (70274246969371) false = box27087_11_gram11_left := by decide +kernel

private def box27087_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram1_right 0 0 3 7 (70274246969371) true).map Grid.toRows)
private def box27087_11_gram11_right : Option (Grid 12) := box27087_11_gram11_rightRows.map Grid.ofRows
private theorem box27087_11_gram11_right_eq : splitChild? row27087Orientation.signs box27087_11_gram1_right 0 0 3 7 (70274246969371) true = box27087_11_gram11_right := by decide +kernel

private def box27087_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_11_gram12_run0 : Option (Grid 12) := box27087_11_gram12_run0Rows.map Grid.ofRows
private theorem box27087_11_gram12_run0_eq : (box27087_11_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_11_gram12_run0 := by decide +kernel

private theorem box27087_11_gram12_run : box27087_11_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_11_gram12_run0 :=
  box27087_11_gram12_run0_eq

def box27087_11_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_11_gram12_checked : box27087_11_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram12_run (by decide +kernel)

private def box27087_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram11_right.bind (run row27087Orientation.signs 3 0xa2537091a573))).map Grid.toRows)
private def box27087_11_gram13_run0 : Option (Grid 12) := box27087_11_gram13_run0Rows.map Grid.ofRows
private theorem box27087_11_gram13_run0_eq : (box27087_11_gram11_right.bind (run row27087Orientation.signs 3 0xa2537091a573)) = box27087_11_gram13_run0 := by decide +kernel

private theorem box27087_11_gram13_run : box27087_11_gram11_right.bind (run row27087Orientation.signs 3 0xa2537091a573) = box27087_11_gram13_run0 :=
  box27087_11_gram13_run0_eq

private def box27087_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram13_run0 0 0 0 7 (149741274562315) false).map Grid.toRows)
private def box27087_11_gram13_left : Option (Grid 12) := box27087_11_gram13_leftRows.map Grid.ofRows
private theorem box27087_11_gram13_left_eq : splitChild? row27087Orientation.signs box27087_11_gram13_run0 0 0 0 7 (149741274562315) false = box27087_11_gram13_left := by decide +kernel

private def box27087_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram13_run0 0 0 0 7 (149741274562315) true).map Grid.toRows)
private def box27087_11_gram13_right : Option (Grid 12) := box27087_11_gram13_rightRows.map Grid.ofRows
private theorem box27087_11_gram13_right_eq : splitChild? row27087Orientation.signs box27087_11_gram13_run0 0 0 0 7 (149741274562315) true = box27087_11_gram13_right := by decide +kernel

private def box27087_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram13_left.bind (run row27087Orientation.signs 13 0x71a4741071a4741071a4a140a072a130a253a072327074307130))).map Grid.toRows)
private def box27087_11_gram14_run0 : Option (Grid 12) := box27087_11_gram14_run0Rows.map Grid.ofRows
private theorem box27087_11_gram14_run0_eq : (box27087_11_gram13_left.bind (run row27087Orientation.signs 13 0x71a4741071a4741071a4a140a072a130a253a072327074307130)) = box27087_11_gram14_run0 := by decide +kernel

private theorem box27087_11_gram14_run : box27087_11_gram13_left.bind (run row27087Orientation.signs 13 0x71a4741071a4741071a4a140a072a130a253a072327074307130) = box27087_11_gram14_run0 :=
  box27087_11_gram14_run0_eq

def box27087_11_gram14 : Tree 12 := .close 13 0x71a4741071a4741071a4a140a072a130a253a072327074307130
private theorem box27087_11_gram14_checked : box27087_11_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram14_run (by decide +kernel)

private def box27087_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram13_right.bind (run row27087Orientation.signs 32 0x504250414231542154902180827082405240324084305420541042a780a3a072709197815071749071904280827032708430741080a342838273a253a053a0725072a532709197819071807132707130))).map Grid.toRows)
private def box27087_11_gram15_run0 : Option (Grid 12) := box27087_11_gram15_run0Rows.map Grid.ofRows
private theorem box27087_11_gram15_run0_eq : (box27087_11_gram13_right.bind (run row27087Orientation.signs 32 0x504250414231542154902180827082405240324084305420541042a780a3a072709197815071749071904280827032708430741080a342838273a253a053a0725072a532709197819071807132707130)) = box27087_11_gram15_run0 := by decide +kernel

private def box27087_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram15_run0.bind (run row27087Orientation.signs 8 0x50425041423154215490218082708240))).map Grid.toRows)
private def box27087_11_gram15_run32 : Option (Grid 12) := box27087_11_gram15_run32Rows.map Grid.ofRows
private theorem box27087_11_gram15_run32_eq : (box27087_11_gram15_run0.bind (run row27087Orientation.signs 8 0x50425041423154215490218082708240)) = box27087_11_gram15_run32 := by decide +kernel

private theorem box27087_11_gram15_run : box27087_11_gram13_right.bind (run row27087Orientation.signs 40 0x504250414231542154902180827082405240324084305420541042a780a3a072709197815071749071904280827032708430741080a342838273a253a053a0725072a532709197819071807132707130) = box27087_11_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 8 0x504250414231542154902180827082405240324084305420541042a780a3a072709197815071749071904280827032708430741080a342838273a253a053a0725072a532709197819071807132707130 box27087_11_gram15_run0_eq (box27087_11_gram15_run32_eq)

def box27087_11_gram15 : Tree 12 := .close 40 0x504250414231542154902180827082405240324084305420541042a780a3a072709197815071749071904280827032708430741080a342838273a253a053a0725072a532709197819071807132707130
private theorem box27087_11_gram15_checked : box27087_11_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_11_gram15_run (by decide +kernel)

def box27087_11_gram13 : Tree 12 := .split 3 0xa2537091a573 0 7 (149741274562315) box27087_11_gram14 box27087_11_gram15
private theorem box27087_11_gram13_checked : box27087_11_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram13_run box27087_11_gram13_left_eq box27087_11_gram13_right_eq box27087_11_gram14_checked box27087_11_gram15_checked

def box27087_11_gram11 : Tree 12 := .split 0 0x0 3 7 (70274246969371) box27087_11_gram12 box27087_11_gram13
private theorem box27087_11_gram11_checked : box27087_11_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram11_run box27087_11_gram11_left_eq box27087_11_gram11_right_eq box27087_11_gram12_checked box27087_11_gram13_checked

def box27087_11_gram1 : Tree 12 := .split 0 0x0 0 7 (109893539606568) box27087_11_gram2 box27087_11_gram11
private theorem box27087_11_gram1_checked : box27087_11_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_11_gram1_run box27087_11_gram1_left_eq box27087_11_gram1_right_eq box27087_11_gram2_checked box27087_11_gram11_checked

private def box27087_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram0_right.bind (run row27087Orientation.signs 13 0x213032109240213042103210213063753275a26585a3a5737043))).map Grid.toRows)
private def box27087_11_gram16_run0 : Option (Grid 12) := box27087_11_gram16_run0Rows.map Grid.ofRows
private theorem box27087_11_gram16_run0_eq : (box27087_11_gram0_right.bind (run row27087Orientation.signs 13 0x213032109240213042103210213063753275a26585a3a5737043)) = box27087_11_gram16_run0 := by decide +kernel

private theorem box27087_11_gram16_run : box27087_11_gram0_right.bind (run row27087Orientation.signs 13 0x213032109240213042103210213063753275a26585a3a5737043) = box27087_11_gram16_run0 :=
  box27087_11_gram16_run0_eq

private def box27087_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram16_run0 0 0 0 7 (121892877756918) false).map Grid.toRows)
private def box27087_11_gram16_left : Option (Grid 12) := box27087_11_gram16_leftRows.map Grid.ofRows
private theorem box27087_11_gram16_left_eq : splitChild? row27087Orientation.signs box27087_11_gram16_run0 0 0 0 7 (121892877756918) false = box27087_11_gram16_left := by decide +kernel

private def box27087_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram16_run0 0 0 0 7 (121892877756918) true).map Grid.toRows)
private def box27087_11_gram16_right : Option (Grid 12) := box27087_11_gram16_rightRows.map Grid.ofRows
private theorem box27087_11_gram16_right_eq : splitChild? row27087Orientation.signs box27087_11_gram16_run0 0 0 0 7 (121892877756918) true = box27087_11_gram16_right := by decide +kernel

private def box27087_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270))).map Grid.toRows)
private def box27087_11_gram17_run0 : Option (Grid 12) := box27087_11_gram17_run0Rows.map Grid.ofRows
private theorem box27087_11_gram17_run0_eq : (box27087_11_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270)) = box27087_11_gram17_run0 := by decide +kernel

private theorem box27087_11_gram17_run : box27087_11_gram16_left.bind (run row27087Orientation.signs 3 0x321021303270) = box27087_11_gram17_run0 :=
  box27087_11_gram17_run0_eq

private def box27087_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram17_run0 0 0 0 7 (86486727324819) false).map Grid.toRows)
private def box27087_11_gram17_left : Option (Grid 12) := box27087_11_gram17_leftRows.map Grid.ofRows
private theorem box27087_11_gram17_left_eq : splitChild? row27087Orientation.signs box27087_11_gram17_run0 0 0 0 7 (86486727324819) false = box27087_11_gram17_left := by decide +kernel

private def box27087_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram17_run0 0 0 0 7 (86486727324819) true).map Grid.toRows)
private def box27087_11_gram17_right : Option (Grid 12) := box27087_11_gram17_rightRows.map Grid.ofRows
private theorem box27087_11_gram17_right_eq : splitChild? row27087Orientation.signs box27087_11_gram17_run0 0 0 0 7 (86486727324819) true = box27087_11_gram17_right := by decide +kernel

private def box27087_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270))).map Grid.toRows)
private def box27087_11_gram18_run0 : Option (Grid 12) := box27087_11_gram18_run0Rows.map Grid.ofRows
private theorem box27087_11_gram18_run0_eq : (box27087_11_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270)) = box27087_11_gram18_run0 := by decide +kernel

private theorem box27087_11_gram18_run : box27087_11_gram17_left.bind (run row27087Orientation.signs 4 0x3120327070323270) = box27087_11_gram18_run0 :=
  box27087_11_gram18_run0_eq

def box27087_11_gram18 : Tree 12 := .close 4 0x3120327070323270
private theorem box27087_11_gram18_checked : box27087_11_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram18_run (by decide +kernel)

private def box27087_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram17_right.bind (run row27087Orientation.signs 18 0x21306320321060522130321050a353212130321021303210a1302130a072327074307130))).map Grid.toRows)
private def box27087_11_gram19_run0 : Option (Grid 12) := box27087_11_gram19_run0Rows.map Grid.ofRows
private theorem box27087_11_gram19_run0_eq : (box27087_11_gram17_right.bind (run row27087Orientation.signs 18 0x21306320321060522130321050a353212130321021303210a1302130a072327074307130)) = box27087_11_gram19_run0 := by decide +kernel

private theorem box27087_11_gram19_run : box27087_11_gram17_right.bind (run row27087Orientation.signs 18 0x21306320321060522130321050a353212130321021303210a1302130a072327074307130) = box27087_11_gram19_run0 :=
  box27087_11_gram19_run0_eq

private def box27087_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram19_run0 0 0 3 7 (137002407514474) false).map Grid.toRows)
private def box27087_11_gram19_left : Option (Grid 12) := box27087_11_gram19_leftRows.map Grid.ofRows
private theorem box27087_11_gram19_left_eq : splitChild? row27087Orientation.signs box27087_11_gram19_run0 0 0 3 7 (137002407514474) false = box27087_11_gram19_left := by decide +kernel

private def box27087_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram19_run0 0 0 3 7 (137002407514474) true).map Grid.toRows)
private def box27087_11_gram19_right : Option (Grid 12) := box27087_11_gram19_rightRows.map Grid.ofRows
private theorem box27087_11_gram19_right_eq : splitChild? row27087Orientation.signs box27087_11_gram19_run0 0 0 3 7 (137002407514474) true = box27087_11_gram19_right := by decide +kernel

private def box27087_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram19_left.bind (run row27087Orientation.signs 11 0x61a88143a04184308620a174847382738073a981a140))).map Grid.toRows)
private def box27087_11_gram20_run0 : Option (Grid 12) := box27087_11_gram20_run0Rows.map Grid.ofRows
private theorem box27087_11_gram20_run0_eq : (box27087_11_gram19_left.bind (run row27087Orientation.signs 11 0x61a88143a04184308620a174847382738073a981a140)) = box27087_11_gram20_run0 := by decide +kernel

private theorem box27087_11_gram20_run : box27087_11_gram19_left.bind (run row27087Orientation.signs 11 0x61a88143a04184308620a174847382738073a981a140) = box27087_11_gram20_run0 :=
  box27087_11_gram20_run0_eq

private def box27087_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram20_run0 0 0 0 7 (104189802540868) false).map Grid.toRows)
private def box27087_11_gram20_left : Option (Grid 12) := box27087_11_gram20_leftRows.map Grid.ofRows
private theorem box27087_11_gram20_left_eq : splitChild? row27087Orientation.signs box27087_11_gram20_run0 0 0 0 7 (104189802540868) false = box27087_11_gram20_left := by decide +kernel

private def box27087_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram20_run0 0 0 0 7 (104189802540868) true).map Grid.toRows)
private def box27087_11_gram20_right : Option (Grid 12) := box27087_11_gram20_rightRows.map Grid.ofRows
private theorem box27087_11_gram20_right_eq : splitChild? row27087Orientation.signs box27087_11_gram20_run0 0 0 0 7 (104189802540868) true = box27087_11_gram20_right := by decide +kernel

private def box27087_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram20_left.bind (run row27087Orientation.signs 19 0x91629621967061a890749781928186217621a1402130827376538143a0728470327074307130))).map Grid.toRows)
private def box27087_11_gram21_run0 : Option (Grid 12) := box27087_11_gram21_run0Rows.map Grid.ofRows
private theorem box27087_11_gram21_run0_eq : (box27087_11_gram20_left.bind (run row27087Orientation.signs 19 0x91629621967061a890749781928186217621a1402130827376538143a0728470327074307130)) = box27087_11_gram21_run0 := by decide +kernel

private theorem box27087_11_gram21_run : box27087_11_gram20_left.bind (run row27087Orientation.signs 19 0x91629621967061a890749781928186217621a1402130827376538143a0728470327074307130) = box27087_11_gram21_run0 :=
  box27087_11_gram21_run0_eq

def box27087_11_gram21 : Tree 12 := .close 19 0x91629621967061a890749781928186217621a1402130827376538143a0728470327074307130
private theorem box27087_11_gram21_checked : box27087_11_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram21_run (by decide +kernel)

private def box27087_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram20_right.bind (run row27087Orientation.signs 32 0x80628032869182919261324021406120321061a892a642a660a4814396716471a04186217621602186a084a074a0a27082704270a940a140213061a8a17490748073a072978186218270327074307130))).map Grid.toRows)
private def box27087_11_gram22_run0 : Option (Grid 12) := box27087_11_gram22_run0Rows.map Grid.ofRows
private theorem box27087_11_gram22_run0_eq : (box27087_11_gram20_right.bind (run row27087Orientation.signs 32 0x80628032869182919261324021406120321061a892a642a660a4814396716471a04186217621602186a084a074a0a27082704270a940a140213061a8a17490748073a072978186218270327074307130)) = box27087_11_gram22_run0 := by decide +kernel

private def box27087_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram22_run0.bind (run row27087Orientation.signs 8 0x80628032869182919261324021406120))).map Grid.toRows)
private def box27087_11_gram22_run32 : Option (Grid 12) := box27087_11_gram22_run32Rows.map Grid.ofRows
private theorem box27087_11_gram22_run32_eq : (box27087_11_gram22_run0.bind (run row27087Orientation.signs 8 0x80628032869182919261324021406120)) = box27087_11_gram22_run32 := by decide +kernel

private theorem box27087_11_gram22_run : box27087_11_gram20_right.bind (run row27087Orientation.signs 40 0x80628032869182919261324021406120321061a892a642a660a4814396716471a04186217621602186a084a074a0a27082704270a940a140213061a8a17490748073a072978186218270327074307130) = box27087_11_gram22_run32 :=
  run_from_eq row27087Orientation.signs 32 8 0x80628032869182919261324021406120321061a892a642a660a4814396716471a04186217621602186a084a074a0a27082704270a940a140213061a8a17490748073a072978186218270327074307130 box27087_11_gram22_run0_eq (box27087_11_gram22_run32_eq)

def box27087_11_gram22 : Tree 12 := .close 40 0x80628032869182919261324021406120321061a892a642a660a4814396716471a04186217621602186a084a074a0a27082704270a940a140213061a8a17490748073a072978186218270327074307130
private theorem box27087_11_gram22_checked : box27087_11_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27087_11_gram22_run (by decide +kernel)

def box27087_11_gram20 : Tree 12 := .split 11 0x61a88143a04184308620a174847382738073a981a140 0 7 (104189802540868) box27087_11_gram21 box27087_11_gram22
private theorem box27087_11_gram20_checked : box27087_11_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27087_11_gram20_run box27087_11_gram20_left_eq box27087_11_gram20_right_eq box27087_11_gram21_checked box27087_11_gram22_checked

private def box27087_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_11_gram23_run0 : Option (Grid 12) := box27087_11_gram23_run0Rows.map Grid.ofRows
private theorem box27087_11_gram23_run0_eq : (box27087_11_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_11_gram23_run0 := by decide +kernel

private theorem box27087_11_gram23_run : box27087_11_gram19_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_11_gram23_run0 :=
  box27087_11_gram23_run0_eq

def box27087_11_gram23 : Tree 12 := .close 2 0xa065a573
private theorem box27087_11_gram23_checked : box27087_11_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27087_11_gram23_run (by decide +kernel)

def box27087_11_gram19 : Tree 12 := .split 18 0x21306320321060522130321050a353212130321021303210a1302130a072327074307130 3 7 (137002407514474) box27087_11_gram20 box27087_11_gram23
private theorem box27087_11_gram19_checked : box27087_11_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram19_run box27087_11_gram19_left_eq box27087_11_gram19_right_eq box27087_11_gram20_checked box27087_11_gram23_checked

def box27087_11_gram17 : Tree 12 := .split 3 0x321021303270 0 7 (86486727324819) box27087_11_gram18 box27087_11_gram19
private theorem box27087_11_gram17_checked : box27087_11_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27087_11_gram17_run box27087_11_gram17_left_eq box27087_11_gram17_right_eq box27087_11_gram18_checked box27087_11_gram19_checked

private def box27087_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram16_right.bind (run row27087Orientation.signs 7 0x7091978171306072709180719740))).map Grid.toRows)
private def box27087_11_gram24_run0 : Option (Grid 12) := box27087_11_gram24_run0Rows.map Grid.ofRows
private theorem box27087_11_gram24_run0_eq : (box27087_11_gram16_right.bind (run row27087Orientation.signs 7 0x7091978171306072709180719740)) = box27087_11_gram24_run0 := by decide +kernel

private theorem box27087_11_gram24_run : box27087_11_gram16_right.bind (run row27087Orientation.signs 7 0x7091978171306072709180719740) = box27087_11_gram24_run0 :=
  box27087_11_gram24_run0_eq

private def box27087_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram24_run0 0 0 0 7 (154518965092745) false).map Grid.toRows)
private def box27087_11_gram24_left : Option (Grid 12) := box27087_11_gram24_leftRows.map Grid.ofRows
private theorem box27087_11_gram24_left_eq : splitChild? row27087Orientation.signs box27087_11_gram24_run0 0 0 0 7 (154518965092745) false = box27087_11_gram24_left := by decide +kernel

private def box27087_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_11_gram24_run0 0 0 0 7 (154518965092745) true).map Grid.toRows)
private def box27087_11_gram24_right : Option (Grid 12) := box27087_11_gram24_rightRows.map Grid.ofRows
private theorem box27087_11_gram24_right_eq : splitChild? row27087Orientation.signs box27087_11_gram24_run0 0 0 0 7 (154518965092745) true = box27087_11_gram24_right := by decide +kernel

private def box27087_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram24_left.bind (run row27087Orientation.signs 32 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a041504184a074a054a06320a1748043a0726052a5715341504184a074a054a0a270a140a25354a1a041a140a530a13054105087a17480a350a3a0729781734174307130))).map Grid.toRows)
private def box27087_11_gram25_run0 : Option (Grid 12) := box27087_11_gram25_run0Rows.map Grid.ofRows
private theorem box27087_11_gram25_run0_eq : (box27087_11_gram24_left.bind (run row27087Orientation.signs 32 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a041504184a074a054a06320a1748043a0726052a5715341504184a074a054a0a270a140a25354a1a041a140a530a13054105087a17480a350a3a0729781734174307130)) = box27087_11_gram25_run0 := by decide +kernel

private def box27087_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram25_run0.bind (run row27087Orientation.signs 32 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a0415041))).map Grid.toRows)
private def box27087_11_gram25_run32 : Option (Grid 12) := box27087_11_gram25_run32Rows.map Grid.ofRows
private theorem box27087_11_gram25_run32_eq : (box27087_11_gram25_run0.bind (run row27087Orientation.signs 32 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a0415041)) = box27087_11_gram25_run32 := by decide +kernel

private def box27087_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram25_run32.bind (run row27087Orientation.signs 31 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a174))).map Grid.toRows)
private def box27087_11_gram25_run64 : Option (Grid 12) := box27087_11_gram25_run64Rows.map Grid.ofRows
private theorem box27087_11_gram25_run64_eq : (box27087_11_gram25_run32.bind (run row27087Orientation.signs 31 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a174)) = box27087_11_gram25_run64 := by decide +kernel

private theorem box27087_11_gram25_run : box27087_11_gram24_left.bind (run row27087Orientation.signs 95 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a041504184a074a054a06320a1748043a0726052a5715341504184a074a054a0a270a140a25354a1a041a140a530a13054105087a17480a350a3a0729781734174307130) = box27087_11_gram25_run64 :=
  run_from_eq row27087Orientation.signs 32 63 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a041504184a074a054a06320a1748043a0726052a5715341504184a074a054a0a270a140a25354a1a041a140a530a13054105087a17480a350a3a0729781734174307130 box27087_11_gram25_run0_eq (run_from_eq row27087Orientation.signs 32 31 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a0415041 box27087_11_gram25_run32_eq (box27087_11_gram25_run64_eq))

def box27087_11_gram25 : Tree 12 := .close 95 0x706276a060a46072647176a0762060a460727691647161a88621218082708043867284a0827061a776538043a0725341a04184a0a2706350a1405410a17465a38043a571a3415341a041504184a074a054a06350a140a17465a38043a0726052a571a3415341a04184a074a0a2706350a1405410a17465a38043a041504184a074a054a06320a1748043a0726052a5715341504184a074a054a0a270a140a25354a1a041a140a530a13054105087a17480a350a3a0729781734174307130
private theorem box27087_11_gram25_checked : box27087_11_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27087_11_gram25_run (by decide +kernel)

private def box27087_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_11_gram24_right.bind (run row27087Orientation.signs 11 0x10a4a174a074a053a172a07250717041743171307410))).map Grid.toRows)
private def box27087_11_gram26_run0 : Option (Grid 12) := box27087_11_gram26_run0Rows.map Grid.ofRows
private theorem box27087_11_gram26_run0_eq : (box27087_11_gram24_right.bind (run row27087Orientation.signs 11 0x10a4a174a074a053a172a07250717041743171307410)) = box27087_11_gram26_run0 := by decide +kernel

private theorem box27087_11_gram26_run : box27087_11_gram24_right.bind (run row27087Orientation.signs 11 0x10a4a174a074a053a172a07250717041743171307410) = box27087_11_gram26_run0 :=
  box27087_11_gram26_run0_eq

def box27087_11_gram26 : Tree 12 := .close 11 0x10a4a174a074a053a172a07250717041743171307410
private theorem box27087_11_gram26_checked : box27087_11_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27087_11_gram26_run (by decide +kernel)

def box27087_11_gram24 : Tree 12 := .split 7 0x7091978171306072709180719740 0 7 (154518965092745) box27087_11_gram25 box27087_11_gram26
private theorem box27087_11_gram24_checked : box27087_11_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram24_run box27087_11_gram24_left_eq box27087_11_gram24_right_eq box27087_11_gram25_checked box27087_11_gram26_checked

def box27087_11_gram16 : Tree 12 := .split 13 0x213032109240213042103210213063753275a26585a3a5737043 0 7 (121892877756918) box27087_11_gram17 box27087_11_gram24
private theorem box27087_11_gram16_checked : box27087_11_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_11_gram16_run box27087_11_gram16_left_eq box27087_11_gram16_right_eq box27087_11_gram17_checked box27087_11_gram24_checked

def box27087_11_gram0 : Tree 12 := .split 8 0xa253321021505021a043615282719041 3 7 (115052523533644) box27087_11_gram1 box27087_11_gram16
private theorem box27087_11_gram0_checked : box27087_11_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_11_start = true :=
  Tree.checkToFrom_split_eq box27087_11_gram0_run box27087_11_gram0_left_eq box27087_11_gram0_right_eq box27087_11_gram1_checked box27087_11_gram16_checked

def box27087_11 : CoherenceTree 12 := .box box27087_11_gram0

theorem box27087_11_checked : box27087_11.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27087_11_gram0)
    box27087_11_start_eq box27087_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
