module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12132_12_start : Option (Grid 12) := box12132_12_startRows.map Grid.ofRows
private theorem box12132_12_start_eq : (some (angleStart row12132Pattern row12132Cuts (208221114021707, 208590549928640))) = box12132_12_start := by decide +kernel

private def box12132_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_start.bind (run row12132Orientation.signs 6 0x213032102130321051a4a194))).map Grid.toRows)
private def box12132_12_gram0_run0 : Option (Grid 12) := box12132_12_gram0_run0Rows.map Grid.ofRows
private theorem box12132_12_gram0_run0_eq : (box12132_12_start.bind (run row12132Orientation.signs 6 0x213032102130321051a4a194)) = box12132_12_gram0_run0 := by decide +kernel

private theorem box12132_12_gram0_run : box12132_12_start.bind (run row12132Orientation.signs 6 0x213032102130321051a4a194) = box12132_12_gram0_run0 :=
  box12132_12_gram0_run0_eq

private def box12132_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_run0 0 0 1 5 (21873770808357) false).map Grid.toRows)
private def box12132_12_gram0_left : Option (Grid 12) := box12132_12_gram0_leftRows.map Grid.ofRows
private theorem box12132_12_gram0_left_eq : splitChild? row12132Orientation.signs box12132_12_gram0_run0 0 0 1 5 (21873770808357) false = box12132_12_gram0_left := by decide +kernel

private def box12132_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_run0 0 0 1 5 (21873770808357) true).map Grid.toRows)
private def box12132_12_gram0_right : Option (Grid 12) := box12132_12_gram0_rightRows.map Grid.ofRows
private theorem box12132_12_gram0_right_eq : splitChild? row12132Orientation.signs box12132_12_gram0_run0 0 0 1 5 (21873770808357) true = box12132_12_gram0_right := by decide +kernel

private theorem box12132_12_gram1_run : box12132_12_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram0_left

private def box12132_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_left 0 0 1 5 (-71484618751784) false).map Grid.toRows)
private def box12132_12_gram1_left : Option (Grid 12) := box12132_12_gram1_leftRows.map Grid.ofRows
private theorem box12132_12_gram1_left_eq : splitChild? row12132Orientation.signs box12132_12_gram0_left 0 0 1 5 (-71484618751784) false = box12132_12_gram1_left := by decide +kernel

private def box12132_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_left 0 0 1 5 (-71484618751784) true).map Grid.toRows)
private def box12132_12_gram1_right : Option (Grid 12) := box12132_12_gram1_rightRows.map Grid.ofRows
private theorem box12132_12_gram1_right_eq : splitChild? row12132Orientation.signs box12132_12_gram0_left 0 0 1 5 (-71484618751784) true = box12132_12_gram1_right := by decide +kernel

private def box12132_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram1_left.bind (run row12132Orientation.signs 7 0x904140314310403175a1a2514051))).map Grid.toRows)
private def box12132_12_gram2_run0 : Option (Grid 12) := box12132_12_gram2_run0Rows.map Grid.ofRows
private theorem box12132_12_gram2_run0_eq : (box12132_12_gram1_left.bind (run row12132Orientation.signs 7 0x904140314310403175a1a2514051)) = box12132_12_gram2_run0 := by decide +kernel

private theorem box12132_12_gram2_run : box12132_12_gram1_left.bind (run row12132Orientation.signs 7 0x904140314310403175a1a2514051) = box12132_12_gram2_run0 :=
  box12132_12_gram2_run0_eq

private def box12132_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram2_run0 0 0 3 10 (-117589355706549) false).map Grid.toRows)
private def box12132_12_gram2_left : Option (Grid 12) := box12132_12_gram2_leftRows.map Grid.ofRows
private theorem box12132_12_gram2_left_eq : splitChild? row12132Orientation.signs box12132_12_gram2_run0 0 0 3 10 (-117589355706549) false = box12132_12_gram2_left := by decide +kernel

private def box12132_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram2_run0 0 0 3 10 (-117589355706549) true).map Grid.toRows)
private def box12132_12_gram2_right : Option (Grid 12) := box12132_12_gram2_rightRows.map Grid.ofRows
private theorem box12132_12_gram2_right_eq : splitChild? row12132Orientation.signs box12132_12_gram2_run0 0 0 3 10 (-117589355706549) true = box12132_12_gram2_right := by decide +kernel

private def box12132_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12132_12_gram3_run0 : Option (Grid 12) := box12132_12_gram3_run0Rows.map Grid.ofRows
private theorem box12132_12_gram3_run0_eq : (box12132_12_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310)) = box12132_12_gram3_run0 := by decide +kernel

private theorem box12132_12_gram3_run : box12132_12_gram2_left.bind (run row12132Orientation.signs 6 0x403143104031431040314310) = box12132_12_gram3_run0 :=
  box12132_12_gram3_run0_eq

private def box12132_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram3_run0 0 0 1 5 (-118163813531855) false).map Grid.toRows)
private def box12132_12_gram3_left : Option (Grid 12) := box12132_12_gram3_leftRows.map Grid.ofRows
private theorem box12132_12_gram3_left_eq : splitChild? row12132Orientation.signs box12132_12_gram3_run0 0 0 1 5 (-118163813531855) false = box12132_12_gram3_left := by decide +kernel

private def box12132_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram3_run0 0 0 1 5 (-118163813531855) true).map Grid.toRows)
private def box12132_12_gram3_right : Option (Grid 12) := box12132_12_gram3_rightRows.map Grid.ofRows
private theorem box12132_12_gram3_right_eq : splitChild? row12132Orientation.signs box12132_12_gram3_run0 0 0 1 5 (-118163813531855) true = box12132_12_gram3_right := by decide +kernel

private def box12132_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram3_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_12_gram4_run0 : Option (Grid 12) := box12132_12_gram4_run0Rows.map Grid.ofRows
private theorem box12132_12_gram4_run0_eq : (box12132_12_gram3_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_12_gram4_run0 := by decide +kernel

private theorem box12132_12_gram4_run : box12132_12_gram3_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_12_gram4_run0 :=
  box12132_12_gram4_run0_eq

def box12132_12_gram4 : Tree 12 := .close 1 0x5041
private theorem box12132_12_gram4_checked : box12132_12_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram4_run (by decide +kernel)

private def box12132_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051))).map Grid.toRows)
private def box12132_12_gram5_run0 : Option (Grid 12) := box12132_12_gram5_run0Rows.map Grid.ofRows
private theorem box12132_12_gram5_run0_eq : (box12132_12_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051)) = box12132_12_gram5_run0 := by decide +kernel

private theorem box12132_12_gram5_run : box12132_12_gram3_right.bind (run row12132Orientation.signs 2 0xa0514051) = box12132_12_gram5_run0 :=
  box12132_12_gram5_run0_eq

private def box12132_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram5_run0 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12132_12_gram5_left : Option (Grid 12) := box12132_12_gram5_leftRows.map Grid.ofRows
private theorem box12132_12_gram5_left_eq : splitChild? row12132Orientation.signs box12132_12_gram5_run0 0 0 3 10 (-163089952817595) false = box12132_12_gram5_left := by decide +kernel

private def box12132_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram5_run0 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12132_12_gram5_right : Option (Grid 12) := box12132_12_gram5_rightRows.map Grid.ofRows
private theorem box12132_12_gram5_right_eq : splitChild? row12132Orientation.signs box12132_12_gram5_run0 0 0 3 10 (-163089952817595) true = box12132_12_gram5_right := by decide +kernel

private def box12132_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram5_left.bind (run row12132Orientation.signs 2 0x304140a3))).map Grid.toRows)
private def box12132_12_gram6_run0 : Option (Grid 12) := box12132_12_gram6_run0Rows.map Grid.ofRows
private theorem box12132_12_gram6_run0_eq : (box12132_12_gram5_left.bind (run row12132Orientation.signs 2 0x304140a3)) = box12132_12_gram6_run0 := by decide +kernel

private theorem box12132_12_gram6_run : box12132_12_gram5_left.bind (run row12132Orientation.signs 2 0x304140a3) = box12132_12_gram6_run0 :=
  box12132_12_gram6_run0_eq

def box12132_12_gram6 : Tree 12 := .close 2 0x304140a3
private theorem box12132_12_gram6_checked : box12132_12_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram6_run (by decide +kernel)

private def box12132_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram5_right.bind (run row12132Orientation.signs 32 0x91a4a09393a0a15093a790a3a093975193a091a4a1509054a09393a0541093a790549751504140315410431091a4a154a0435041403154104310504140314310))).map Grid.toRows)
private def box12132_12_gram7_run0 : Option (Grid 12) := box12132_12_gram7_run0Rows.map Grid.ofRows
private theorem box12132_12_gram7_run0_eq : (box12132_12_gram5_right.bind (run row12132Orientation.signs 32 0x91a4a09393a0a15093a790a3a093975193a091a4a1509054a09393a0541093a790549751504140315410431091a4a154a0435041403154104310504140314310)) = box12132_12_gram7_run0 := by decide +kernel

private theorem box12132_12_gram7_run : box12132_12_gram5_right.bind (run row12132Orientation.signs 32 0x91a4a09393a0a15093a790a3a093975193a091a4a1509054a09393a0541093a790549751504140315410431091a4a154a0435041403154104310504140314310) = box12132_12_gram7_run0 :=
  box12132_12_gram7_run0_eq

private def box12132_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram7_run0 0 0 1 10 (61439369374510) false).map Grid.toRows)
private def box12132_12_gram7_left : Option (Grid 12) := box12132_12_gram7_leftRows.map Grid.ofRows
private theorem box12132_12_gram7_left_eq : splitChild? row12132Orientation.signs box12132_12_gram7_run0 0 0 1 10 (61439369374510) false = box12132_12_gram7_left := by decide +kernel

private def box12132_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram7_run0 0 0 1 10 (61439369374510) true).map Grid.toRows)
private def box12132_12_gram7_right : Option (Grid 12) := box12132_12_gram7_rightRows.map Grid.ofRows
private theorem box12132_12_gram7_right_eq : splitChild? row12132Orientation.signs box12132_12_gram7_run0 0 0 1 10 (61439369374510) true = box12132_12_gram7_right := by decide +kernel

private def box12132_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram7_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a171a991a791a4975475a1))).map Grid.toRows)
private def box12132_12_gram8_run0 : Option (Grid 12) := box12132_12_gram8_run0Rows.map Grid.ofRows
private theorem box12132_12_gram8_run0_eq : (box12132_12_gram7_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a171a991a791a4975475a1)) = box12132_12_gram8_run0 := by decide +kernel

private theorem box12132_12_gram8_run : box12132_12_gram7_left.bind (run row12132Orientation.signs 9 0xa19791a4a19497a171a991a791a4975475a1) = box12132_12_gram8_run0 :=
  box12132_12_gram8_run0_eq

def box12132_12_gram8 : Tree 12 := .close 9 0xa19791a4a19497a171a991a791a4975475a1
private theorem box12132_12_gram8_checked : box12132_12_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram8_run (by decide +kernel)

private def box12132_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150))).map Grid.toRows)
private def box12132_12_gram9_run0 : Option (Grid 12) := box12132_12_gram9_run0Rows.map Grid.ofRows
private theorem box12132_12_gram9_run0_eq : (box12132_12_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150)) = box12132_12_gram9_run0 := by decide +kernel

private theorem box12132_12_gram9_run : box12132_12_gram7_right.bind (run row12132Orientation.signs 11 0x30a993a790a4a09490a340a19751a051405151a0a150) = box12132_12_gram9_run0 :=
  box12132_12_gram9_run0_eq

def box12132_12_gram9 : Tree 12 := .close 11 0x30a993a790a4a09490a340a19751a051405151a0a150
private theorem box12132_12_gram9_checked : box12132_12_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram9_run (by decide +kernel)

def box12132_12_gram7 : Tree 12 := .split 32 0x91a4a09393a0a15093a790a3a093975193a091a4a1509054a09393a0541093a790549751504140315410431091a4a154a0435041403154104310504140314310 1 10 (61439369374510) box12132_12_gram8 box12132_12_gram9
private theorem box12132_12_gram7_checked : box12132_12_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram7_run box12132_12_gram7_left_eq box12132_12_gram7_right_eq box12132_12_gram8_checked box12132_12_gram9_checked

def box12132_12_gram5 : Tree 12 := .split 2 0xa0514051 3 10 (-163089952817595) box12132_12_gram6 box12132_12_gram7
private theorem box12132_12_gram5_checked : box12132_12_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram5_run box12132_12_gram5_left_eq box12132_12_gram5_right_eq box12132_12_gram6_checked box12132_12_gram7_checked

def box12132_12_gram3 : Tree 12 := .split 6 0x403143104031431040314310 1 5 (-118163813531855) box12132_12_gram4 box12132_12_gram5
private theorem box12132_12_gram3_checked : box12132_12_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram3_run box12132_12_gram3_left_eq box12132_12_gram3_right_eq box12132_12_gram4_checked box12132_12_gram5_checked

private def box12132_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12132_12_gram10_run0 : Option (Grid 12) := box12132_12_gram10_run0Rows.map Grid.ofRows
private theorem box12132_12_gram10_run0_eq : (box12132_12_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310)) = box12132_12_gram10_run0 := by decide +kernel

private theorem box12132_12_gram10_run : box12132_12_gram2_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310) = box12132_12_gram10_run0 :=
  box12132_12_gram10_run0_eq

private def box12132_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram10_run0 0 0 1 5 (-118163813531855) false).map Grid.toRows)
private def box12132_12_gram10_left : Option (Grid 12) := box12132_12_gram10_leftRows.map Grid.ofRows
private theorem box12132_12_gram10_left_eq : splitChild? row12132Orientation.signs box12132_12_gram10_run0 0 0 1 5 (-118163813531855) false = box12132_12_gram10_left := by decide +kernel

private def box12132_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram10_run0 0 0 1 5 (-118163813531855) true).map Grid.toRows)
private def box12132_12_gram10_right : Option (Grid 12) := box12132_12_gram10_rightRows.map Grid.ofRows
private theorem box12132_12_gram10_right_eq : splitChild? row12132Orientation.signs box12132_12_gram10_run0 0 0 1 5 (-118163813531855) true = box12132_12_gram10_right := by decide +kernel

private def box12132_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram10_left.bind (run row12132Orientation.signs 1 0x5041))).map Grid.toRows)
private def box12132_12_gram11_run0 : Option (Grid 12) := box12132_12_gram11_run0Rows.map Grid.ofRows
private theorem box12132_12_gram11_run0_eq : (box12132_12_gram10_left.bind (run row12132Orientation.signs 1 0x5041)) = box12132_12_gram11_run0 := by decide +kernel

private theorem box12132_12_gram11_run : box12132_12_gram10_left.bind (run row12132Orientation.signs 1 0x5041) = box12132_12_gram11_run0 :=
  box12132_12_gram11_run0_eq

def box12132_12_gram11 : Tree 12 := .close 1 0x5041
private theorem box12132_12_gram11_checked : box12132_12_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram11_run (by decide +kernel)

private def box12132_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram10_right.bind (run row12132Orientation.signs 10 0x2150504140314310403143104031431042514051))).map Grid.toRows)
private def box12132_12_gram12_run0 : Option (Grid 12) := box12132_12_gram12_run0Rows.map Grid.ofRows
private theorem box12132_12_gram12_run0_eq : (box12132_12_gram10_right.bind (run row12132Orientation.signs 10 0x2150504140314310403143104031431042514051)) = box12132_12_gram12_run0 := by decide +kernel

private theorem box12132_12_gram12_run : box12132_12_gram10_right.bind (run row12132Orientation.signs 10 0x2150504140314310403143104031431042514051) = box12132_12_gram12_run0 :=
  box12132_12_gram12_run0_eq

private def box12132_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram12_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12132_12_gram12_left : Option (Grid 12) := box12132_12_gram12_leftRows.map Grid.ofRows
private theorem box12132_12_gram12_left_eq : splitChild? row12132Orientation.signs box12132_12_gram12_run0 0 0 3 10 (-72088758595504) false = box12132_12_gram12_left := by decide +kernel

private def box12132_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram12_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12132_12_gram12_right : Option (Grid 12) := box12132_12_gram12_rightRows.map Grid.ofRows
private theorem box12132_12_gram12_right_eq : splitChild? row12132Orientation.signs box12132_12_gram12_run0 0 0 3 10 (-72088758595504) true = box12132_12_gram12_right := by decide +kernel

private def box12132_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410))).map Grid.toRows)
private def box12132_12_gram13_run0 : Option (Grid 12) := box12132_12_gram13_run0Rows.map Grid.ofRows
private theorem box12132_12_gram13_run0_eq : (box12132_12_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410)) = box12132_12_gram13_run0 := by decide +kernel

private theorem box12132_12_gram13_run : box12132_12_gram12_left.bind (run row12132Orientation.signs 6 0x93a7975191a4a15490545410) = box12132_12_gram13_run0 :=
  box12132_12_gram13_run0_eq

private def box12132_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram13_run0 0 0 1 10 (69415437040751) false).map Grid.toRows)
private def box12132_12_gram13_left : Option (Grid 12) := box12132_12_gram13_leftRows.map Grid.ofRows
private theorem box12132_12_gram13_left_eq : splitChild? row12132Orientation.signs box12132_12_gram13_run0 0 0 1 10 (69415437040751) false = box12132_12_gram13_left := by decide +kernel

private def box12132_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram13_run0 0 0 1 10 (69415437040751) true).map Grid.toRows)
private def box12132_12_gram13_right : Option (Grid 12) := box12132_12_gram13_rightRows.map Grid.ofRows
private theorem box12132_12_gram13_right_eq : splitChild? row12132Orientation.signs box12132_12_gram13_run0 0 0 1 10 (69415437040751) true = box12132_12_gram13_right := by decide +kernel

private def box12132_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram13_left.bind (run row12132Orientation.signs 8 0x71a991a791a4a19497a191a7975191a4))).map Grid.toRows)
private def box12132_12_gram14_run0 : Option (Grid 12) := box12132_12_gram14_run0Rows.map Grid.ofRows
private theorem box12132_12_gram14_run0_eq : (box12132_12_gram13_left.bind (run row12132Orientation.signs 8 0x71a991a791a4a19497a191a7975191a4)) = box12132_12_gram14_run0 := by decide +kernel

private theorem box12132_12_gram14_run : box12132_12_gram13_left.bind (run row12132Orientation.signs 8 0x71a991a791a4a19497a191a7975191a4) = box12132_12_gram14_run0 :=
  box12132_12_gram14_run0_eq

def box12132_12_gram14 : Tree 12 := .close 8 0x71a991a791a4a19497a191a7975191a4
private theorem box12132_12_gram14_checked : box12132_12_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram14_run (by decide +kernel)

private def box12132_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051))).map Grid.toRows)
private def box12132_12_gram15_run0 : Option (Grid 12) := box12132_12_gram15_run0Rows.map Grid.ofRows
private theorem box12132_12_gram15_run0_eq : (box12132_12_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051)) = box12132_12_gram15_run0 := by decide +kernel

private theorem box12132_12_gram15_run : box12132_12_gram13_right.bind (run row12132Orientation.signs 5 0xa930931091a490a3a051) = box12132_12_gram15_run0 :=
  box12132_12_gram15_run0_eq

def box12132_12_gram15 : Tree 12 := .close 5 0xa930931091a490a3a051
private theorem box12132_12_gram15_checked : box12132_12_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram15_run (by decide +kernel)

def box12132_12_gram13 : Tree 12 := .split 6 0x93a7975191a4a15490545410 1 10 (69415437040751) box12132_12_gram14 box12132_12_gram15
private theorem box12132_12_gram13_checked : box12132_12_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram13_run box12132_12_gram13_left_eq box12132_12_gram13_right_eq box12132_12_gram14_checked box12132_12_gram15_checked

private def box12132_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram12_right.bind (run row12132Orientation.signs 32 0x32a4a274327472a342a3a273a243724342713241214072a3a243427132404310421072a3a243724342714031215032404310421072a3a24372434271504140312150431072a3724350414031324043104210))).map Grid.toRows)
private def box12132_12_gram16_run0 : Option (Grid 12) := box12132_12_gram16_run0Rows.map Grid.ofRows
private theorem box12132_12_gram16_run0_eq : (box12132_12_gram12_right.bind (run row12132Orientation.signs 32 0x32a4a274327472a342a3a273a243724342713241214072a3a243427132404310421072a3a243724342714031215032404310421072a3a24372434271504140312150431072a3724350414031324043104210)) = box12132_12_gram16_run0 := by decide +kernel

private def box12132_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram16_run0.bind (run row12132Orientation.signs 9 0x32a4a274327472a342a3a273a24372434271))).map Grid.toRows)
private def box12132_12_gram16_run32 : Option (Grid 12) := box12132_12_gram16_run32Rows.map Grid.ofRows
private theorem box12132_12_gram16_run32_eq : (box12132_12_gram16_run0.bind (run row12132Orientation.signs 9 0x32a4a274327472a342a3a273a24372434271)) = box12132_12_gram16_run32 := by decide +kernel

private theorem box12132_12_gram16_run : box12132_12_gram12_right.bind (run row12132Orientation.signs 41 0x32a4a274327472a342a3a273a243724342713241214072a3a243427132404310421072a3a243724342714031215032404310421072a3a24372434271504140312150431072a3724350414031324043104210) = box12132_12_gram16_run32 :=
  run_from_eq row12132Orientation.signs 32 9 0x32a4a274327472a342a3a273a243724342713241214072a3a243427132404310421072a3a243724342714031215032404310421072a3a24372434271504140312150431072a3724350414031324043104210 box12132_12_gram16_run0_eq (box12132_12_gram16_run32_eq)

def box12132_12_gram16 : Tree 12 := .close 41 0x32a4a274327472a342a3a273a243724342713241214072a3a243427132404310421072a3a243724342714031215032404310421072a3a24372434271504140312150431072a3724350414031324043104210
private theorem box12132_12_gram16_checked : box12132_12_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram16_run (by decide +kernel)

def box12132_12_gram12 : Tree 12 := .split 10 0x2150504140314310403143104031431042514051 3 10 (-72088758595504) box12132_12_gram13 box12132_12_gram16
private theorem box12132_12_gram12_checked : box12132_12_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram12_run box12132_12_gram12_left_eq box12132_12_gram12_right_eq box12132_12_gram13_checked box12132_12_gram16_checked

def box12132_12_gram10 : Tree 12 := .split 6 0x403143104031431040314310 1 5 (-118163813531855) box12132_12_gram11 box12132_12_gram12
private theorem box12132_12_gram10_checked : box12132_12_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram10_run box12132_12_gram10_left_eq box12132_12_gram10_right_eq box12132_12_gram11_checked box12132_12_gram12_checked

def box12132_12_gram2 : Tree 12 := .split 7 0x904140314310403175a1a2514051 3 10 (-117589355706549) box12132_12_gram3 box12132_12_gram10
private theorem box12132_12_gram2_checked : box12132_12_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram2_run box12132_12_gram2_left_eq box12132_12_gram2_right_eq box12132_12_gram3_checked box12132_12_gram10_checked

private theorem box12132_12_gram17_run : box12132_12_gram1_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram1_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram1_right

private def box12132_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram1_right 0 0 3 10 (-117589355706549) false).map Grid.toRows)
private def box12132_12_gram17_left : Option (Grid 12) := box12132_12_gram17_leftRows.map Grid.ofRows
private theorem box12132_12_gram17_left_eq : splitChild? row12132Orientation.signs box12132_12_gram1_right 0 0 3 10 (-117589355706549) false = box12132_12_gram17_left := by decide +kernel

private def box12132_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram1_right 0 0 3 10 (-117589355706549) true).map Grid.toRows)
private def box12132_12_gram17_right : Option (Grid 12) := box12132_12_gram17_rightRows.map Grid.ofRows
private theorem box12132_12_gram17_right_eq : splitChild? row12132Orientation.signs box12132_12_gram1_right 0 0 3 10 (-117589355706549) true = box12132_12_gram17_right := by decide +kernel

private def box12132_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173))).map Grid.toRows)
private def box12132_12_gram18_run0 : Option (Grid 12) := box12132_12_gram18_run0Rows.map Grid.ofRows
private theorem box12132_12_gram18_run0_eq : (box12132_12_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173)) = box12132_12_gram18_run0 := by decide +kernel

private theorem box12132_12_gram18_run : box12132_12_gram17_left.bind (run row12132Orientation.signs 3 0x975191a4a173) = box12132_12_gram18_run0 :=
  box12132_12_gram18_run0_eq

private def box12132_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram18_run0 0 0 1 10 (80793210526571) false).map Grid.toRows)
private def box12132_12_gram18_left : Option (Grid 12) := box12132_12_gram18_leftRows.map Grid.ofRows
private theorem box12132_12_gram18_left_eq : splitChild? row12132Orientation.signs box12132_12_gram18_run0 0 0 1 10 (80793210526571) false = box12132_12_gram18_left := by decide +kernel

private def box12132_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram18_run0 0 0 1 10 (80793210526571) true).map Grid.toRows)
private def box12132_12_gram18_right : Option (Grid 12) := box12132_12_gram18_rightRows.map Grid.ofRows
private theorem box12132_12_gram18_right_eq : splitChild? row12132Orientation.signs box12132_12_gram18_run0 0 0 1 10 (80793210526571) true = box12132_12_gram18_right := by decide +kernel

private def box12132_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram18_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_12_gram19_run0 : Option (Grid 12) := box12132_12_gram19_run0Rows.map Grid.ofRows
private theorem box12132_12_gram19_run0_eq : (box12132_12_gram18_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_12_gram19_run0 := by decide +kernel

private theorem box12132_12_gram19_run : box12132_12_gram18_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_12_gram19_run0 :=
  box12132_12_gram19_run0_eq

private def box12132_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram19_run0 0 0 1 5 (-24805423971714) false).map Grid.toRows)
private def box12132_12_gram19_left : Option (Grid 12) := box12132_12_gram19_leftRows.map Grid.ofRows
private theorem box12132_12_gram19_left_eq : splitChild? row12132Orientation.signs box12132_12_gram19_run0 0 0 1 5 (-24805423971714) false = box12132_12_gram19_left := by decide +kernel

private def box12132_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram19_run0 0 0 1 5 (-24805423971714) true).map Grid.toRows)
private def box12132_12_gram19_right : Option (Grid 12) := box12132_12_gram19_rightRows.map Grid.ofRows
private theorem box12132_12_gram19_right_eq : splitChild? row12132Orientation.signs box12132_12_gram19_run0 0 0 1 5 (-24805423971714) true = box12132_12_gram19_right := by decide +kernel

private def box12132_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram19_left.bind (run row12132Orientation.signs 11 0x519791a4a19497a175a171a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_12_gram20_run0 : Option (Grid 12) := box12132_12_gram20_run0Rows.map Grid.ofRows
private theorem box12132_12_gram20_run0_eq : (box12132_12_gram19_left.bind (run row12132Orientation.signs 11 0x519791a4a19497a175a171a991a791a4a19491a79751)) = box12132_12_gram20_run0 := by decide +kernel

private theorem box12132_12_gram20_run : box12132_12_gram19_left.bind (run row12132Orientation.signs 11 0x519791a4a19497a175a171a991a791a4a19491a79751) = box12132_12_gram20_run0 :=
  box12132_12_gram20_run0_eq

def box12132_12_gram20 : Tree 12 := .close 11 0x519791a4a19497a175a171a991a791a4a19491a79751
private theorem box12132_12_gram20_checked : box12132_12_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram20_run (by decide +kernel)

private def box12132_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram19_right.bind (run row12132Orientation.signs 9 0xa971975171a991a791a4a19491a775a19751))).map Grid.toRows)
private def box12132_12_gram21_run0 : Option (Grid 12) := box12132_12_gram21_run0Rows.map Grid.ofRows
private theorem box12132_12_gram21_run0_eq : (box12132_12_gram19_right.bind (run row12132Orientation.signs 9 0xa971975171a991a791a4a19491a775a19751)) = box12132_12_gram21_run0 := by decide +kernel

private theorem box12132_12_gram21_run : box12132_12_gram19_right.bind (run row12132Orientation.signs 9 0xa971975171a991a791a4a19491a775a19751) = box12132_12_gram21_run0 :=
  box12132_12_gram21_run0_eq

def box12132_12_gram21 : Tree 12 := .close 9 0xa971975171a991a791a4a19491a775a19751
private theorem box12132_12_gram21_checked : box12132_12_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram21_run (by decide +kernel)

def box12132_12_gram19 : Tree 12 := .split 1 0x91a4 1 5 (-24805423971714) box12132_12_gram20 box12132_12_gram21
private theorem box12132_12_gram19_checked : box12132_12_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram19_run box12132_12_gram19_left_eq box12132_12_gram19_right_eq box12132_12_gram20_checked box12132_12_gram21_checked

private def box12132_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371))).map Grid.toRows)
private def box12132_12_gram22_run0 : Option (Grid 12) := box12132_12_gram22_run0Rows.map Grid.ofRows
private theorem box12132_12_gram22_run0_eq : (box12132_12_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371)) = box12132_12_gram22_run0 := by decide +kernel

private theorem box12132_12_gram22_run : box12132_12_gram18_right.bind (run row12132Orientation.signs 7 0x93a793a1a391975193a791a4a371) = box12132_12_gram22_run0 :=
  box12132_12_gram22_run0_eq

def box12132_12_gram22 : Tree 12 := .close 7 0x93a793a1a391975193a791a4a371
private theorem box12132_12_gram22_checked : box12132_12_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram22_run (by decide +kernel)

def box12132_12_gram18 : Tree 12 := .split 3 0x975191a4a173 1 10 (80793210526571) box12132_12_gram19 box12132_12_gram22
private theorem box12132_12_gram18_checked : box12132_12_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram18_run box12132_12_gram18_left_eq box12132_12_gram18_right_eq box12132_12_gram19_checked box12132_12_gram22_checked

private theorem box12132_12_gram23_run : box12132_12_gram17_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram17_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram17_right

private def box12132_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram17_right 0 0 1 10 (90506107577443) false).map Grid.toRows)
private def box12132_12_gram23_left : Option (Grid 12) := box12132_12_gram23_leftRows.map Grid.ofRows
private theorem box12132_12_gram23_left_eq : splitChild? row12132Orientation.signs box12132_12_gram17_right 0 0 1 10 (90506107577443) false = box12132_12_gram23_left := by decide +kernel

private def box12132_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram17_right 0 0 1 10 (90506107577443) true).map Grid.toRows)
private def box12132_12_gram23_right : Option (Grid 12) := box12132_12_gram23_rightRows.map Grid.ofRows
private theorem box12132_12_gram23_right_eq : splitChild? row12132Orientation.signs box12132_12_gram17_right 0 0 1 10 (90506107577443) true = box12132_12_gram23_right := by decide +kernel

private def box12132_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram23_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_12_gram24_run0 : Option (Grid 12) := box12132_12_gram24_run0Rows.map Grid.ofRows
private theorem box12132_12_gram24_run0_eq : (box12132_12_gram23_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_12_gram24_run0 := by decide +kernel

private theorem box12132_12_gram24_run : box12132_12_gram23_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_12_gram24_run0 :=
  box12132_12_gram24_run0_eq

private def box12132_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram24_run0 0 0 1 5 (-24805423971714) false).map Grid.toRows)
private def box12132_12_gram24_left : Option (Grid 12) := box12132_12_gram24_leftRows.map Grid.ofRows
private theorem box12132_12_gram24_left_eq : splitChild? row12132Orientation.signs box12132_12_gram24_run0 0 0 1 5 (-24805423971714) false = box12132_12_gram24_left := by decide +kernel

private def box12132_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram24_run0 0 0 1 5 (-24805423971714) true).map Grid.toRows)
private def box12132_12_gram24_right : Option (Grid 12) := box12132_12_gram24_rightRows.map Grid.ofRows
private theorem box12132_12_gram24_right_eq : splitChild? row12132Orientation.signs box12132_12_gram24_run0 0 0 1 5 (-24805423971714) true = box12132_12_gram24_right := by decide +kernel

private def box12132_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram24_left.bind (run row12132Orientation.signs 4 0x40319751a0514051))).map Grid.toRows)
private def box12132_12_gram25_run0 : Option (Grid 12) := box12132_12_gram25_run0Rows.map Grid.ofRows
private theorem box12132_12_gram25_run0_eq : (box12132_12_gram24_left.bind (run row12132Orientation.signs 4 0x40319751a0514051)) = box12132_12_gram25_run0 := by decide +kernel

private theorem box12132_12_gram25_run : box12132_12_gram24_left.bind (run row12132Orientation.signs 4 0x40319751a0514051) = box12132_12_gram25_run0 :=
  box12132_12_gram25_run0_eq

private def box12132_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram25_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12132_12_gram25_left : Option (Grid 12) := box12132_12_gram25_leftRows.map Grid.ofRows
private theorem box12132_12_gram25_left_eq : splitChild? row12132Orientation.signs box12132_12_gram25_run0 0 0 3 10 (-72088758595504) false = box12132_12_gram25_left := by decide +kernel

private def box12132_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram25_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12132_12_gram25_right : Option (Grid 12) := box12132_12_gram25_rightRows.map Grid.ofRows
private theorem box12132_12_gram25_right_eq : splitChild? row12132Orientation.signs box12132_12_gram25_run0 0 0 3 10 (-72088758595504) true = box12132_12_gram25_right := by decide +kernel

private theorem box12132_12_gram26_run : box12132_12_gram25_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram25_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram25_left

private def box12132_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram25_left 0 0 1 10 (58547134530950) false).map Grid.toRows)
private def box12132_12_gram26_left : Option (Grid 12) := box12132_12_gram26_leftRows.map Grid.ofRows
private theorem box12132_12_gram26_left_eq : splitChild? row12132Orientation.signs box12132_12_gram25_left 0 0 1 10 (58547134530950) false = box12132_12_gram26_left := by decide +kernel

private def box12132_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram25_left 0 0 1 10 (58547134530950) true).map Grid.toRows)
private def box12132_12_gram26_right : Option (Grid 12) := box12132_12_gram26_rightRows.map Grid.ofRows
private theorem box12132_12_gram26_right_eq : splitChild? row12132Orientation.signs box12132_12_gram25_left 0 0 1 10 (58547134530950) true = box12132_12_gram26_right := by decide +kernel

private def box12132_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram26_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031))).map Grid.toRows)
private def box12132_12_gram27_run0 : Option (Grid 12) := box12132_12_gram27_run0Rows.map Grid.ofRows
private theorem box12132_12_gram27_run0_eq : (box12132_12_gram26_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031)) = box12132_12_gram27_run0 := by decide +kernel

private theorem box12132_12_gram27_run : box12132_12_gram26_left.bind (run row12132Orientation.signs 8 0x7041703171a991a791a470a140a1a031) = box12132_12_gram27_run0 :=
  box12132_12_gram27_run0_eq

def box12132_12_gram27 : Tree 12 := .close 8 0x7041703171a991a791a470a140a1a031
private theorem box12132_12_gram27_checked : box12132_12_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram27_run (by decide +kernel)

private def box12132_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram26_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1))).map Grid.toRows)
private def box12132_12_gram28_run0 : Option (Grid 12) := box12132_12_gram28_run0Rows.map Grid.ofRows
private theorem box12132_12_gram28_run0_eq : (box12132_12_gram26_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1)) = box12132_12_gram28_run0 := by decide +kernel

private theorem box12132_12_gram28_run : box12132_12_gram26_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1) = box12132_12_gram28_run0 :=
  box12132_12_gram28_run0_eq

def box12132_12_gram28 : Tree 12 := .close 8 0xa971975171a991a791a4975475a154a1
private theorem box12132_12_gram28_checked : box12132_12_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram28_run (by decide +kernel)

def box12132_12_gram26 : Tree 12 := .split 0 0x0 1 10 (58547134530950) box12132_12_gram27 box12132_12_gram28
private theorem box12132_12_gram26_checked : box12132_12_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram26_run box12132_12_gram26_left_eq box12132_12_gram26_right_eq box12132_12_gram27_checked box12132_12_gram28_checked

private def box12132_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram25_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box12132_12_gram29_run0 : Option (Grid 12) := box12132_12_gram29_run0Rows.map Grid.ofRows
private theorem box12132_12_gram29_run0_eq : (box12132_12_gram25_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310)) = box12132_12_gram29_run0 := by decide +kernel

private theorem box12132_12_gram29_run : box12132_12_gram25_right.bind (run row12132Orientation.signs 6 0x403143104031431040314310) = box12132_12_gram29_run0 :=
  box12132_12_gram29_run0_eq

private def box12132_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram29_run0 0 0 1 10 (58547134530950) false).map Grid.toRows)
private def box12132_12_gram29_left : Option (Grid 12) := box12132_12_gram29_leftRows.map Grid.ofRows
private theorem box12132_12_gram29_left_eq : splitChild? row12132Orientation.signs box12132_12_gram29_run0 0 0 1 10 (58547134530950) false = box12132_12_gram29_left := by decide +kernel

private def box12132_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram29_run0 0 0 1 10 (58547134530950) true).map Grid.toRows)
private def box12132_12_gram29_right : Option (Grid 12) := box12132_12_gram29_rightRows.map Grid.ofRows
private theorem box12132_12_gram29_right_eq : splitChild? row12132Orientation.signs box12132_12_gram29_run0 0 0 1 10 (58547134530950) true = box12132_12_gram29_right := by decide +kernel

private def box12132_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram29_left.bind (run row12132Orientation.signs 7 0x10a991a790a497a140a1a041a031))).map Grid.toRows)
private def box12132_12_gram30_run0 : Option (Grid 12) := box12132_12_gram30_run0Rows.map Grid.ofRows
private theorem box12132_12_gram30_run0_eq : (box12132_12_gram29_left.bind (run row12132Orientation.signs 7 0x10a991a790a497a140a1a041a031)) = box12132_12_gram30_run0 := by decide +kernel

private theorem box12132_12_gram30_run : box12132_12_gram29_left.bind (run row12132Orientation.signs 7 0x10a991a790a497a140a1a041a031) = box12132_12_gram30_run0 :=
  box12132_12_gram30_run0_eq

def box12132_12_gram30 : Tree 12 := .close 7 0x10a991a790a497a140a1a041a031
private theorem box12132_12_gram30_checked : box12132_12_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram30_run (by decide +kernel)

private def box12132_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram29_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1))).map Grid.toRows)
private def box12132_12_gram31_run0 : Option (Grid 12) := box12132_12_gram31_run0Rows.map Grid.ofRows
private theorem box12132_12_gram31_run0_eq : (box12132_12_gram29_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1)) = box12132_12_gram31_run0 := by decide +kernel

private theorem box12132_12_gram31_run : box12132_12_gram29_right.bind (run row12132Orientation.signs 8 0xa971975171a991a791a4975475a154a1) = box12132_12_gram31_run0 :=
  box12132_12_gram31_run0_eq

def box12132_12_gram31 : Tree 12 := .close 8 0xa971975171a991a791a4975475a154a1
private theorem box12132_12_gram31_checked : box12132_12_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram31_run (by decide +kernel)

def box12132_12_gram29 : Tree 12 := .split 6 0x403143104031431040314310 1 10 (58547134530950) box12132_12_gram30 box12132_12_gram31
private theorem box12132_12_gram29_checked : box12132_12_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram29_run box12132_12_gram29_left_eq box12132_12_gram29_right_eq box12132_12_gram30_checked box12132_12_gram31_checked

def box12132_12_gram25 : Tree 12 := .split 4 0x40319751a0514051 3 10 (-72088758595504) box12132_12_gram26 box12132_12_gram29
private theorem box12132_12_gram25_checked : box12132_12_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram25_run box12132_12_gram25_left_eq box12132_12_gram25_right_eq box12132_12_gram26_checked box12132_12_gram29_checked

private def box12132_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram24_right.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_12_gram32_run0 : Option (Grid 12) := box12132_12_gram32_run0Rows.map Grid.ofRows
private theorem box12132_12_gram32_run0_eq : (box12132_12_gram24_right.bind (run row12132Orientation.signs 1 0x9751)) = box12132_12_gram32_run0 := by decide +kernel

private theorem box12132_12_gram32_run : box12132_12_gram24_right.bind (run row12132Orientation.signs 1 0x9751) = box12132_12_gram32_run0 :=
  box12132_12_gram32_run0_eq

private def box12132_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12132_12_gram32_left : Option (Grid 12) := box12132_12_gram32_leftRows.map Grid.ofRows
private theorem box12132_12_gram32_left_eq : splitChild? row12132Orientation.signs box12132_12_gram32_run0 0 0 3 10 (-72088758595504) false = box12132_12_gram32_left := by decide +kernel

private def box12132_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12132_12_gram32_right : Option (Grid 12) := box12132_12_gram32_rightRows.map Grid.ofRows
private theorem box12132_12_gram32_right_eq : splitChild? row12132Orientation.signs box12132_12_gram32_run0 0 0 3 10 (-72088758595504) true = box12132_12_gram32_right := by decide +kernel

private theorem box12132_12_gram33_run : box12132_12_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram32_left

private def box12132_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_left 0 0 1 10 (58547134530950) false).map Grid.toRows)
private def box12132_12_gram33_left : Option (Grid 12) := box12132_12_gram33_leftRows.map Grid.ofRows
private theorem box12132_12_gram33_left_eq : splitChild? row12132Orientation.signs box12132_12_gram32_left 0 0 1 10 (58547134530950) false = box12132_12_gram33_left := by decide +kernel

private def box12132_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_left 0 0 1 10 (58547134530950) true).map Grid.toRows)
private def box12132_12_gram33_right : Option (Grid 12) := box12132_12_gram33_rightRows.map Grid.ofRows
private theorem box12132_12_gram33_right_eq : splitChild? row12132Orientation.signs box12132_12_gram32_left 0 0 1 10 (58547134530950) true = box12132_12_gram33_right := by decide +kernel

private def box12132_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram33_left.bind (run row12132Orientation.signs 4 0xa37171a991a791a4))).map Grid.toRows)
private def box12132_12_gram34_run0 : Option (Grid 12) := box12132_12_gram34_run0Rows.map Grid.ofRows
private theorem box12132_12_gram34_run0_eq : (box12132_12_gram33_left.bind (run row12132Orientation.signs 4 0xa37171a991a791a4)) = box12132_12_gram34_run0 := by decide +kernel

private theorem box12132_12_gram34_run : box12132_12_gram33_left.bind (run row12132Orientation.signs 4 0xa37171a991a791a4) = box12132_12_gram34_run0 :=
  box12132_12_gram34_run0_eq

def box12132_12_gram34 : Tree 12 := .close 4 0xa37171a991a791a4
private theorem box12132_12_gram34_checked : box12132_12_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram34_run (by decide +kernel)

private def box12132_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram33_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1))).map Grid.toRows)
private def box12132_12_gram35_run0 : Option (Grid 12) := box12132_12_gram35_run0Rows.map Grid.ofRows
private theorem box12132_12_gram35_run0_eq : (box12132_12_gram33_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1)) = box12132_12_gram35_run0 := by decide +kernel

private theorem box12132_12_gram35_run : box12132_12_gram33_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1) = box12132_12_gram35_run0 :=
  box12132_12_gram35_run0_eq

def box12132_12_gram35 : Tree 12 := .close 5 0x917575a491a475a154a1
private theorem box12132_12_gram35_checked : box12132_12_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram35_run (by decide +kernel)

def box12132_12_gram33 : Tree 12 := .split 0 0x0 1 10 (58547134530950) box12132_12_gram34 box12132_12_gram35
private theorem box12132_12_gram33_checked : box12132_12_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram33_run box12132_12_gram33_left_eq box12132_12_gram33_right_eq box12132_12_gram34_checked box12132_12_gram35_checked

private theorem box12132_12_gram36_run : box12132_12_gram32_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram32_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram32_right

private def box12132_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_right 0 0 1 10 (58547134530950) false).map Grid.toRows)
private def box12132_12_gram36_left : Option (Grid 12) := box12132_12_gram36_leftRows.map Grid.ofRows
private theorem box12132_12_gram36_left_eq : splitChild? row12132Orientation.signs box12132_12_gram32_right 0 0 1 10 (58547134530950) false = box12132_12_gram36_left := by decide +kernel

private def box12132_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram32_right 0 0 1 10 (58547134530950) true).map Grid.toRows)
private def box12132_12_gram36_right : Option (Grid 12) := box12132_12_gram36_rightRows.map Grid.ofRows
private theorem box12132_12_gram36_right_eq : splitChild? row12132Orientation.signs box12132_12_gram32_right 0 0 1 10 (58547134530950) true = box12132_12_gram36_right := by decide +kernel

private def box12132_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram36_left.bind (run row12132Orientation.signs 3 0x75a375a153a1))).map Grid.toRows)
private def box12132_12_gram37_run0 : Option (Grid 12) := box12132_12_gram37_run0Rows.map Grid.ofRows
private theorem box12132_12_gram37_run0_eq : (box12132_12_gram36_left.bind (run row12132Orientation.signs 3 0x75a375a153a1)) = box12132_12_gram37_run0 := by decide +kernel

private theorem box12132_12_gram37_run : box12132_12_gram36_left.bind (run row12132Orientation.signs 3 0x75a375a153a1) = box12132_12_gram37_run0 :=
  box12132_12_gram37_run0_eq

def box12132_12_gram37 : Tree 12 := .close 3 0x75a375a153a1
private theorem box12132_12_gram37_checked : box12132_12_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram37_run (by decide +kernel)

private def box12132_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram36_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1))).map Grid.toRows)
private def box12132_12_gram38_run0 : Option (Grid 12) := box12132_12_gram38_run0Rows.map Grid.ofRows
private theorem box12132_12_gram38_run0_eq : (box12132_12_gram36_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1)) = box12132_12_gram38_run0 := by decide +kernel

private theorem box12132_12_gram38_run : box12132_12_gram36_right.bind (run row12132Orientation.signs 5 0x917575a491a475a154a1) = box12132_12_gram38_run0 :=
  box12132_12_gram38_run0_eq

def box12132_12_gram38 : Tree 12 := .close 5 0x917575a491a475a154a1
private theorem box12132_12_gram38_checked : box12132_12_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram38_run (by decide +kernel)

def box12132_12_gram36 : Tree 12 := .split 0 0x0 1 10 (58547134530950) box12132_12_gram37 box12132_12_gram38
private theorem box12132_12_gram36_checked : box12132_12_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram36_run box12132_12_gram36_left_eq box12132_12_gram36_right_eq box12132_12_gram37_checked box12132_12_gram38_checked

def box12132_12_gram32 : Tree 12 := .split 1 0x9751 3 10 (-72088758595504) box12132_12_gram33 box12132_12_gram36
private theorem box12132_12_gram32_checked : box12132_12_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram32_run box12132_12_gram32_left_eq box12132_12_gram32_right_eq box12132_12_gram33_checked box12132_12_gram36_checked

def box12132_12_gram24 : Tree 12 := .split 1 0x91a4 1 5 (-24805423971714) box12132_12_gram25 box12132_12_gram32
private theorem box12132_12_gram24_checked : box12132_12_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram24_run box12132_12_gram24_left_eq box12132_12_gram24_right_eq box12132_12_gram25_checked box12132_12_gram32_checked

private def box12132_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram23_right.bind (run row12132Orientation.signs 9 0x91a797a1975191a4a194759191a451a4a154))).map Grid.toRows)
private def box12132_12_gram39_run0 : Option (Grid 12) := box12132_12_gram39_run0Rows.map Grid.ofRows
private theorem box12132_12_gram39_run0_eq : (box12132_12_gram23_right.bind (run row12132Orientation.signs 9 0x91a797a1975191a4a194759191a451a4a154)) = box12132_12_gram39_run0 := by decide +kernel

private theorem box12132_12_gram39_run : box12132_12_gram23_right.bind (run row12132Orientation.signs 9 0x91a797a1975191a4a194759191a451a4a154) = box12132_12_gram39_run0 :=
  box12132_12_gram39_run0_eq

def box12132_12_gram39 : Tree 12 := .close 9 0x91a797a1975191a4a194759191a451a4a154
private theorem box12132_12_gram39_checked : box12132_12_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram39_run (by decide +kernel)

def box12132_12_gram23 : Tree 12 := .split 0 0x0 1 10 (90506107577443) box12132_12_gram24 box12132_12_gram39
private theorem box12132_12_gram23_checked : box12132_12_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram23_run box12132_12_gram23_left_eq box12132_12_gram23_right_eq box12132_12_gram24_checked box12132_12_gram39_checked

def box12132_12_gram17 : Tree 12 := .split 0 0x0 3 10 (-117589355706549) box12132_12_gram18 box12132_12_gram23
private theorem box12132_12_gram17_checked : box12132_12_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram17_run box12132_12_gram17_left_eq box12132_12_gram17_right_eq box12132_12_gram18_checked box12132_12_gram23_checked

def box12132_12_gram1 : Tree 12 := .split 0 0x0 1 5 (-71484618751784) box12132_12_gram2 box12132_12_gram17
private theorem box12132_12_gram1_checked : box12132_12_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram1_run box12132_12_gram1_left_eq box12132_12_gram1_right_eq box12132_12_gram2_checked box12132_12_gram17_checked

private theorem box12132_12_gram40_run : box12132_12_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram0_right

private def box12132_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_right 0 0 1 5 (115232160368498) false).map Grid.toRows)
private def box12132_12_gram40_left : Option (Grid 12) := box12132_12_gram40_leftRows.map Grid.ofRows
private theorem box12132_12_gram40_left_eq : splitChild? row12132Orientation.signs box12132_12_gram0_right 0 0 1 5 (115232160368498) false = box12132_12_gram40_left := by decide +kernel

private def box12132_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram0_right 0 0 1 5 (115232160368498) true).map Grid.toRows)
private def box12132_12_gram40_right : Option (Grid 12) := box12132_12_gram40_rightRows.map Grid.ofRows
private theorem box12132_12_gram40_right_eq : splitChild? row12132Orientation.signs box12132_12_gram0_right 0 0 1 5 (115232160368498) true = box12132_12_gram40_right := by decide +kernel

private theorem box12132_12_gram41_run : box12132_12_gram40_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram40_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram40_left

private def box12132_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram40_left 0 0 3 10 (-117589355706549) false).map Grid.toRows)
private def box12132_12_gram41_left : Option (Grid 12) := box12132_12_gram41_leftRows.map Grid.ofRows
private theorem box12132_12_gram41_left_eq : splitChild? row12132Orientation.signs box12132_12_gram40_left 0 0 3 10 (-117589355706549) false = box12132_12_gram41_left := by decide +kernel

private def box12132_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram40_left 0 0 3 10 (-117589355706549) true).map Grid.toRows)
private def box12132_12_gram41_right : Option (Grid 12) := box12132_12_gram41_rightRows.map Grid.ofRows
private theorem box12132_12_gram41_right_eq : splitChild? row12132Orientation.signs box12132_12_gram40_left 0 0 3 10 (-117589355706549) true = box12132_12_gram41_right := by decide +kernel

private theorem box12132_12_gram42_run : box12132_12_gram41_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram41_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram41_left

private def box12132_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram41_left 0 0 1 10 (80793210526571) false).map Grid.toRows)
private def box12132_12_gram42_left : Option (Grid 12) := box12132_12_gram42_leftRows.map Grid.ofRows
private theorem box12132_12_gram42_left_eq : splitChild? row12132Orientation.signs box12132_12_gram41_left 0 0 1 10 (80793210526571) false = box12132_12_gram42_left := by decide +kernel

private def box12132_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram41_left 0 0 1 10 (80793210526571) true).map Grid.toRows)
private def box12132_12_gram42_right : Option (Grid 12) := box12132_12_gram42_rightRows.map Grid.ofRows
private theorem box12132_12_gram42_right_eq : splitChild? row12132Orientation.signs box12132_12_gram41_left 0 0 1 10 (80793210526571) true = box12132_12_gram42_right := by decide +kernel

private theorem box12132_12_gram43_run : box12132_12_gram42_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram42_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram42_left

private def box12132_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram42_left 0 0 1 5 (68552965588427) false).map Grid.toRows)
private def box12132_12_gram43_left : Option (Grid 12) := box12132_12_gram43_leftRows.map Grid.ofRows
private theorem box12132_12_gram43_left_eq : splitChild? row12132Orientation.signs box12132_12_gram42_left 0 0 1 5 (68552965588427) false = box12132_12_gram43_left := by decide +kernel

private def box12132_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram42_left 0 0 1 5 (68552965588427) true).map Grid.toRows)
private def box12132_12_gram43_right : Option (Grid 12) := box12132_12_gram43_rightRows.map Grid.ofRows
private theorem box12132_12_gram43_right_eq : splitChild? row12132Orientation.signs box12132_12_gram42_left 0 0 1 5 (68552965588427) true = box12132_12_gram43_right := by decide +kernel

private theorem box12132_12_gram44_run : box12132_12_gram43_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram43_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram43_left

private def box12132_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram43_left 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12132_12_gram44_left : Option (Grid 12) := box12132_12_gram44_leftRows.map Grid.ofRows
private theorem box12132_12_gram44_left_eq : splitChild? row12132Orientation.signs box12132_12_gram43_left 0 0 3 10 (-163089952817595) false = box12132_12_gram44_left := by decide +kernel

private def box12132_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram43_left 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12132_12_gram44_right : Option (Grid 12) := box12132_12_gram44_rightRows.map Grid.ofRows
private theorem box12132_12_gram44_right_eq : splitChild? row12132Orientation.signs box12132_12_gram43_left 0 0 3 10 (-163089952817595) true = box12132_12_gram44_right := by decide +kernel

private def box12132_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a197719591a4a19497a195719751917575a1975191a4a173))).map Grid.toRows)
private def box12132_12_gram45_run0 : Option (Grid 12) := box12132_12_gram45_run0Rows.map Grid.ofRows
private theorem box12132_12_gram45_run0_eq : (box12132_12_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a197719591a4a19497a195719751917575a1975191a4a173)) = box12132_12_gram45_run0 := by decide +kernel

private theorem box12132_12_gram45_run : box12132_12_gram44_left.bind (run row12132Orientation.signs 13 0x91a7a197719591a4a19497a195719751917575a1975191a4a173) = box12132_12_gram45_run0 :=
  box12132_12_gram45_run0_eq

def box12132_12_gram45 : Tree 12 := .close 13 0x91a7a197719591a4a19497a195719751917575a1975191a4a173
private theorem box12132_12_gram45_checked : box12132_12_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram45_run (by decide +kernel)

private theorem box12132_12_gram46_run : box12132_12_gram44_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram44_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram44_right

private def box12132_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram44_right 0 0 1 10 (53690686005514) false).map Grid.toRows)
private def box12132_12_gram46_left : Option (Grid 12) := box12132_12_gram46_leftRows.map Grid.ofRows
private theorem box12132_12_gram46_left_eq : splitChild? row12132Orientation.signs box12132_12_gram44_right 0 0 1 10 (53690686005514) false = box12132_12_gram46_left := by decide +kernel

private def box12132_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram44_right 0 0 1 10 (53690686005514) true).map Grid.toRows)
private def box12132_12_gram46_right : Option (Grid 12) := box12132_12_gram46_rightRows.map Grid.ofRows
private theorem box12132_12_gram46_right_eq : splitChild? row12132Orientation.signs box12132_12_gram44_right 0 0 1 10 (53690686005514) true = box12132_12_gram46_right := by decide +kernel

private def box12132_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram46_left.bind (run row12132Orientation.signs 9 0x71a991a797a57195917591a4517475a154a1))).map Grid.toRows)
private def box12132_12_gram47_run0 : Option (Grid 12) := box12132_12_gram47_run0Rows.map Grid.ofRows
private theorem box12132_12_gram47_run0_eq : (box12132_12_gram46_left.bind (run row12132Orientation.signs 9 0x71a991a797a57195917591a4517475a154a1)) = box12132_12_gram47_run0 := by decide +kernel

private theorem box12132_12_gram47_run : box12132_12_gram46_left.bind (run row12132Orientation.signs 9 0x71a991a797a57195917591a4517475a154a1) = box12132_12_gram47_run0 :=
  box12132_12_gram47_run0_eq

def box12132_12_gram47 : Tree 12 := .close 9 0x71a991a797a57195917591a4517475a154a1
private theorem box12132_12_gram47_checked : box12132_12_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram47_run (by decide +kernel)

private def box12132_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_12_gram48_run0 : Option (Grid 12) := box12132_12_gram48_run0Rows.map Grid.ofRows
private theorem box12132_12_gram48_run0_eq : (box12132_12_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_12_gram48_run0 := by decide +kernel

private theorem box12132_12_gram48_run : box12132_12_gram46_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_12_gram48_run0 :=
  box12132_12_gram48_run0_eq

def box12132_12_gram48 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_12_gram48_checked : box12132_12_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram48_run (by decide +kernel)

def box12132_12_gram46 : Tree 12 := .split 0 0x0 1 10 (53690686005514) box12132_12_gram47 box12132_12_gram48
private theorem box12132_12_gram46_checked : box12132_12_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram46_run box12132_12_gram46_left_eq box12132_12_gram46_right_eq box12132_12_gram47_checked box12132_12_gram48_checked

def box12132_12_gram44 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box12132_12_gram45 box12132_12_gram46
private theorem box12132_12_gram44_checked : box12132_12_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram44_run box12132_12_gram44_left_eq box12132_12_gram44_right_eq box12132_12_gram45_checked box12132_12_gram46_checked

private theorem box12132_12_gram49_run : box12132_12_gram43_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram43_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram43_right

private def box12132_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram43_right 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12132_12_gram49_left : Option (Grid 12) := box12132_12_gram49_leftRows.map Grid.ofRows
private theorem box12132_12_gram49_left_eq : splitChild? row12132Orientation.signs box12132_12_gram43_right 0 0 3 10 (-163089952817595) false = box12132_12_gram49_left := by decide +kernel

private def box12132_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram43_right 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12132_12_gram49_right : Option (Grid 12) := box12132_12_gram49_rightRows.map Grid.ofRows
private theorem box12132_12_gram49_right_eq : splitChild? row12132Orientation.signs box12132_12_gram43_right 0 0 3 10 (-163089952817595) true = box12132_12_gram49_right := by decide +kernel

private def box12132_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031))).map Grid.toRows)
private def box12132_12_gram50_run0 : Option (Grid 12) := box12132_12_gram50_run0Rows.map Grid.ofRows
private theorem box12132_12_gram50_run0_eq : (box12132_12_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031)) = box12132_12_gram50_run0 := by decide +kernel

private theorem box12132_12_gram50_run : box12132_12_gram49_left.bind (run row12132Orientation.signs 8 0x75a354a1531053a791a4a17350a2a031) = box12132_12_gram50_run0 :=
  box12132_12_gram50_run0_eq

private def box12132_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram50_run0 0 0 1 5 (91892562978462) false).map Grid.toRows)
private def box12132_12_gram50_left : Option (Grid 12) := box12132_12_gram50_leftRows.map Grid.ofRows
private theorem box12132_12_gram50_left_eq : splitChild? row12132Orientation.signs box12132_12_gram50_run0 0 0 1 5 (91892562978462) false = box12132_12_gram50_left := by decide +kernel

private def box12132_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram50_run0 0 0 1 5 (91892562978462) true).map Grid.toRows)
private def box12132_12_gram50_right : Option (Grid 12) := box12132_12_gram50_rightRows.map Grid.ofRows
private theorem box12132_12_gram50_right_eq : splitChild? row12132Orientation.signs box12132_12_gram50_run0 0 0 1 5 (91892562978462) true = box12132_12_gram50_right := by decide +kernel

private def box12132_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram50_left.bind (run row12132Orientation.signs 13 0x917595a491a4a1945174957154719741754171a991a797a575a1))).map Grid.toRows)
private def box12132_12_gram51_run0 : Option (Grid 12) := box12132_12_gram51_run0Rows.map Grid.ofRows
private theorem box12132_12_gram51_run0_eq : (box12132_12_gram50_left.bind (run row12132Orientation.signs 13 0x917595a491a4a1945174957154719741754171a991a797a575a1)) = box12132_12_gram51_run0 := by decide +kernel

private theorem box12132_12_gram51_run : box12132_12_gram50_left.bind (run row12132Orientation.signs 13 0x917595a491a4a1945174957154719741754171a991a797a575a1) = box12132_12_gram51_run0 :=
  box12132_12_gram51_run0_eq

def box12132_12_gram51 : Tree 12 := .close 13 0x917595a491a4a1945174957154719741754171a991a797a575a1
private theorem box12132_12_gram51_checked : box12132_12_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram51_run (by decide +kernel)

private def box12132_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310))).map Grid.toRows)
private def box12132_12_gram52_run0 : Option (Grid 12) := box12132_12_gram52_run0Rows.map Grid.ofRows
private theorem box12132_12_gram52_run0_eq : (box12132_12_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310)) = box12132_12_gram52_run0 := by decide +kernel

private theorem box12132_12_gram52_run : box12132_12_gram50_right.bind (run row12132Orientation.signs 3 0x53a775415310) = box12132_12_gram52_run0 :=
  box12132_12_gram52_run0_eq

def box12132_12_gram52 : Tree 12 := .close 3 0x53a775415310
private theorem box12132_12_gram52_checked : box12132_12_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram52_run (by decide +kernel)

def box12132_12_gram50 : Tree 12 := .split 8 0x75a354a1531053a791a4a17350a2a031 1 5 (91892562978462) box12132_12_gram51 box12132_12_gram52
private theorem box12132_12_gram50_checked : box12132_12_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram50_run box12132_12_gram50_left_eq box12132_12_gram50_right_eq box12132_12_gram51_checked box12132_12_gram52_checked

private theorem box12132_12_gram53_run : box12132_12_gram49_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram49_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram49_right

private def box12132_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram49_right 0 0 1 10 (53690686005514) false).map Grid.toRows)
private def box12132_12_gram53_left : Option (Grid 12) := box12132_12_gram53_leftRows.map Grid.ofRows
private theorem box12132_12_gram53_left_eq : splitChild? row12132Orientation.signs box12132_12_gram49_right 0 0 1 10 (53690686005514) false = box12132_12_gram53_left := by decide +kernel

private def box12132_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram49_right 0 0 1 10 (53690686005514) true).map Grid.toRows)
private def box12132_12_gram53_right : Option (Grid 12) := box12132_12_gram53_rightRows.map Grid.ofRows
private theorem box12132_12_gram53_right_eq : splitChild? row12132Orientation.signs box12132_12_gram49_right 0 0 1 10 (53690686005514) true = box12132_12_gram53_right := by decide +kernel

private def box12132_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram53_left.bind (run row12132Orientation.signs 15 0xa9719751754171a954a791a797a575a175a353212130321021a591a4a251))).map Grid.toRows)
private def box12132_12_gram54_run0 : Option (Grid 12) := box12132_12_gram54_run0Rows.map Grid.ofRows
private theorem box12132_12_gram54_run0_eq : (box12132_12_gram53_left.bind (run row12132Orientation.signs 15 0xa9719751754171a954a791a797a575a175a353212130321021a591a4a251)) = box12132_12_gram54_run0 := by decide +kernel

private theorem box12132_12_gram54_run : box12132_12_gram53_left.bind (run row12132Orientation.signs 15 0xa9719751754171a954a791a797a575a175a353212130321021a591a4a251) = box12132_12_gram54_run0 :=
  box12132_12_gram54_run0_eq

def box12132_12_gram54 : Tree 12 := .close 15 0xa9719751754171a954a791a797a575a175a353212130321021a591a4a251
private theorem box12132_12_gram54_checked : box12132_12_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram54_run (by decide +kernel)

private def box12132_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_12_gram55_run0 : Option (Grid 12) := box12132_12_gram55_run0Rows.map Grid.ofRows
private theorem box12132_12_gram55_run0_eq : (box12132_12_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_12_gram55_run0 := by decide +kernel

private theorem box12132_12_gram55_run : box12132_12_gram53_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_12_gram55_run0 :=
  box12132_12_gram55_run0_eq

def box12132_12_gram55 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_12_gram55_checked : box12132_12_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram55_run (by decide +kernel)

def box12132_12_gram53 : Tree 12 := .split 0 0x0 1 10 (53690686005514) box12132_12_gram54 box12132_12_gram55
private theorem box12132_12_gram53_checked : box12132_12_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram53_run box12132_12_gram53_left_eq box12132_12_gram53_right_eq box12132_12_gram54_checked box12132_12_gram55_checked

def box12132_12_gram49 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box12132_12_gram50 box12132_12_gram53
private theorem box12132_12_gram49_checked : box12132_12_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram49_run box12132_12_gram49_left_eq box12132_12_gram49_right_eq box12132_12_gram50_checked box12132_12_gram53_checked

def box12132_12_gram43 : Tree 12 := .split 0 0x0 1 5 (68552965588427) box12132_12_gram44 box12132_12_gram49
private theorem box12132_12_gram43_checked : box12132_12_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram43_run box12132_12_gram43_left_eq box12132_12_gram43_right_eq box12132_12_gram44_checked box12132_12_gram49_checked

private def box12132_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4))).map Grid.toRows)
private def box12132_12_gram56_run0 : Option (Grid 12) := box12132_12_gram56_run0Rows.map Grid.ofRows
private theorem box12132_12_gram56_run0_eq : (box12132_12_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4)) = box12132_12_gram56_run0 := by decide +kernel

private theorem box12132_12_gram56_run : box12132_12_gram42_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4) = box12132_12_gram56_run0 :=
  box12132_12_gram56_run0_eq

def box12132_12_gram56 : Tree 12 := .close 8 0xa1b991a4ba94a194b1a3b49393a191a4
private theorem box12132_12_gram56_checked : box12132_12_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram56_run (by decide +kernel)

def box12132_12_gram42 : Tree 12 := .split 0 0x0 1 10 (80793210526571) box12132_12_gram43 box12132_12_gram56
private theorem box12132_12_gram42_checked : box12132_12_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram42_run box12132_12_gram42_left_eq box12132_12_gram42_right_eq box12132_12_gram43_checked box12132_12_gram56_checked

private theorem box12132_12_gram57_run : box12132_12_gram41_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram41_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram41_right

private def box12132_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram41_right 0 0 1 10 (90789704913072) false).map Grid.toRows)
private def box12132_12_gram57_left : Option (Grid 12) := box12132_12_gram57_leftRows.map Grid.ofRows
private theorem box12132_12_gram57_left_eq : splitChild? row12132Orientation.signs box12132_12_gram41_right 0 0 1 10 (90789704913072) false = box12132_12_gram57_left := by decide +kernel

private def box12132_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram41_right 0 0 1 10 (90789704913072) true).map Grid.toRows)
private def box12132_12_gram57_right : Option (Grid 12) := box12132_12_gram57_rightRows.map Grid.ofRows
private theorem box12132_12_gram57_right_eq : splitChild? row12132Orientation.signs box12132_12_gram41_right 0 0 1 10 (90789704913072) true = box12132_12_gram57_right := by decide +kernel

private theorem box12132_12_gram58_run : box12132_12_gram57_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram57_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram57_left

private def box12132_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram57_left 0 0 1 5 (68552965588427) false).map Grid.toRows)
private def box12132_12_gram58_left : Option (Grid 12) := box12132_12_gram58_leftRows.map Grid.ofRows
private theorem box12132_12_gram58_left_eq : splitChild? row12132Orientation.signs box12132_12_gram57_left 0 0 1 5 (68552965588427) false = box12132_12_gram58_left := by decide +kernel

private def box12132_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram57_left 0 0 1 5 (68552965588427) true).map Grid.toRows)
private def box12132_12_gram58_right : Option (Grid 12) := box12132_12_gram58_rightRows.map Grid.ofRows
private theorem box12132_12_gram58_right_eq : splitChild? row12132Orientation.signs box12132_12_gram57_left 0 0 1 5 (68552965588427) true = box12132_12_gram58_right := by decide +kernel

private theorem box12132_12_gram59_run : box12132_12_gram58_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram58_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram58_left

private def box12132_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram58_left 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12132_12_gram59_left : Option (Grid 12) := box12132_12_gram59_leftRows.map Grid.ofRows
private theorem box12132_12_gram59_left_eq : splitChild? row12132Orientation.signs box12132_12_gram58_left 0 0 3 10 (-72088758595504) false = box12132_12_gram59_left := by decide +kernel

private def box12132_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram58_left 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12132_12_gram59_right : Option (Grid 12) := box12132_12_gram59_rightRows.map Grid.ofRows
private theorem box12132_12_gram59_right_eq : splitChild? row12132Orientation.signs box12132_12_gram58_left 0 0 3 10 (-72088758595504) true = box12132_12_gram59_right := by decide +kernel

private theorem box12132_12_gram60_run : box12132_12_gram59_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram59_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram59_left

private def box12132_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram59_left 0 0 1 10 (58688933198765) false).map Grid.toRows)
private def box12132_12_gram60_left : Option (Grid 12) := box12132_12_gram60_leftRows.map Grid.ofRows
private theorem box12132_12_gram60_left_eq : splitChild? row12132Orientation.signs box12132_12_gram59_left 0 0 1 10 (58688933198765) false = box12132_12_gram60_left := by decide +kernel

private def box12132_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram59_left 0 0 1 10 (58688933198765) true).map Grid.toRows)
private def box12132_12_gram60_right : Option (Grid 12) := box12132_12_gram60_rightRows.map Grid.ofRows
private theorem box12132_12_gram60_right_eq : splitChild? row12132Orientation.signs box12132_12_gram59_left 0 0 1 10 (58688933198765) true = box12132_12_gram60_right := by decide +kernel

private def box12132_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram60_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1))).map Grid.toRows)
private def box12132_12_gram61_run0 : Option (Grid 12) := box12132_12_gram61_run0Rows.map Grid.ofRows
private theorem box12132_12_gram61_run0_eq : (box12132_12_gram60_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1)) = box12132_12_gram61_run0 := by decide +kernel

private theorem box12132_12_gram61_run : box12132_12_gram60_left.bind (run row12132Orientation.signs 6 0xa37171a991a797a591a475a1) = box12132_12_gram61_run0 :=
  box12132_12_gram61_run0_eq

def box12132_12_gram61 : Tree 12 := .close 6 0xa37171a991a797a591a475a1
private theorem box12132_12_gram61_checked : box12132_12_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram61_run (by decide +kernel)

private def box12132_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram60_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_12_gram62_run0 : Option (Grid 12) := box12132_12_gram62_run0Rows.map Grid.ofRows
private theorem box12132_12_gram62_run0_eq : (box12132_12_gram60_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_12_gram62_run0 := by decide +kernel

private theorem box12132_12_gram62_run : box12132_12_gram60_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_12_gram62_run0 :=
  box12132_12_gram62_run0_eq

def box12132_12_gram62 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_12_gram62_checked : box12132_12_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram62_run (by decide +kernel)

def box12132_12_gram60 : Tree 12 := .split 0 0x0 1 10 (58688933198765) box12132_12_gram61 box12132_12_gram62
private theorem box12132_12_gram60_checked : box12132_12_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram60_run box12132_12_gram60_left_eq box12132_12_gram60_right_eq box12132_12_gram61_checked box12132_12_gram62_checked

private theorem box12132_12_gram63_run : box12132_12_gram59_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram59_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram59_right

private def box12132_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram59_right 0 0 1 10 (58688933198765) false).map Grid.toRows)
private def box12132_12_gram63_left : Option (Grid 12) := box12132_12_gram63_leftRows.map Grid.ofRows
private theorem box12132_12_gram63_left_eq : splitChild? row12132Orientation.signs box12132_12_gram59_right 0 0 1 10 (58688933198765) false = box12132_12_gram63_left := by decide +kernel

private def box12132_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram59_right 0 0 1 10 (58688933198765) true).map Grid.toRows)
private def box12132_12_gram63_right : Option (Grid 12) := box12132_12_gram63_rightRows.map Grid.ofRows
private theorem box12132_12_gram63_right_eq : splitChild? row12132Orientation.signs box12132_12_gram59_right 0 0 1 10 (58688933198765) true = box12132_12_gram63_right := by decide +kernel

private def box12132_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram63_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1))).map Grid.toRows)
private def box12132_12_gram64_run0 : Option (Grid 12) := box12132_12_gram64_run0Rows.map Grid.ofRows
private theorem box12132_12_gram64_run0_eq : (box12132_12_gram63_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1)) = box12132_12_gram64_run0 := by decide +kernel

private theorem box12132_12_gram64_run : box12132_12_gram63_left.bind (run row12132Orientation.signs 4 0xa37575a375a153a1) = box12132_12_gram64_run0 :=
  box12132_12_gram64_run0_eq

def box12132_12_gram64 : Tree 12 := .close 4 0xa37575a375a153a1
private theorem box12132_12_gram64_checked : box12132_12_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram64_run (by decide +kernel)

private def box12132_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram63_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_12_gram65_run0 : Option (Grid 12) := box12132_12_gram65_run0Rows.map Grid.ofRows
private theorem box12132_12_gram65_run0_eq : (box12132_12_gram63_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_12_gram65_run0 := by decide +kernel

private theorem box12132_12_gram65_run : box12132_12_gram63_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_12_gram65_run0 :=
  box12132_12_gram65_run0_eq

def box12132_12_gram65 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_12_gram65_checked : box12132_12_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram65_run (by decide +kernel)

def box12132_12_gram63 : Tree 12 := .split 0 0x0 1 10 (58688933198765) box12132_12_gram64 box12132_12_gram65
private theorem box12132_12_gram63_checked : box12132_12_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram63_run box12132_12_gram63_left_eq box12132_12_gram63_right_eq box12132_12_gram64_checked box12132_12_gram65_checked

def box12132_12_gram59 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12132_12_gram60 box12132_12_gram63
private theorem box12132_12_gram59_checked : box12132_12_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram59_run box12132_12_gram59_left_eq box12132_12_gram59_right_eq box12132_12_gram60_checked box12132_12_gram63_checked

private theorem box12132_12_gram66_run : box12132_12_gram58_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram58_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram58_right

private def box12132_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram58_right 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12132_12_gram66_left : Option (Grid 12) := box12132_12_gram66_leftRows.map Grid.ofRows
private theorem box12132_12_gram66_left_eq : splitChild? row12132Orientation.signs box12132_12_gram58_right 0 0 3 10 (-72088758595504) false = box12132_12_gram66_left := by decide +kernel

private def box12132_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram58_right 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12132_12_gram66_right : Option (Grid 12) := box12132_12_gram66_rightRows.map Grid.ofRows
private theorem box12132_12_gram66_right_eq : splitChild? row12132Orientation.signs box12132_12_gram58_right 0 0 3 10 (-72088758595504) true = box12132_12_gram66_right := by decide +kernel

private theorem box12132_12_gram67_run : box12132_12_gram66_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram66_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram66_left

private def box12132_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram66_left 0 0 1 10 (58688933198765) false).map Grid.toRows)
private def box12132_12_gram67_left : Option (Grid 12) := box12132_12_gram67_leftRows.map Grid.ofRows
private theorem box12132_12_gram67_left_eq : splitChild? row12132Orientation.signs box12132_12_gram66_left 0 0 1 10 (58688933198765) false = box12132_12_gram67_left := by decide +kernel

private def box12132_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram66_left 0 0 1 10 (58688933198765) true).map Grid.toRows)
private def box12132_12_gram67_right : Option (Grid 12) := box12132_12_gram67_rightRows.map Grid.ofRows
private theorem box12132_12_gram67_right_eq : splitChild? row12132Orientation.signs box12132_12_gram66_left 0 0 1 10 (58688933198765) true = box12132_12_gram67_right := by decide +kernel

private def box12132_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram67_left.bind (run row12132Orientation.signs 7 0x312032a1a2512130321021a5a251))).map Grid.toRows)
private def box12132_12_gram68_run0 : Option (Grid 12) := box12132_12_gram68_run0Rows.map Grid.ofRows
private theorem box12132_12_gram68_run0_eq : (box12132_12_gram67_left.bind (run row12132Orientation.signs 7 0x312032a1a2512130321021a5a251)) = box12132_12_gram68_run0 := by decide +kernel

private theorem box12132_12_gram68_run : box12132_12_gram67_left.bind (run row12132Orientation.signs 7 0x312032a1a2512130321021a5a251) = box12132_12_gram68_run0 :=
  box12132_12_gram68_run0_eq

def box12132_12_gram68 : Tree 12 := .close 7 0x312032a1a2512130321021a5a251
private theorem box12132_12_gram68_checked : box12132_12_gram68.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram68_run (by decide +kernel)

private def box12132_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram67_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4))).map Grid.toRows)
private def box12132_12_gram69_run0 : Option (Grid 12) := box12132_12_gram69_run0Rows.map Grid.ofRows
private theorem box12132_12_gram69_run0_eq : (box12132_12_gram67_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4)) = box12132_12_gram69_run0 := by decide +kernel

private theorem box12132_12_gram69_run : box12132_12_gram67_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4) = box12132_12_gram69_run0 :=
  box12132_12_gram69_run0_eq

def box12132_12_gram69 : Tree 12 := .close 4 0x7052759197a191a4
private theorem box12132_12_gram69_checked : box12132_12_gram69.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram69_run (by decide +kernel)

def box12132_12_gram67 : Tree 12 := .split 0 0x0 1 10 (58688933198765) box12132_12_gram68 box12132_12_gram69
private theorem box12132_12_gram67_checked : box12132_12_gram67.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram67_run box12132_12_gram67_left_eq box12132_12_gram67_right_eq box12132_12_gram68_checked box12132_12_gram69_checked

private theorem box12132_12_gram70_run : box12132_12_gram66_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram66_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram66_right

private def box12132_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram66_right 0 0 1 10 (58688933198765) false).map Grid.toRows)
private def box12132_12_gram70_left : Option (Grid 12) := box12132_12_gram70_leftRows.map Grid.ofRows
private theorem box12132_12_gram70_left_eq : splitChild? row12132Orientation.signs box12132_12_gram66_right 0 0 1 10 (58688933198765) false = box12132_12_gram70_left := by decide +kernel

private def box12132_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram66_right 0 0 1 10 (58688933198765) true).map Grid.toRows)
private def box12132_12_gram70_right : Option (Grid 12) := box12132_12_gram70_rightRows.map Grid.ofRows
private theorem box12132_12_gram70_right_eq : splitChild? row12132Orientation.signs box12132_12_gram66_right 0 0 1 10 (58688933198765) true = box12132_12_gram70_right := by decide +kernel

private def box12132_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251))).map Grid.toRows)
private def box12132_12_gram71_run0 : Option (Grid 12) := box12132_12_gram71_run0Rows.map Grid.ofRows
private theorem box12132_12_gram71_run0_eq : (box12132_12_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251)) = box12132_12_gram71_run0 := by decide +kernel

private theorem box12132_12_gram71_run : box12132_12_gram70_left.bind (run row12132Orientation.signs 4 0x312021a532a1a251) = box12132_12_gram71_run0 :=
  box12132_12_gram71_run0_eq

def box12132_12_gram71 : Tree 12 := .close 4 0x312021a532a1a251
private theorem box12132_12_gram71_checked : box12132_12_gram71.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram71_run (by decide +kernel)

private def box12132_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram70_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4))).map Grid.toRows)
private def box12132_12_gram72_run0 : Option (Grid 12) := box12132_12_gram72_run0Rows.map Grid.ofRows
private theorem box12132_12_gram72_run0_eq : (box12132_12_gram70_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4)) = box12132_12_gram72_run0 := by decide +kernel

private theorem box12132_12_gram72_run : box12132_12_gram70_right.bind (run row12132Orientation.signs 4 0x7052759197a191a4) = box12132_12_gram72_run0 :=
  box12132_12_gram72_run0_eq

def box12132_12_gram72 : Tree 12 := .close 4 0x7052759197a191a4
private theorem box12132_12_gram72_checked : box12132_12_gram72.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram72_run (by decide +kernel)

def box12132_12_gram70 : Tree 12 := .split 0 0x0 1 10 (58688933198765) box12132_12_gram71 box12132_12_gram72
private theorem box12132_12_gram70_checked : box12132_12_gram70.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram70_run box12132_12_gram70_left_eq box12132_12_gram70_right_eq box12132_12_gram71_checked box12132_12_gram72_checked

def box12132_12_gram66 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12132_12_gram67 box12132_12_gram70
private theorem box12132_12_gram66_checked : box12132_12_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram66_run box12132_12_gram66_left_eq box12132_12_gram66_right_eq box12132_12_gram67_checked box12132_12_gram70_checked

def box12132_12_gram58 : Tree 12 := .split 0 0x0 1 5 (68552965588427) box12132_12_gram59 box12132_12_gram66
private theorem box12132_12_gram58_checked : box12132_12_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram58_run box12132_12_gram58_left_eq box12132_12_gram58_right_eq box12132_12_gram59_checked box12132_12_gram66_checked

private def box12132_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram57_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4))).map Grid.toRows)
private def box12132_12_gram73_run0 : Option (Grid 12) := box12132_12_gram73_run0Rows.map Grid.ofRows
private theorem box12132_12_gram73_run0_eq : (box12132_12_gram57_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4)) = box12132_12_gram73_run0 := by decide +kernel

private theorem box12132_12_gram73_run : box12132_12_gram57_right.bind (run row12132Orientation.signs 7 0x7052759197a1a19491a4a19491a4) = box12132_12_gram73_run0 :=
  box12132_12_gram73_run0_eq

def box12132_12_gram73 : Tree 12 := .close 7 0x7052759197a1a19491a4a19491a4
private theorem box12132_12_gram73_checked : box12132_12_gram73.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram73_run (by decide +kernel)

def box12132_12_gram57 : Tree 12 := .split 0 0x0 1 10 (90789704913072) box12132_12_gram58 box12132_12_gram73
private theorem box12132_12_gram57_checked : box12132_12_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram57_run box12132_12_gram57_left_eq box12132_12_gram57_right_eq box12132_12_gram58_checked box12132_12_gram73_checked

def box12132_12_gram41 : Tree 12 := .split 0 0x0 3 10 (-117589355706549) box12132_12_gram42 box12132_12_gram57
private theorem box12132_12_gram41_checked : box12132_12_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram41_run box12132_12_gram41_left_eq box12132_12_gram41_right_eq box12132_12_gram42_checked box12132_12_gram57_checked

private def box12132_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram40_right.bind (run row12132Orientation.signs 5 0x21303210213032102153))).map Grid.toRows)
private def box12132_12_gram74_run0 : Option (Grid 12) := box12132_12_gram74_run0Rows.map Grid.ofRows
private theorem box12132_12_gram74_run0_eq : (box12132_12_gram40_right.bind (run row12132Orientation.signs 5 0x21303210213032102153)) = box12132_12_gram74_run0 := by decide +kernel

private theorem box12132_12_gram74_run : box12132_12_gram40_right.bind (run row12132Orientation.signs 5 0x21303210213032102153) = box12132_12_gram74_run0 :=
  box12132_12_gram74_run0_eq

private def box12132_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_run0 0 0 3 10 (-117589355706549) false).map Grid.toRows)
private def box12132_12_gram74_left : Option (Grid 12) := box12132_12_gram74_leftRows.map Grid.ofRows
private theorem box12132_12_gram74_left_eq : splitChild? row12132Orientation.signs box12132_12_gram74_run0 0 0 3 10 (-117589355706549) false = box12132_12_gram74_left := by decide +kernel

private def box12132_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_run0 0 0 3 10 (-117589355706549) true).map Grid.toRows)
private def box12132_12_gram74_right : Option (Grid 12) := box12132_12_gram74_rightRows.map Grid.ofRows
private theorem box12132_12_gram74_right_eq : splitChild? row12132Orientation.signs box12132_12_gram74_run0 0 0 3 10 (-117589355706549) true = box12132_12_gram74_right := by decide +kernel

private theorem box12132_12_gram75_run : box12132_12_gram74_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram74_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram74_left

private def box12132_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_left 0 0 1 10 (80793210526571) false).map Grid.toRows)
private def box12132_12_gram75_left : Option (Grid 12) := box12132_12_gram75_leftRows.map Grid.ofRows
private theorem box12132_12_gram75_left_eq : splitChild? row12132Orientation.signs box12132_12_gram74_left 0 0 1 10 (80793210526571) false = box12132_12_gram75_left := by decide +kernel

private def box12132_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_left 0 0 1 10 (80793210526571) true).map Grid.toRows)
private def box12132_12_gram75_right : Option (Grid 12) := box12132_12_gram75_rightRows.map Grid.ofRows
private theorem box12132_12_gram75_right_eq : splitChild? row12132Orientation.signs box12132_12_gram74_left 0 0 1 10 (80793210526571) true = box12132_12_gram75_right := by decide +kernel

private theorem box12132_12_gram76_run : box12132_12_gram75_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram75_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram75_left

private def box12132_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram75_left 0 0 1 5 (161911355148569) false).map Grid.toRows)
private def box12132_12_gram76_left : Option (Grid 12) := box12132_12_gram76_leftRows.map Grid.ofRows
private theorem box12132_12_gram76_left_eq : splitChild? row12132Orientation.signs box12132_12_gram75_left 0 0 1 5 (161911355148569) false = box12132_12_gram76_left := by decide +kernel

private def box12132_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram75_left 0 0 1 5 (161911355148569) true).map Grid.toRows)
private def box12132_12_gram76_right : Option (Grid 12) := box12132_12_gram76_rightRows.map Grid.ofRows
private theorem box12132_12_gram76_right_eq : splitChild? row12132Orientation.signs box12132_12_gram75_left 0 0 1 5 (161911355148569) true = box12132_12_gram76_right := by decide +kernel

private def box12132_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram76_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251))).map Grid.toRows)
private def box12132_12_gram77_run0 : Option (Grid 12) := box12132_12_gram77_run0Rows.map Grid.ofRows
private theorem box12132_12_gram77_run0_eq : (box12132_12_gram76_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251)) = box12132_12_gram77_run0 := by decide +kernel

private theorem box12132_12_gram77_run : box12132_12_gram76_left.bind (run row12132Orientation.signs 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251) = box12132_12_gram77_run0 :=
  box12132_12_gram77_run0_eq

def box12132_12_gram77 : Tree 12 := .close 20 0x97a1972191a4a15292a1a25172312130321021a592a491a4a15242a1a25142512130321021a5a251
private theorem box12132_12_gram77_checked : box12132_12_gram77.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram77_run (by decide +kernel)

private def box12132_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram76_right.bind (run row12132Orientation.signs 3 0x53a775315321))).map Grid.toRows)
private def box12132_12_gram78_run0 : Option (Grid 12) := box12132_12_gram78_run0Rows.map Grid.ofRows
private theorem box12132_12_gram78_run0_eq : (box12132_12_gram76_right.bind (run row12132Orientation.signs 3 0x53a775315321)) = box12132_12_gram78_run0 := by decide +kernel

private theorem box12132_12_gram78_run : box12132_12_gram76_right.bind (run row12132Orientation.signs 3 0x53a775315321) = box12132_12_gram78_run0 :=
  box12132_12_gram78_run0_eq

def box12132_12_gram78 : Tree 12 := .close 3 0x53a775315321
private theorem box12132_12_gram78_checked : box12132_12_gram78.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram78_run (by decide +kernel)

def box12132_12_gram76 : Tree 12 := .split 0 0x0 1 5 (161911355148569) box12132_12_gram77 box12132_12_gram78
private theorem box12132_12_gram76_checked : box12132_12_gram76.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram76_run box12132_12_gram76_left_eq box12132_12_gram76_right_eq box12132_12_gram77_checked box12132_12_gram78_checked

private def box12132_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram75_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4))).map Grid.toRows)
private def box12132_12_gram79_run0 : Option (Grid 12) := box12132_12_gram79_run0Rows.map Grid.ofRows
private theorem box12132_12_gram79_run0_eq : (box12132_12_gram75_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4)) = box12132_12_gram79_run0 := by decide +kernel

private theorem box12132_12_gram79_run : box12132_12_gram75_right.bind (run row12132Orientation.signs 8 0xa1b991a4ba94a194b1a3b49393a191a4) = box12132_12_gram79_run0 :=
  box12132_12_gram79_run0_eq

def box12132_12_gram79 : Tree 12 := .close 8 0xa1b991a4ba94a194b1a3b49393a191a4
private theorem box12132_12_gram79_checked : box12132_12_gram79.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram79_run (by decide +kernel)

def box12132_12_gram75 : Tree 12 := .split 0 0x0 1 10 (80793210526571) box12132_12_gram76 box12132_12_gram79
private theorem box12132_12_gram75_checked : box12132_12_gram75.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram75_run box12132_12_gram75_left_eq box12132_12_gram75_right_eq box12132_12_gram76_checked box12132_12_gram79_checked

private theorem box12132_12_gram80_run : box12132_12_gram74_right.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram74_right :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram74_right

private def box12132_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_right 0 0 1 10 (90789704913072) false).map Grid.toRows)
private def box12132_12_gram80_left : Option (Grid 12) := box12132_12_gram80_leftRows.map Grid.ofRows
private theorem box12132_12_gram80_left_eq : splitChild? row12132Orientation.signs box12132_12_gram74_right 0 0 1 10 (90789704913072) false = box12132_12_gram80_left := by decide +kernel

private def box12132_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram74_right 0 0 1 10 (90789704913072) true).map Grid.toRows)
private def box12132_12_gram80_right : Option (Grid 12) := box12132_12_gram80_rightRows.map Grid.ofRows
private theorem box12132_12_gram80_right_eq : splitChild? row12132Orientation.signs box12132_12_gram74_right 0 0 1 10 (90789704913072) true = box12132_12_gram80_right := by decide +kernel

private theorem box12132_12_gram81_run : box12132_12_gram80_left.bind (run row12132Orientation.signs 0 0x0) = box12132_12_gram80_left :=
  run_from_zero row12132Orientation.signs 0 box12132_12_gram80_left

private def box12132_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram80_left 0 0 1 5 (161911355148569) false).map Grid.toRows)
private def box12132_12_gram81_left : Option (Grid 12) := box12132_12_gram81_leftRows.map Grid.ofRows
private theorem box12132_12_gram81_left_eq : splitChild? row12132Orientation.signs box12132_12_gram80_left 0 0 1 5 (161911355148569) false = box12132_12_gram81_left := by decide +kernel

private def box12132_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_12_gram80_left 0 0 1 5 (161911355148569) true).map Grid.toRows)
private def box12132_12_gram81_right : Option (Grid 12) := box12132_12_gram81_rightRows.map Grid.ofRows
private theorem box12132_12_gram81_right_eq : splitChild? row12132Orientation.signs box12132_12_gram80_left 0 0 1 5 (161911355148569) true = box12132_12_gram81_right := by decide +kernel

private def box12132_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram81_left.bind (run row12132Orientation.signs 32 0x93212130321093a791a792b6b29597a296a2a63272a19231a321632121306120321093a791a4a253a132603293a19751a3212130321091a475a3a253a152a32153212130321092a521a5a253a32153212130321021a5a251))).map Grid.toRows)
private def box12132_12_gram82_run0 : Option (Grid 12) := box12132_12_gram82_run0Rows.map Grid.ofRows
private theorem box12132_12_gram82_run0_eq : (box12132_12_gram81_left.bind (run row12132Orientation.signs 32 0x93212130321093a791a792b6b29597a296a2a63272a19231a321632121306120321093a791a4a253a132603293a19751a3212130321091a475a3a253a152a32153212130321092a521a5a253a32153212130321021a5a251)) = box12132_12_gram82_run0 := by decide +kernel

private def box12132_12_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram82_run0.bind (run row12132Orientation.signs 12 0x93212130321093a791a792b6b29597a296a2a63272a19231))).map Grid.toRows)
private def box12132_12_gram82_run32 : Option (Grid 12) := box12132_12_gram82_run32Rows.map Grid.ofRows
private theorem box12132_12_gram82_run32_eq : (box12132_12_gram82_run0.bind (run row12132Orientation.signs 12 0x93212130321093a791a792b6b29597a296a2a63272a19231)) = box12132_12_gram82_run32 := by decide +kernel

private theorem box12132_12_gram82_run : box12132_12_gram81_left.bind (run row12132Orientation.signs 44 0x93212130321093a791a792b6b29597a296a2a63272a19231a321632121306120321093a791a4a253a132603293a19751a3212130321091a475a3a253a152a32153212130321092a521a5a253a32153212130321021a5a251) = box12132_12_gram82_run32 :=
  run_from_eq row12132Orientation.signs 32 12 0x93212130321093a791a792b6b29597a296a2a63272a19231a321632121306120321093a791a4a253a132603293a19751a3212130321091a475a3a253a152a32153212130321092a521a5a253a32153212130321021a5a251 box12132_12_gram82_run0_eq (box12132_12_gram82_run32_eq)

def box12132_12_gram82 : Tree 12 := .close 44 0x93212130321093a791a792b6b29597a296a2a63272a19231a321632121306120321093a791a4a253a132603293a19751a3212130321091a475a3a253a152a32153212130321092a521a5a253a32153212130321021a5a251
private theorem box12132_12_gram82_checked : box12132_12_gram82.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box12132_12_gram82_run (by decide +kernel)

private def box12132_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram81_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_12_gram83_run0 : Option (Grid 12) := box12132_12_gram83_run0Rows.map Grid.ofRows
private theorem box12132_12_gram83_run0_eq : (box12132_12_gram81_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_12_gram83_run0 := by decide +kernel

private theorem box12132_12_gram83_run : box12132_12_gram81_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_12_gram83_run0 :=
  box12132_12_gram83_run0_eq

def box12132_12_gram83 : Tree 12 := .close 2 0x31202153
private theorem box12132_12_gram83_checked : box12132_12_gram83.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram83_run (by decide +kernel)

def box12132_12_gram81 : Tree 12 := .split 0 0x0 1 5 (161911355148569) box12132_12_gram82 box12132_12_gram83
private theorem box12132_12_gram81_checked : box12132_12_gram81.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box12132_12_gram81_run box12132_12_gram81_left_eq box12132_12_gram81_right_eq box12132_12_gram82_checked box12132_12_gram83_checked

private def box12132_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_12_gram80_right.bind (run row12132Orientation.signs 27 0x753275917291923153212130321093a792a521a5a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4))).map Grid.toRows)
private def box12132_12_gram84_run0 : Option (Grid 12) := box12132_12_gram84_run0Rows.map Grid.ofRows
private theorem box12132_12_gram84_run0_eq : (box12132_12_gram80_right.bind (run row12132Orientation.signs 27 0x753275917291923153212130321093a792a521a5a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4)) = box12132_12_gram84_run0 := by decide +kernel

private theorem box12132_12_gram84_run : box12132_12_gram80_right.bind (run row12132Orientation.signs 27 0x753275917291923153212130321093a792a521a5a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4) = box12132_12_gram84_run0 :=
  box12132_12_gram84_run0_eq

def box12132_12_gram84 : Tree 12 := .close 27 0x753275917291923153212130321093a792a521a5a19497a193a192a1a2512130321021a591a4a19451322130321021a591a4a19491a4
private theorem box12132_12_gram84_checked : box12132_12_gram84.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box12132_12_gram84_run (by decide +kernel)

def box12132_12_gram80 : Tree 12 := .split 0 0x0 1 10 (90789704913072) box12132_12_gram81 box12132_12_gram84
private theorem box12132_12_gram80_checked : box12132_12_gram80.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram80_run box12132_12_gram80_left_eq box12132_12_gram80_right_eq box12132_12_gram81_checked box12132_12_gram84_checked

def box12132_12_gram74 : Tree 12 := .split 5 0x21303210213032102153 3 10 (-117589355706549) box12132_12_gram75 box12132_12_gram80
private theorem box12132_12_gram74_checked : box12132_12_gram74.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram74_run box12132_12_gram74_left_eq box12132_12_gram74_right_eq box12132_12_gram75_checked box12132_12_gram80_checked

def box12132_12_gram40 : Tree 12 := .split 0 0x0 1 5 (115232160368498) box12132_12_gram41 box12132_12_gram74
private theorem box12132_12_gram40_checked : box12132_12_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_12_gram40_run box12132_12_gram40_left_eq box12132_12_gram40_right_eq box12132_12_gram41_checked box12132_12_gram74_checked

def box12132_12_gram0 : Tree 12 := .split 6 0x213032102130321051a4a194 1 5 (21873770808357) box12132_12_gram1 box12132_12_gram40
private theorem box12132_12_gram0_checked : box12132_12_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_12_start = true :=
  Tree.checkToFrom_split_eq box12132_12_gram0_run box12132_12_gram0_left_eq box12132_12_gram0_right_eq box12132_12_gram1_checked box12132_12_gram40_checked

def box12132_12 : CoherenceTree 12 := .box box12132_12_gram0

theorem box12132_12_checked : box12132_12.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12132_12_gram0)
    box12132_12_start_eq box12132_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
