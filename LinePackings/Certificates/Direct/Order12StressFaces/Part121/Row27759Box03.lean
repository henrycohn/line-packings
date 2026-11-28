module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27759_3_start : Option (Grid 12) := box27759_3_startRows.map Grid.ofRows
private theorem box27759_3_start_eq : (some (angleStart row27759Pattern row27759Cuts (204896190859312, 205265626766245))) = box27759_3_start := by decide +kernel

private def box27759_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_start.bind (run row27759Orientation.signs 4 0xba828271a0514390))).map Grid.toRows)
private def box27759_3_gram0_run0 : Option (Grid 12) := box27759_3_gram0_run0Rows.map Grid.ofRows
private theorem box27759_3_gram0_run0_eq : (box27759_3_start.bind (run row27759Orientation.signs 4 0xba828271a0514390)) = box27759_3_gram0_run0 := by decide +kernel

private theorem box27759_3_gram0_run : box27759_3_start.bind (run row27759Orientation.signs 4 0xba828271a0514390) = box27759_3_gram0_run0 :=
  box27759_3_gram0_run0_eq

private def box27759_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram0_run0 0 0 8 9 (113378073571005) false).map Grid.toRows)
private def box27759_3_gram0_left : Option (Grid 12) := box27759_3_gram0_leftRows.map Grid.ofRows
private theorem box27759_3_gram0_left_eq : splitChild? row27759Orientation.signs box27759_3_gram0_run0 0 0 8 9 (113378073571005) false = box27759_3_gram0_left := by decide +kernel

private def box27759_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram0_run0 0 0 8 9 (113378073571005) true).map Grid.toRows)
private def box27759_3_gram0_right : Option (Grid 12) := box27759_3_gram0_rightRows.map Grid.ofRows
private theorem box27759_3_gram0_right_eq : splitChild? row27759Orientation.signs box27759_3_gram0_run0 0 0 8 9 (113378073571005) true = box27759_3_gram0_right := by decide +kernel

private def box27759_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183))).map Grid.toRows)
private def box27759_3_gram1_run0 : Option (Grid 12) := box27759_3_gram1_run0Rows.map Grid.ofRows
private theorem box27759_3_gram1_run0_eq : (box27759_3_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183)) = box27759_3_gram1_run0 := by decide +kernel

private theorem box27759_3_gram1_run : box27759_3_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183) = box27759_3_gram1_run0 :=
  box27759_3_gram1_run0_eq

private def box27759_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram1_run0 0 0 1 9 (139390212013102) false).map Grid.toRows)
private def box27759_3_gram1_left : Option (Grid 12) := box27759_3_gram1_leftRows.map Grid.ofRows
private theorem box27759_3_gram1_left_eq : splitChild? row27759Orientation.signs box27759_3_gram1_run0 0 0 1 9 (139390212013102) false = box27759_3_gram1_left := by decide +kernel

private def box27759_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram1_run0 0 0 1 9 (139390212013102) true).map Grid.toRows)
private def box27759_3_gram1_right : Option (Grid 12) := box27759_3_gram1_rightRows.map Grid.ofRows
private theorem box27759_3_gram1_right_eq : splitChild? row27759Orientation.signs box27759_3_gram1_run0 0 0 1 9 (139390212013102) true = box27759_3_gram1_right := by decide +kernel

private def box27759_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091))).map Grid.toRows)
private def box27759_3_gram2_run0 : Option (Grid 12) := box27759_3_gram2_run0Rows.map Grid.ofRows
private theorem box27759_3_gram2_run0_eq : (box27759_3_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091)) = box27759_3_gram2_run0 := by decide +kernel

private theorem box27759_3_gram2_run : box27759_3_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091) = box27759_3_gram2_run0 :=
  box27759_3_gram2_run0_eq

private def box27759_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram2_run0 0 0 8 9 (70530941051240) false).map Grid.toRows)
private def box27759_3_gram2_left : Option (Grid 12) := box27759_3_gram2_leftRows.map Grid.ofRows
private theorem box27759_3_gram2_left_eq : splitChild? row27759Orientation.signs box27759_3_gram2_run0 0 0 8 9 (70530941051240) false = box27759_3_gram2_left := by decide +kernel

private def box27759_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram2_run0 0 0 8 9 (70530941051240) true).map Grid.toRows)
private def box27759_3_gram2_right : Option (Grid 12) := box27759_3_gram2_rightRows.map Grid.ofRows
private theorem box27759_3_gram2_right_eq : splitChild? row27759Orientation.signs box27759_3_gram2_run0 0 0 8 9 (70530941051240) true = box27759_3_gram2_right := by decide +kernel

private def box27759_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183))).map Grid.toRows)
private def box27759_3_gram3_run0 : Option (Grid 12) := box27759_3_gram3_run0Rows.map Grid.ofRows
private theorem box27759_3_gram3_run0_eq : (box27759_3_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183)) = box27759_3_gram3_run0 := by decide +kernel

private theorem box27759_3_gram3_run : box27759_3_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183) = box27759_3_gram3_run0 :=
  box27759_3_gram3_run0_eq

def box27759_3_gram3 : Tree 12 := .close 6 0x41a5a495a9539541a9839183
private theorem box27759_3_gram3_checked : box27759_3_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram3_run (by decide +kernel)

private def box27759_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram2_right.bind (run row27759Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27759_3_gram4_run0 : Option (Grid 12) := box27759_3_gram4_run0Rows.map Grid.ofRows
private theorem box27759_3_gram4_run0_eq : (box27759_3_gram2_right.bind (run row27759Orientation.signs 1 0xb083)) = box27759_3_gram4_run0 := by decide +kernel

private theorem box27759_3_gram4_run : box27759_3_gram2_right.bind (run row27759Orientation.signs 1 0xb083) = box27759_3_gram4_run0 :=
  box27759_3_gram4_run0_eq

private def box27759_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram4_run0 0 0 1 9 (106452504636530) false).map Grid.toRows)
private def box27759_3_gram4_left : Option (Grid 12) := box27759_3_gram4_leftRows.map Grid.ofRows
private theorem box27759_3_gram4_left_eq : splitChild? row27759Orientation.signs box27759_3_gram4_run0 0 0 1 9 (106452504636530) false = box27759_3_gram4_left := by decide +kernel

private def box27759_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram4_run0 0 0 1 9 (106452504636530) true).map Grid.toRows)
private def box27759_3_gram4_right : Option (Grid 12) := box27759_3_gram4_rightRows.map Grid.ofRows
private theorem box27759_3_gram4_right_eq : splitChild? row27759Orientation.signs box27759_3_gram4_run0 0 0 1 9 (106452504636530) true = box27759_3_gram4_right := by decide +kernel

private def box27759_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541))).map Grid.toRows)
private def box27759_3_gram5_run0 : Option (Grid 12) := box27759_3_gram5_run0Rows.map Grid.ofRows
private theorem box27759_3_gram5_run0_eq : (box27759_3_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541)) = box27759_3_gram5_run0 := by decide +kernel

private theorem box27759_3_gram5_run : box27759_3_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541) = box27759_3_gram5_run0 :=
  box27759_3_gram5_run0_eq

def box27759_3_gram5 : Tree 12 := .close 12 0x50b9b5a88593b083ba739053859173918091509197419541
private theorem box27759_3_gram5_checked : box27759_3_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram5_run (by decide +kernel)

private def box27759_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram4_right.bind (run row27759Orientation.signs 12 0xba828271a95353414031b490a098a9534391509195419031))).map Grid.toRows)
private def box27759_3_gram6_run0 : Option (Grid 12) := box27759_3_gram6_run0Rows.map Grid.ofRows
private theorem box27759_3_gram6_run0_eq : (box27759_3_gram4_right.bind (run row27759Orientation.signs 12 0xba828271a95353414031b490a098a9534391509195419031)) = box27759_3_gram6_run0 := by decide +kernel

private theorem box27759_3_gram6_run : box27759_3_gram4_right.bind (run row27759Orientation.signs 12 0xba828271a95353414031b490a098a9534391509195419031) = box27759_3_gram6_run0 :=
  box27759_3_gram6_run0_eq

private def box27759_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram6_run0 0 0 8 9 (91954507311122) false).map Grid.toRows)
private def box27759_3_gram6_left : Option (Grid 12) := box27759_3_gram6_leftRows.map Grid.ofRows
private theorem box27759_3_gram6_left_eq : splitChild? row27759Orientation.signs box27759_3_gram6_run0 0 0 8 9 (91954507311122) false = box27759_3_gram6_left := by decide +kernel

private def box27759_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram6_run0 0 0 8 9 (91954507311122) true).map Grid.toRows)
private def box27759_3_gram6_right : Option (Grid 12) := box27759_3_gram6_rightRows.map Grid.ofRows
private theorem box27759_3_gram6_right_eq : splitChild? row27759Orientation.signs box27759_3_gram6_run0 0 0 8 9 (91954507311122) true = box27759_3_gram6_right := by decide +kernel

private def box27759_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05150414031a43043b9b398a095a48585938493a983))).map Grid.toRows)
private def box27759_3_gram7_run0 : Option (Grid 12) := box27759_3_gram7_run0Rows.map Grid.ofRows
private theorem box27759_3_gram7_run0_eq : (box27759_3_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05150414031a43043b9b398a095a48585938493a983)) = box27759_3_gram7_run0 := by decide +kernel

private theorem box27759_3_gram7_run : box27759_3_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05150414031a43043b9b398a095a48585938493a983) = box27759_3_gram7_run0 :=
  box27759_3_gram7_run0_eq

def box27759_3_gram7 : Tree 12 := .close 14 0x40a3a453a043a05150414031a43043b9b398a095a48585938493a983
private theorem box27759_3_gram7_checked : box27759_3_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram7_run (by decide +kernel)

private def box27759_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593))).map Grid.toRows)
private def box27759_3_gram8_run0 : Option (Grid 12) := box27759_3_gram8_run0Rows.map Grid.ofRows
private theorem box27759_3_gram8_run0_eq : (box27759_3_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593)) = box27759_3_gram8_run0 := by decide +kernel

private theorem box27759_3_gram8_run : box27759_3_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593) = box27759_3_gram8_run0 :=
  box27759_3_gram8_run0_eq

def box27759_3_gram8 : Tree 12 := .close 7 0x5431435053b943b9b5a8b3988593
private theorem box27759_3_gram8_checked : box27759_3_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram8_run (by decide +kernel)

def box27759_3_gram6 : Tree 12 := .split 12 0xba828271a95353414031b490a098a9534391509195419031 8 9 (91954507311122) box27759_3_gram7 box27759_3_gram8
private theorem box27759_3_gram6_checked : box27759_3_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram6_run box27759_3_gram6_left_eq box27759_3_gram6_right_eq box27759_3_gram7_checked box27759_3_gram8_checked

def box27759_3_gram4 : Tree 12 := .split 1 0xb083 1 9 (106452504636530) box27759_3_gram5 box27759_3_gram6
private theorem box27759_3_gram4_checked : box27759_3_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram4_run box27759_3_gram4_left_eq box27759_3_gram4_right_eq box27759_3_gram5_checked box27759_3_gram6_checked

def box27759_3_gram2 : Tree 12 := .split 3 0x803181938091 8 9 (70530941051240) box27759_3_gram3 box27759_3_gram4
private theorem box27759_3_gram2_checked : box27759_3_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram2_run box27759_3_gram2_left_eq box27759_3_gram2_right_eq box27759_3_gram3_checked box27759_3_gram4_checked

private def box27759_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram1_right.bind (run row27759Orientation.signs 1 0xb193))).map Grid.toRows)
private def box27759_3_gram9_run0 : Option (Grid 12) := box27759_3_gram9_run0Rows.map Grid.ofRows
private theorem box27759_3_gram9_run0_eq : (box27759_3_gram1_right.bind (run row27759Orientation.signs 1 0xb193)) = box27759_3_gram9_run0 := by decide +kernel

private theorem box27759_3_gram9_run : box27759_3_gram1_right.bind (run row27759Orientation.signs 1 0xb193) = box27759_3_gram9_run0 :=
  box27759_3_gram9_run0_eq

private def box27759_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram9_run0 0 0 8 9 (67434296973385) false).map Grid.toRows)
private def box27759_3_gram9_left : Option (Grid 12) := box27759_3_gram9_leftRows.map Grid.ofRows
private theorem box27759_3_gram9_left_eq : splitChild? row27759Orientation.signs box27759_3_gram9_run0 0 0 8 9 (67434296973385) false = box27759_3_gram9_left := by decide +kernel

private def box27759_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram9_run0 0 0 8 9 (67434296973385) true).map Grid.toRows)
private def box27759_3_gram9_right : Option (Grid 12) := box27759_3_gram9_rightRows.map Grid.ofRows
private theorem box27759_3_gram9_right_eq : splitChild? row27759Orientation.signs box27759_3_gram9_run0 0 0 8 9 (67434296973385) true = box27759_3_gram9_right := by decide +kernel

private def box27759_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram9_left.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b39843a5a495a953b490b0988093a983))).map Grid.toRows)
private def box27759_3_gram10_run0 : Option (Grid 12) := box27759_3_gram10_run0Rows.map Grid.ofRows
private theorem box27759_3_gram10_run0_eq : (box27759_3_gram9_left.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b39843a5a495a953b490b0988093a983)) = box27759_3_gram10_run0 := by decide +kernel

private theorem box27759_3_gram10_run : box27759_3_gram9_left.bind (run row27759Orientation.signs 14 0x41a5a495a195a953534143b9b39843a5a495a953b490b0988093a983) = box27759_3_gram10_run0 :=
  box27759_3_gram10_run0_eq

def box27759_3_gram10 : Tree 12 := .close 14 0x41a5a495a195a953534143b9b39843a5a495a953b490b0988093a983
private theorem box27759_3_gram10_checked : box27759_3_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram10_run (by decide +kernel)

private def box27759_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram9_right.bind (run row27759Orientation.signs 1 0xb531))).map Grid.toRows)
private def box27759_3_gram11_run0 : Option (Grid 12) := box27759_3_gram11_run0Rows.map Grid.ofRows
private theorem box27759_3_gram11_run0_eq : (box27759_3_gram9_right.bind (run row27759Orientation.signs 1 0xb531)) = box27759_3_gram11_run0 := by decide +kernel

private theorem box27759_3_gram11_run : box27759_3_gram9_right.bind (run row27759Orientation.signs 1 0xb531) = box27759_3_gram11_run0 :=
  box27759_3_gram11_run0_eq

private def box27759_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram11_run0 0 0 1 9 (172327919389673) false).map Grid.toRows)
private def box27759_3_gram11_left : Option (Grid 12) := box27759_3_gram11_leftRows.map Grid.ofRows
private theorem box27759_3_gram11_left_eq : splitChild? row27759Orientation.signs box27759_3_gram11_run0 0 0 1 9 (172327919389673) false = box27759_3_gram11_left := by decide +kernel

private def box27759_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram11_run0 0 0 1 9 (172327919389673) true).map Grid.toRows)
private def box27759_3_gram11_right : Option (Grid 12) := box27759_3_gram11_rightRows.map Grid.ofRows
private theorem box27759_3_gram11_right_eq : splitChild? row27759Orientation.signs box27759_3_gram11_run0 0 0 1 9 (172327919389673) true = box27759_3_gram11_right := by decide +kernel

private def box27759_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram11_left.bind (run row27759Orientation.signs 5 0x53418093439195419031))).map Grid.toRows)
private def box27759_3_gram12_run0 : Option (Grid 12) := box27759_3_gram12_run0Rows.map Grid.ofRows
private theorem box27759_3_gram12_run0_eq : (box27759_3_gram11_left.bind (run row27759Orientation.signs 5 0x53418093439195419031)) = box27759_3_gram12_run0 := by decide +kernel

private theorem box27759_3_gram12_run : box27759_3_gram11_left.bind (run row27759Orientation.signs 5 0x53418093439195419031) = box27759_3_gram12_run0 :=
  box27759_3_gram12_run0_eq

private def box27759_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram12_run0 0 0 8 9 (90406185272195) false).map Grid.toRows)
private def box27759_3_gram12_left : Option (Grid 12) := box27759_3_gram12_leftRows.map Grid.ofRows
private theorem box27759_3_gram12_left_eq : splitChild? row27759Orientation.signs box27759_3_gram12_run0 0 0 8 9 (90406185272195) false = box27759_3_gram12_left := by decide +kernel

private def box27759_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram12_run0 0 0 8 9 (90406185272195) true).map Grid.toRows)
private def box27759_3_gram12_right : Option (Grid 12) := box27759_3_gram12_rightRows.map Grid.ofRows
private theorem box27759_3_gram12_right_eq : splitChild? row27759Orientation.signs box27759_3_gram12_run0 0 0 8 9 (90406185272195) true = box27759_3_gram12_right := by decide +kernel

private def box27759_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_3_gram13_run0 : Option (Grid 12) := box27759_3_gram13_run0Rows.map Grid.ofRows
private theorem box27759_3_gram13_run0_eq : (box27759_3_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_3_gram13_run0 := by decide +kernel

private theorem box27759_3_gram13_run : box27759_3_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_3_gram13_run0 :=
  box27759_3_gram13_run0_eq

def box27759_3_gram13 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_3_gram13_checked : box27759_3_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram13_run (by decide +kernel)

private def box27759_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram12_right.bind (run row27759Orientation.signs 17 0x40a9a9b8a098a954a453ba43a051b490a485a183b08384918031b398859381938490))).map Grid.toRows)
private def box27759_3_gram14_run0 : Option (Grid 12) := box27759_3_gram14_run0Rows.map Grid.ofRows
private theorem box27759_3_gram14_run0_eq : (box27759_3_gram12_right.bind (run row27759Orientation.signs 17 0x40a9a9b8a098a954a453ba43a051b490a485a183b08384918031b398859381938490)) = box27759_3_gram14_run0 := by decide +kernel

private theorem box27759_3_gram14_run : box27759_3_gram12_right.bind (run row27759Orientation.signs 17 0x40a9a9b8a098a954a453ba43a051b490a485a183b08384918031b398859381938490) = box27759_3_gram14_run0 :=
  box27759_3_gram14_run0_eq

def box27759_3_gram14 : Tree 12 := .close 17 0x40a9a9b8a098a954a453ba43a051b490a485a183b08384918031b398859381938490
private theorem box27759_3_gram14_checked : box27759_3_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram14_run (by decide +kernel)

def box27759_3_gram12 : Tree 12 := .split 5 0x53418093439195419031 8 9 (90406185272195) box27759_3_gram13 box27759_3_gram14
private theorem box27759_3_gram12_checked : box27759_3_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram12_run box27759_3_gram12_left_eq box27759_3_gram12_right_eq box27759_3_gram13_checked box27759_3_gram14_checked

private def box27759_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram11_right.bind (run row27759Orientation.signs 4 0xb493439195419031))).map Grid.toRows)
private def box27759_3_gram15_run0 : Option (Grid 12) := box27759_3_gram15_run0Rows.map Grid.ofRows
private theorem box27759_3_gram15_run0_eq : (box27759_3_gram11_right.bind (run row27759Orientation.signs 4 0xb493439195419031)) = box27759_3_gram15_run0 := by decide +kernel

private theorem box27759_3_gram15_run : box27759_3_gram11_right.bind (run row27759Orientation.signs 4 0xb493439195419031) = box27759_3_gram15_run0 :=
  box27759_3_gram15_run0_eq

private def box27759_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram15_run0 0 0 8 9 (90406185272195) false).map Grid.toRows)
private def box27759_3_gram15_left : Option (Grid 12) := box27759_3_gram15_leftRows.map Grid.ofRows
private theorem box27759_3_gram15_left_eq : splitChild? row27759Orientation.signs box27759_3_gram15_run0 0 0 8 9 (90406185272195) false = box27759_3_gram15_left := by decide +kernel

private def box27759_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram15_run0 0 0 8 9 (90406185272195) true).map Grid.toRows)
private def box27759_3_gram15_right : Option (Grid 12) := box27759_3_gram15_rightRows.map Grid.ofRows
private theorem box27759_3_gram15_right_eq : splitChild? row27759Orientation.signs box27759_3_gram15_run0 0 0 8 9 (90406185272195) true = box27759_3_gram15_right := by decide +kernel

private def box27759_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram15_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983))).map Grid.toRows)
private def box27759_3_gram16_run0 : Option (Grid 12) := box27759_3_gram16_run0Rows.map Grid.ofRows
private theorem box27759_3_gram16_run0_eq : (box27759_3_gram15_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983)) = box27759_3_gram16_run0 := by decide +kernel

private theorem box27759_3_gram16_run : box27759_3_gram15_left.bind (run row27759Orientation.signs 5 0xb490b083b3988093a983) = box27759_3_gram16_run0 :=
  box27759_3_gram16_run0_eq

private def box27759_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram16_run0 0 0 1 9 (188796773077959) false).map Grid.toRows)
private def box27759_3_gram16_left : Option (Grid 12) := box27759_3_gram16_leftRows.map Grid.ofRows
private theorem box27759_3_gram16_left_eq : splitChild? row27759Orientation.signs box27759_3_gram16_run0 0 0 1 9 (188796773077959) false = box27759_3_gram16_left := by decide +kernel

private def box27759_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram16_run0 0 0 1 9 (188796773077959) true).map Grid.toRows)
private def box27759_3_gram16_right : Option (Grid 12) := box27759_3_gram16_rightRows.map Grid.ofRows
private theorem box27759_3_gram16_right_eq : splitChild? row27759Orientation.signs box27759_3_gram16_run0 0 0 1 9 (188796773077959) true = box27759_3_gram16_right := by decide +kernel

private def box27759_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_3_gram17_run0 : Option (Grid 12) := box27759_3_gram17_run0Rows.map Grid.ofRows
private theorem box27759_3_gram17_run0_eq : (box27759_3_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_3_gram17_run0 := by decide +kernel

private theorem box27759_3_gram17_run : box27759_3_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_3_gram17_run0 :=
  box27759_3_gram17_run0_eq

def box27759_3_gram17 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_3_gram17_checked : box27759_3_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram17_run (by decide +kernel)

private def box27759_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram16_right.bind (run row27759Orientation.signs 9 0x543153b9b5a84395b5938593ba4343919541))).map Grid.toRows)
private def box27759_3_gram18_run0 : Option (Grid 12) := box27759_3_gram18_run0Rows.map Grid.ofRows
private theorem box27759_3_gram18_run0_eq : (box27759_3_gram16_right.bind (run row27759Orientation.signs 9 0x543153b9b5a84395b5938593ba4343919541)) = box27759_3_gram18_run0 := by decide +kernel

private theorem box27759_3_gram18_run : box27759_3_gram16_right.bind (run row27759Orientation.signs 9 0x543153b9b5a84395b5938593ba4343919541) = box27759_3_gram18_run0 :=
  box27759_3_gram18_run0_eq

def box27759_3_gram18 : Tree 12 := .close 9 0x543153b9b5a84395b5938593ba4343919541
private theorem box27759_3_gram18_checked : box27759_3_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram18_run (by decide +kernel)

def box27759_3_gram16 : Tree 12 := .split 5 0xb490b083b3988093a983 1 9 (188796773077959) box27759_3_gram17 box27759_3_gram18
private theorem box27759_3_gram16_checked : box27759_3_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram16_run box27759_3_gram16_left_eq box27759_3_gram16_right_eq box27759_3_gram17_checked box27759_3_gram18_checked

private def box27759_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram15_right.bind (run row27759Orientation.signs 17 0xa593a9535341a94043a9a9b8a098a954a453ba43a451b490a183b083b39881938093))).map Grid.toRows)
private def box27759_3_gram19_run0 : Option (Grid 12) := box27759_3_gram19_run0Rows.map Grid.ofRows
private theorem box27759_3_gram19_run0_eq : (box27759_3_gram15_right.bind (run row27759Orientation.signs 17 0xa593a9535341a94043a9a9b8a098a954a453ba43a451b490a183b083b39881938093)) = box27759_3_gram19_run0 := by decide +kernel

private theorem box27759_3_gram19_run : box27759_3_gram15_right.bind (run row27759Orientation.signs 17 0xa593a9535341a94043a9a9b8a098a954a453ba43a451b490a183b083b39881938093) = box27759_3_gram19_run0 :=
  box27759_3_gram19_run0_eq

def box27759_3_gram19 : Tree 12 := .close 17 0xa593a9535341a94043a9a9b8a098a954a453ba43a451b490a183b083b39881938093
private theorem box27759_3_gram19_checked : box27759_3_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram19_run (by decide +kernel)

def box27759_3_gram15 : Tree 12 := .split 4 0xb493439195419031 8 9 (90406185272195) box27759_3_gram16 box27759_3_gram19
private theorem box27759_3_gram15_checked : box27759_3_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram15_run box27759_3_gram15_left_eq box27759_3_gram15_right_eq box27759_3_gram16_checked box27759_3_gram19_checked

def box27759_3_gram11 : Tree 12 := .split 1 0xb531 1 9 (172327919389673) box27759_3_gram12 box27759_3_gram15
private theorem box27759_3_gram11_checked : box27759_3_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram11_run box27759_3_gram11_left_eq box27759_3_gram11_right_eq box27759_3_gram12_checked box27759_3_gram15_checked

def box27759_3_gram9 : Tree 12 := .split 1 0xb193 8 9 (67434296973385) box27759_3_gram10 box27759_3_gram11
private theorem box27759_3_gram9_checked : box27759_3_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram9_run box27759_3_gram9_left_eq box27759_3_gram9_right_eq box27759_3_gram10_checked box27759_3_gram11_checked

def box27759_3_gram1 : Tree 12 := .split 5 0xb083b3988093a9839183 1 9 (139390212013102) box27759_3_gram2 box27759_3_gram9
private theorem box27759_3_gram1_checked : box27759_3_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram1_run box27759_3_gram1_left_eq box27759_3_gram1_right_eq box27759_3_gram2_checked box27759_3_gram9_checked

private theorem box27759_3_gram20_run : box27759_3_gram0_right.bind (run row27759Orientation.signs 0 0x0) = box27759_3_gram0_right :=
  run_from_zero row27759Orientation.signs 0 box27759_3_gram0_right

private def box27759_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram0_right 0 0 1 9 (127870119625585) false).map Grid.toRows)
private def box27759_3_gram20_left : Option (Grid 12) := box27759_3_gram20_leftRows.map Grid.ofRows
private theorem box27759_3_gram20_left_eq : splitChild? row27759Orientation.signs box27759_3_gram0_right 0 0 1 9 (127870119625585) false = box27759_3_gram20_left := by decide +kernel

private def box27759_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram0_right 0 0 1 9 (127870119625585) true).map Grid.toRows)
private def box27759_3_gram20_right : Option (Grid 12) := box27759_3_gram20_rightRows.map Grid.ofRows
private theorem box27759_3_gram20_right_eq : splitChild? row27759Orientation.signs box27759_3_gram0_right 0 0 1 9 (127870119625585) true = box27759_3_gram20_right := by decide +kernel

private def box27759_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram20_left.bind (run row27759Orientation.signs 8 0xb5818593b193b3849184849343919841))).map Grid.toRows)
private def box27759_3_gram21_run0 : Option (Grid 12) := box27759_3_gram21_run0Rows.map Grid.ofRows
private theorem box27759_3_gram21_run0_eq : (box27759_3_gram20_left.bind (run row27759Orientation.signs 8 0xb5818593b193b3849184849343919841)) = box27759_3_gram21_run0 := by decide +kernel

private theorem box27759_3_gram21_run : box27759_3_gram20_left.bind (run row27759Orientation.signs 8 0xb5818593b193b3849184849343919841) = box27759_3_gram21_run0 :=
  box27759_3_gram21_run0_eq

private def box27759_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram21_run0 0 0 8 9 (153449673797184) false).map Grid.toRows)
private def box27759_3_gram21_left : Option (Grid 12) := box27759_3_gram21_leftRows.map Grid.ofRows
private theorem box27759_3_gram21_left_eq : splitChild? row27759Orientation.signs box27759_3_gram21_run0 0 0 8 9 (153449673797184) false = box27759_3_gram21_left := by decide +kernel

private def box27759_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram21_run0 0 0 8 9 (153449673797184) true).map Grid.toRows)
private def box27759_3_gram21_right : Option (Grid 12) := box27759_3_gram21_rightRows.map Grid.ofRows
private theorem box27759_3_gram21_right_eq : splitChild? row27759Orientation.signs box27759_3_gram21_run0 0 0 8 9 (153449673797184) true = box27759_3_gram21_right := by decide +kernel

private def box27759_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram21_left.bind (run row27759Orientation.signs 8 0x7194917497b4b48173b8b398b198a485))).map Grid.toRows)
private def box27759_3_gram22_run0 : Option (Grid 12) := box27759_3_gram22_run0Rows.map Grid.ofRows
private theorem box27759_3_gram22_run0_eq : (box27759_3_gram21_left.bind (run row27759Orientation.signs 8 0x7194917497b4b48173b8b398b198a485)) = box27759_3_gram22_run0 := by decide +kernel

private theorem box27759_3_gram22_run : box27759_3_gram21_left.bind (run row27759Orientation.signs 8 0x7194917497b4b48173b8b398b198a485) = box27759_3_gram22_run0 :=
  box27759_3_gram22_run0_eq

private def box27759_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram22_run0 0 0 1 9 (91036009213417) false).map Grid.toRows)
private def box27759_3_gram22_left : Option (Grid 12) := box27759_3_gram22_leftRows.map Grid.ofRows
private theorem box27759_3_gram22_left_eq : splitChild? row27759Orientation.signs box27759_3_gram22_run0 0 0 1 9 (91036009213417) false = box27759_3_gram22_left := by decide +kernel

private def box27759_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram22_run0 0 0 1 9 (91036009213417) true).map Grid.toRows)
private def box27759_3_gram22_right : Option (Grid 12) := box27759_3_gram22_rightRows.map Grid.ofRows
private theorem box27759_3_gram22_right_eq : splitChild? row27759Orientation.signs box27759_3_gram22_run0 0 0 1 9 (91036009213417) true = box27759_3_gram22_right := by decide +kernel

private def box27759_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram22_left.bind (run row27759Orientation.signs 7 0x41a5a18484938193a48343914371))).map Grid.toRows)
private def box27759_3_gram23_run0 : Option (Grid 12) := box27759_3_gram23_run0Rows.map Grid.ofRows
private theorem box27759_3_gram23_run0_eq : (box27759_3_gram22_left.bind (run row27759Orientation.signs 7 0x41a5a18484938193a48343914371)) = box27759_3_gram23_run0 := by decide +kernel

private theorem box27759_3_gram23_run : box27759_3_gram22_left.bind (run row27759Orientation.signs 7 0x41a5a18484938193a48343914371) = box27759_3_gram23_run0 :=
  box27759_3_gram23_run0_eq

def box27759_3_gram23 : Tree 12 := .close 7 0x41a5a18484938193a48343914371
private theorem box27759_3_gram23_checked : box27759_3_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram23_run (by decide +kernel)

private def box27759_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram22_right.bind (run row27759Orientation.signs 9 0x93b8b395b593b5a88593ba73739197419541))).map Grid.toRows)
private def box27759_3_gram24_run0 : Option (Grid 12) := box27759_3_gram24_run0Rows.map Grid.ofRows
private theorem box27759_3_gram24_run0_eq : (box27759_3_gram22_right.bind (run row27759Orientation.signs 9 0x93b8b395b593b5a88593ba73739197419541)) = box27759_3_gram24_run0 := by decide +kernel

private theorem box27759_3_gram24_run : box27759_3_gram22_right.bind (run row27759Orientation.signs 9 0x93b8b395b593b5a88593ba73739197419541) = box27759_3_gram24_run0 :=
  box27759_3_gram24_run0_eq

def box27759_3_gram24 : Tree 12 := .close 9 0x93b8b395b593b5a88593ba73739197419541
private theorem box27759_3_gram24_checked : box27759_3_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram24_run (by decide +kernel)

def box27759_3_gram22 : Tree 12 := .split 8 0x7194917497b4b48173b8b398b198a485 1 9 (91036009213417) box27759_3_gram23 box27759_3_gram24
private theorem box27759_3_gram22_checked : box27759_3_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram22_run box27759_3_gram22_left_eq box27759_3_gram22_right_eq box27759_3_gram23_checked box27759_3_gram24_checked

private def box27759_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram21_right.bind (run row27759Orientation.signs 20 0xb5a8b5979784b59385938493ba737391439197419541534173b843b8b39871949784758491848493))).map Grid.toRows)
private def box27759_3_gram25_run0 : Option (Grid 12) := box27759_3_gram25_run0Rows.map Grid.ofRows
private theorem box27759_3_gram25_run0_eq : (box27759_3_gram21_right.bind (run row27759Orientation.signs 20 0xb5a8b5979784b59385938493ba737391439197419541534173b843b8b39871949784758491848493)) = box27759_3_gram25_run0 := by decide +kernel

private theorem box27759_3_gram25_run : box27759_3_gram21_right.bind (run row27759Orientation.signs 20 0xb5a8b5979784b59385938493ba737391439197419541534173b843b8b39871949784758491848493) = box27759_3_gram25_run0 :=
  box27759_3_gram25_run0_eq

def box27759_3_gram25 : Tree 12 := .close 20 0xb5a8b5979784b59385938493ba737391439197419541534173b843b8b39871949784758491848493
private theorem box27759_3_gram25_checked : box27759_3_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram25_run (by decide +kernel)

def box27759_3_gram21 : Tree 12 := .split 8 0xb5818593b193b3849184849343919841 8 9 (153449673797184) box27759_3_gram22 box27759_3_gram25
private theorem box27759_3_gram21_checked : box27759_3_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram21_run box27759_3_gram21_left_eq box27759_3_gram21_right_eq box27759_3_gram22_checked box27759_3_gram25_checked

private theorem box27759_3_gram26_run : box27759_3_gram20_right.bind (run row27759Orientation.signs 0 0x0) = box27759_3_gram20_right :=
  run_from_zero row27759Orientation.signs 0 box27759_3_gram20_right

private def box27759_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram20_right 0 0 8 9 (159321850168625) false).map Grid.toRows)
private def box27759_3_gram26_left : Option (Grid 12) := box27759_3_gram26_leftRows.map Grid.ofRows
private theorem box27759_3_gram26_left_eq : splitChild? row27759Orientation.signs box27759_3_gram20_right 0 0 8 9 (159321850168625) false = box27759_3_gram26_left := by decide +kernel

private def box27759_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram20_right 0 0 8 9 (159321850168625) true).map Grid.toRows)
private def box27759_3_gram26_right : Option (Grid 12) := box27759_3_gram26_rightRows.map Grid.ofRows
private theorem box27759_3_gram26_right_eq : splitChild? row27759Orientation.signs box27759_3_gram20_right 0 0 8 9 (159321850168625) true = box27759_3_gram26_right := by decide +kernel

private def box27759_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593))).map Grid.toRows)
private def box27759_3_gram27_run0 : Option (Grid 12) := box27759_3_gram27_run0Rows.map Grid.ofRows
private theorem box27759_3_gram27_run0_eq : (box27759_3_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593)) = box27759_3_gram27_run0 := by decide +kernel

private theorem box27759_3_gram27_run : box27759_3_gram26_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593) = box27759_3_gram27_run0 :=
  box27759_3_gram27_run0_eq

private def box27759_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram27_run0 0 0 1 9 (166567873195915) false).map Grid.toRows)
private def box27759_3_gram27_left : Option (Grid 12) := box27759_3_gram27_leftRows.map Grid.ofRows
private theorem box27759_3_gram27_left_eq : splitChild? row27759Orientation.signs box27759_3_gram27_run0 0 0 1 9 (166567873195915) false = box27759_3_gram27_left := by decide +kernel

private def box27759_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram27_run0 0 0 1 9 (166567873195915) true).map Grid.toRows)
private def box27759_3_gram27_right : Option (Grid 12) := box27759_3_gram27_rightRows.map Grid.ofRows
private theorem box27759_3_gram27_right_eq : splitChild? row27759Orientation.signs box27759_3_gram27_run0 0 0 1 9 (166567873195915) true = box27759_3_gram27_right := by decide +kernel

private def box27759_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram27_left.bind (run row27759Orientation.signs 20 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a183a4535341a4858593b193819343919541))).map Grid.toRows)
private def box27759_3_gram28_run0 : Option (Grid 12) := box27759_3_gram28_run0Rows.map Grid.ofRows
private theorem box27759_3_gram28_run0_eq : (box27759_3_gram27_left.bind (run row27759Orientation.signs 20 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a183a4535341a4858593b193819343919541)) = box27759_3_gram28_run0 := by decide +kernel

private theorem box27759_3_gram28_run : box27759_3_gram27_left.bind (run row27759Orientation.signs 20 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a183a4535341a4858593b193819343919541) = box27759_3_gram28_run0 :=
  box27759_3_gram28_run0_eq

def box27759_3_gram28 : Tree 12 := .close 20 0x91b8b1a8b1a7ba93a193a953a781ba71a941a954a154a183a4535341a4858593b193819343919541
private theorem box27759_3_gram28_checked : box27759_3_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram28_run (by decide +kernel)

private def box27759_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram27_right.bind (run row27759Orientation.signs 12 0xa9b8ba93a953ba71a941b198a954a154b1938193a4534391))).map Grid.toRows)
private def box27759_3_gram29_run0 : Option (Grid 12) := box27759_3_gram29_run0Rows.map Grid.ofRows
private theorem box27759_3_gram29_run0_eq : (box27759_3_gram27_right.bind (run row27759Orientation.signs 12 0xa9b8ba93a953ba71a941b198a954a154b1938193a4534391)) = box27759_3_gram29_run0 := by decide +kernel

private theorem box27759_3_gram29_run : box27759_3_gram27_right.bind (run row27759Orientation.signs 12 0xa9b8ba93a953ba71a941b198a954a154b1938193a4534391) = box27759_3_gram29_run0 :=
  box27759_3_gram29_run0_eq

def box27759_3_gram29 : Tree 12 := .close 12 0xa9b8ba93a953ba71a941b198a954a154b1938193a4534391
private theorem box27759_3_gram29_checked : box27759_3_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram29_run (by decide +kernel)

def box27759_3_gram27 : Tree 12 := .split 5 0xa4858490a9b8b3988593 1 9 (166567873195915) box27759_3_gram28 box27759_3_gram29
private theorem box27759_3_gram27_checked : box27759_3_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box27759_3_gram27_run box27759_3_gram27_left_eq box27759_3_gram27_right_eq box27759_3_gram28_checked box27759_3_gram29_checked

private def box27759_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram26_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490))).map Grid.toRows)
private def box27759_3_gram30_run0 : Option (Grid 12) := box27759_3_gram30_run0Rows.map Grid.ofRows
private theorem box27759_3_gram30_run0_eq : (box27759_3_gram26_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490)) = box27759_3_gram30_run0 := by decide +kernel

private theorem box27759_3_gram30_run : box27759_3_gram26_right.bind (run row27759Orientation.signs 5 0x97b8b398a48585938490) = box27759_3_gram30_run0 :=
  box27759_3_gram30_run0_eq

private def box27759_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram30_run0 0 0 1 9 (166567873195915) false).map Grid.toRows)
private def box27759_3_gram30_left : Option (Grid 12) := box27759_3_gram30_leftRows.map Grid.ofRows
private theorem box27759_3_gram30_left_eq : splitChild? row27759Orientation.signs box27759_3_gram30_run0 0 0 1 9 (166567873195915) false = box27759_3_gram30_left := by decide +kernel

private def box27759_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_3_gram30_run0 0 0 1 9 (166567873195915) true).map Grid.toRows)
private def box27759_3_gram30_right : Option (Grid 12) := box27759_3_gram30_rightRows.map Grid.ofRows
private theorem box27759_3_gram30_right_eq : splitChild? row27759Orientation.signs box27759_3_gram30_run0 0 0 1 9 (166567873195915) true = box27759_3_gram30_right := by decide +kernel

private def box27759_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram30_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba719841a984a1548193a453b197a4858593b19343919541))).map Grid.toRows)
private def box27759_3_gram31_run0 : Option (Grid 12) := box27759_3_gram31_run0Rows.map Grid.ofRows
private theorem box27759_3_gram31_run0_eq : (box27759_3_gram30_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba719841a984a1548193a453b197a4858593b19343919541)) = box27759_3_gram31_run0 := by decide +kernel

private theorem box27759_3_gram31_run : box27759_3_gram30_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba719841a984a1548193a453b197a4858593b19343919541) = box27759_3_gram31_run0 :=
  box27759_3_gram31_run0_eq

def box27759_3_gram31 : Tree 12 := .close 14 0xa9b8a953ba719841a984a1548193a453b197a4858593b19343919541
private theorem box27759_3_gram31_checked : box27759_3_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27759_3_gram31_run (by decide +kernel)

private def box27759_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_3_gram30_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391))).map Grid.toRows)
private def box27759_3_gram32_run0 : Option (Grid 12) := box27759_3_gram32_run0Rows.map Grid.ofRows
private theorem box27759_3_gram32_run0_eq : (box27759_3_gram30_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391)) = box27759_3_gram32_run0 := by decide +kernel

private theorem box27759_3_gram32_run : box27759_3_gram30_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391) = box27759_3_gram32_run0 :=
  box27759_3_gram32_run0_eq

def box27759_3_gram32 : Tree 12 := .close 10 0x53a9a9b8a953ba71b197a984a154b193a4534391
private theorem box27759_3_gram32_checked : box27759_3_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27759_3_gram32_run (by decide +kernel)

def box27759_3_gram30 : Tree 12 := .split 5 0x97b8b398a48585938490 1 9 (166567873195915) box27759_3_gram31 box27759_3_gram32
private theorem box27759_3_gram30_checked : box27759_3_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram30_run box27759_3_gram30_left_eq box27759_3_gram30_right_eq box27759_3_gram31_checked box27759_3_gram32_checked

def box27759_3_gram26 : Tree 12 := .split 0 0x0 8 9 (159321850168625) box27759_3_gram27 box27759_3_gram30
private theorem box27759_3_gram26_checked : box27759_3_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram26_run box27759_3_gram26_left_eq box27759_3_gram26_right_eq box27759_3_gram27_checked box27759_3_gram30_checked

def box27759_3_gram20 : Tree 12 := .split 0 0x0 1 9 (127870119625585) box27759_3_gram21 box27759_3_gram26
private theorem box27759_3_gram20_checked : box27759_3_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_3_gram20_run box27759_3_gram20_left_eq box27759_3_gram20_right_eq box27759_3_gram21_checked box27759_3_gram26_checked

def box27759_3_gram0 : Tree 12 := .split 4 0xba828271a0514390 8 9 (113378073571005) box27759_3_gram1 box27759_3_gram20
private theorem box27759_3_gram0_checked : box27759_3_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_3_start = true :=
  Tree.checkToFrom_split_eq box27759_3_gram0_run box27759_3_gram0_left_eq box27759_3_gram0_right_eq box27759_3_gram1_checked box27759_3_gram20_checked

def box27759_3 : CoherenceTree 12 := .box box27759_3_gram0

theorem box27759_3_checked : box27759_3.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27759_3_gram0)
    box27759_3_start_eq box27759_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
