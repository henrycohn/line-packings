module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29512_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box29512_3_start : Option (Grid 12) := box29512_3_startRows.map Grid.ofRows
private theorem box29512_3_start_eq : (some (angleStart row29512Pattern row29512Cuts (204896190859312, 205265626766245))) = box29512_3_start := by decide +kernel

private def box29512_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_start.bind (run row29512Orientation.signs 12 0xa74021306320a98654a3a153a04342703270734071407310))).map Grid.toRows)
private def box29512_3_gram0_run0 : Option (Grid 12) := box29512_3_gram0_run0Rows.map Grid.ofRows
private theorem box29512_3_gram0_run0_eq : (box29512_3_start.bind (run row29512Orientation.signs 12 0xa74021306320a98654a3a153a04342703270734071407310)) = box29512_3_gram0_run0 := by decide +kernel

private theorem box29512_3_gram0_run : box29512_3_start.bind (run row29512Orientation.signs 12 0xa74021306320a98654a3a153a04342703270734071407310) = box29512_3_gram0_run0 :=
  box29512_3_gram0_run0_eq

private def box29512_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_run0 0 0 4 8 (-111046945961444) false).map Grid.toRows)
private def box29512_3_gram0_left : Option (Grid 12) := box29512_3_gram0_leftRows.map Grid.ofRows
private theorem box29512_3_gram0_left_eq : splitChild? row29512Orientation.signs box29512_3_gram0_run0 0 0 4 8 (-111046945961444) false = box29512_3_gram0_left := by decide +kernel

private def box29512_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_run0 0 0 4 8 (-111046945961444) true).map Grid.toRows)
private def box29512_3_gram0_right : Option (Grid 12) := box29512_3_gram0_rightRows.map Grid.ofRows
private theorem box29512_3_gram0_right_eq : splitChild? row29512Orientation.signs box29512_3_gram0_run0 0 0 4 8 (-111046945961444) true = box29512_3_gram0_right := by decide +kernel

private theorem box29512_3_gram1_run : box29512_3_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram0_left

private def box29512_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_left 0 0 0 8 (113378073571005) false).map Grid.toRows)
private def box29512_3_gram1_left : Option (Grid 12) := box29512_3_gram1_leftRows.map Grid.ofRows
private theorem box29512_3_gram1_left_eq : splitChild? row29512Orientation.signs box29512_3_gram0_left 0 0 0 8 (113378073571005) false = box29512_3_gram1_left := by decide +kernel

private def box29512_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_left 0 0 0 8 (113378073571005) true).map Grid.toRows)
private def box29512_3_gram1_right : Option (Grid 12) := box29512_3_gram1_rightRows.map Grid.ofRows
private theorem box29512_3_gram1_right_eq : splitChild? row29512Orientation.signs box29512_3_gram0_left 0 0 0 8 (113378073571005) true = box29512_3_gram1_right := by decide +kernel

private theorem box29512_3_gram2_run : box29512_3_gram1_left.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram1_left :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram1_left

private def box29512_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram1_left 0 0 4 8 (-158156286363845) false).map Grid.toRows)
private def box29512_3_gram2_left : Option (Grid 12) := box29512_3_gram2_leftRows.map Grid.ofRows
private theorem box29512_3_gram2_left_eq : splitChild? row29512Orientation.signs box29512_3_gram1_left 0 0 4 8 (-158156286363845) false = box29512_3_gram2_left := by decide +kernel

private def box29512_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram1_left 0 0 4 8 (-158156286363845) true).map Grid.toRows)
private def box29512_3_gram2_right : Option (Grid 12) := box29512_3_gram2_rightRows.map Grid.ofRows
private theorem box29512_3_gram2_right_eq : splitChild? row29512Orientation.signs box29512_3_gram1_left 0 0 4 8 (-158156286363845) true = box29512_3_gram2_right := by decide +kernel

private def box29512_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a0538053504154a0541054a85083834085a380438340))).map Grid.toRows)
private def box29512_3_gram3_run0 : Option (Grid 12) := box29512_3_gram3_run0Rows.map Grid.ofRows
private theorem box29512_3_gram3_run0_eq : (box29512_3_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a0538053504154a0541054a85083834085a380438340)) = box29512_3_gram3_run0 := by decide +kernel

private theorem box29512_3_gram3_run : box29512_3_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a0538053504154a0541054a85083834085a380438340) = box29512_3_gram3_run0 :=
  box29512_3_gram3_run0_eq

def box29512_3_gram3 : Tree 12 := .close 13 0x80a4a083a0538053504154a0541054a85083834085a380438340
private theorem box29512_3_gram3_checked : box29512_3_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram3_run (by decide +kernel)

private def box29512_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084))).map Grid.toRows)
private def box29512_3_gram4_run0 : Option (Grid 12) := box29512_3_gram4_run0Rows.map Grid.ofRows
private theorem box29512_3_gram4_run0_eq : (box29512_3_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084)) = box29512_3_gram4_run0 := by decide +kernel

private theorem box29512_3_gram4_run : box29512_3_gram2_right.bind (run row29512Orientation.signs 5 0x8470874087a4a740a084) = box29512_3_gram4_run0 :=
  box29512_3_gram4_run0_eq

def box29512_3_gram4 : Tree 12 := .close 5 0x8470874087a4a740a084
private theorem box29512_3_gram4_checked : box29512_3_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram4_run (by decide +kernel)

def box29512_3_gram2 : Tree 12 := .split 0 0x0 4 8 (-158156286363845) box29512_3_gram3 box29512_3_gram4
private theorem box29512_3_gram2_checked : box29512_3_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram2_run box29512_3_gram2_left_eq box29512_3_gram2_right_eq box29512_3_gram3_checked box29512_3_gram4_checked

private theorem box29512_3_gram5_run : box29512_3_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram1_right

private def box29512_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram1_right 0 0 4 8 (-158156286363845) false).map Grid.toRows)
private def box29512_3_gram5_left : Option (Grid 12) := box29512_3_gram5_leftRows.map Grid.ofRows
private theorem box29512_3_gram5_left_eq : splitChild? row29512Orientation.signs box29512_3_gram1_right 0 0 4 8 (-158156286363845) false = box29512_3_gram5_left := by decide +kernel

private def box29512_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram1_right 0 0 4 8 (-158156286363845) true).map Grid.toRows)
private def box29512_3_gram5_right : Option (Grid 12) := box29512_3_gram5_rightRows.map Grid.ofRows
private theorem box29512_3_gram5_right_eq : splitChild? row29512Orientation.signs box29512_3_gram1_right 0 0 4 8 (-158156286363845) true = box29512_3_gram5_right := by decide +kernel

private def box29512_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b3976385867287919781768196718761974073407140618581a4819485a37082a13280328374a283a253978176818761618581a4a17485a3948352836183908363858194a784837485a3948387a483748740))).map Grid.toRows)
private def box29512_3_gram6_run0 : Option (Grid 12) := box29512_3_gram6_run0Rows.map Grid.ofRows
private theorem box29512_3_gram6_run0_eq : (box29512_3_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b3976385867287919781768196718761974073407140618581a4819485a37082a13280328374a283a253978176818761618581a4a17485a3948352836183908363858194a784837485a3948387a483748740)) = box29512_3_gram6_run0 := by decide +kernel

private def box29512_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram6_run0.bind (run row29512Orientation.signs 11 0x63b996b7b39763858672879197817681967187619740))).map Grid.toRows)
private def box29512_3_gram6_run32 : Option (Grid 12) := box29512_3_gram6_run32Rows.map Grid.ofRows
private theorem box29512_3_gram6_run32_eq : (box29512_3_gram6_run0.bind (run row29512Orientation.signs 11 0x63b996b7b39763858672879197817681967187619740)) = box29512_3_gram6_run32 := by decide +kernel

private theorem box29512_3_gram6_run : box29512_3_gram5_left.bind (run row29512Orientation.signs 43 0x63b996b7b3976385867287919781768196718761974073407140618581a4819485a37082a13280328374a283a253978176818761618581a4a17485a3948352836183908363858194a784837485a3948387a483748740) = box29512_3_gram6_run32 :=
  run_from_eq row29512Orientation.signs 32 11 0x63b996b7b3976385867287919781768196718761974073407140618581a4819485a37082a13280328374a283a253978176818761618581a4a17485a3948352836183908363858194a784837485a3948387a483748740 box29512_3_gram6_run0_eq (box29512_3_gram6_run32_eq)

def box29512_3_gram6 : Tree 12 := .close 43 0x63b996b7b3976385867287919781768196718761974073407140618581a4819485a37082a13280328374a283a253978176818761618581a4a17485a3948352836183908363858194a784837485a3948387a483748740
private theorem box29512_3_gram6_checked : box29512_3_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram6_run (by decide +kernel)

private theorem box29512_3_gram7_run : box29512_3_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram5_right

private def box29512_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram5_right 0 0 0 8 (159321850168625) false).map Grid.toRows)
private def box29512_3_gram7_left : Option (Grid 12) := box29512_3_gram7_leftRows.map Grid.ofRows
private theorem box29512_3_gram7_left_eq : splitChild? row29512Orientation.signs box29512_3_gram5_right 0 0 0 8 (159321850168625) false = box29512_3_gram7_left := by decide +kernel

private def box29512_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram5_right 0 0 0 8 (159321850168625) true).map Grid.toRows)
private def box29512_3_gram7_right : Option (Grid 12) := box29512_3_gram7_rightRows.map Grid.ofRows
private theorem box29512_3_gram7_right_eq : splitChild? row29512Orientation.signs box29512_3_gram5_right 0 0 0 8 (159321850168625) true = box29512_3_gram7_right := by decide +kernel

private def box29512_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram7_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_3_gram8_run0 : Option (Grid 12) := box29512_3_gram8_run0Rows.map Grid.ofRows
private theorem box29512_3_gram8_run0_eq : (box29512_3_gram7_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_3_gram8_run0 := by decide +kernel

private theorem box29512_3_gram8_run : box29512_3_gram7_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_3_gram8_run0 :=
  box29512_3_gram8_run0_eq

private def box29512_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram8_run0 0 0 4 8 (-134601616162645) false).map Grid.toRows)
private def box29512_3_gram8_left : Option (Grid 12) := box29512_3_gram8_leftRows.map Grid.ofRows
private theorem box29512_3_gram8_left_eq : splitChild? row29512Orientation.signs box29512_3_gram8_run0 0 0 4 8 (-134601616162645) false = box29512_3_gram8_left := by decide +kernel

private def box29512_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram8_run0 0 0 4 8 (-134601616162645) true).map Grid.toRows)
private def box29512_3_gram8_right : Option (Grid 12) := box29512_3_gram8_rightRows.map Grid.ofRows
private theorem box29512_3_gram8_right_eq : splitChild? row29512Orientation.signs box29512_3_gram8_run0 0 0 4 8 (-134601616162645) true = box29512_3_gram8_right := by decide +kernel

private def box29512_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram8_left.bind (run row29512Orientation.signs 15 0x80a4a084a041a184a154548185a38140813081a48374a17487a485a4a784))).map Grid.toRows)
private def box29512_3_gram9_run0 : Option (Grid 12) := box29512_3_gram9_run0Rows.map Grid.ofRows
private theorem box29512_3_gram9_run0_eq : (box29512_3_gram8_left.bind (run row29512Orientation.signs 15 0x80a4a084a041a184a154548185a38140813081a48374a17487a485a4a784)) = box29512_3_gram9_run0 := by decide +kernel

private theorem box29512_3_gram9_run : box29512_3_gram8_left.bind (run row29512Orientation.signs 15 0x80a4a084a041a184a154548185a38140813081a48374a17487a485a4a784) = box29512_3_gram9_run0 :=
  box29512_3_gram9_run0_eq

def box29512_3_gram9 : Tree 12 := .close 15 0x80a4a084a041a184a154548185a38140813081a48374a17487a485a4a784
private theorem box29512_3_gram9_checked : box29512_3_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram9_run (by decide +kernel)

private def box29512_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram8_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_3_gram10_run0 : Option (Grid 12) := box29512_3_gram10_run0Rows.map Grid.ofRows
private theorem box29512_3_gram10_run0_eq : (box29512_3_gram8_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_3_gram10_run0 := by decide +kernel

private theorem box29512_3_gram10_run : box29512_3_gram8_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_3_gram10_run0 :=
  box29512_3_gram10_run0_eq

private def box29512_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram10_run0 0 0 0 8 (136349961869815) false).map Grid.toRows)
private def box29512_3_gram10_left : Option (Grid 12) := box29512_3_gram10_leftRows.map Grid.ofRows
private theorem box29512_3_gram10_left_eq : splitChild? row29512Orientation.signs box29512_3_gram10_run0 0 0 0 8 (136349961869815) false = box29512_3_gram10_left := by decide +kernel

private def box29512_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram10_run0 0 0 0 8 (136349961869815) true).map Grid.toRows)
private def box29512_3_gram10_right : Option (Grid 12) := box29512_3_gram10_rightRows.map Grid.ofRows
private theorem box29512_3_gram10_right_eq : splitChild? row29512Orientation.signs box29512_3_gram10_run0 0 0 0 8 (136349961869815) true = box29512_3_gram10_right := by decide +kernel

private def box29512_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340))).map Grid.toRows)
private def box29512_3_gram11_run0 : Option (Grid 12) := box29512_3_gram11_run0Rows.map Grid.ofRows
private theorem box29512_3_gram11_run0_eq : (box29512_3_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340)) = box29512_3_gram11_run0 := by decide +kernel

private theorem box29512_3_gram11_run : box29512_3_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340) = box29512_3_gram11_run0 :=
  box29512_3_gram11_run0_eq

def box29512_3_gram11 : Tree 12 := .close 7 0xa274a283a7804280328087408340
private theorem box29512_3_gram11_checked : box29512_3_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram11_run (by decide +kernel)

private def box29512_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram10_right.bind (run row29512Orientation.signs 16 0x8176618581a4a18485a376828532a1328740213052a3a2838731328083408140))).map Grid.toRows)
private def box29512_3_gram12_run0 : Option (Grid 12) := box29512_3_gram12_run0Rows.map Grid.ofRows
private theorem box29512_3_gram12_run0_eq : (box29512_3_gram10_right.bind (run row29512Orientation.signs 16 0x8176618581a4a18485a376828532a1328740213052a3a2838731328083408140)) = box29512_3_gram12_run0 := by decide +kernel

private theorem box29512_3_gram12_run : box29512_3_gram10_right.bind (run row29512Orientation.signs 16 0x8176618581a4a18485a376828532a1328740213052a3a2838731328083408140) = box29512_3_gram12_run0 :=
  box29512_3_gram12_run0_eq

def box29512_3_gram12 : Tree 12 := .close 16 0x8176618581a4a18485a376828532a1328740213052a3a2838731328083408140
private theorem box29512_3_gram12_checked : box29512_3_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram12_run (by decide +kernel)

def box29512_3_gram10 : Tree 12 := .split 1 0xa284 0 8 (136349961869815) box29512_3_gram11 box29512_3_gram12
private theorem box29512_3_gram10_checked : box29512_3_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram10_run box29512_3_gram10_left_eq box29512_3_gram10_right_eq box29512_3_gram11_checked box29512_3_gram12_checked

def box29512_3_gram8 : Tree 12 := .split 2 0x81308340 4 8 (-134601616162645) box29512_3_gram9 box29512_3_gram10
private theorem box29512_3_gram8_checked : box29512_3_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram8_run box29512_3_gram8_left_eq box29512_3_gram8_right_eq box29512_3_gram9_checked box29512_3_gram10_checked

private def box29512_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_3_gram13_run0 : Option (Grid 12) := box29512_3_gram13_run0Rows.map Grid.ofRows
private theorem box29512_3_gram13_run0_eq : (box29512_3_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_3_gram13_run0 := by decide +kernel

private theorem box29512_3_gram13_run : box29512_3_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_3_gram13_run0 :=
  box29512_3_gram13_run0_eq

private def box29512_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram13_run0 0 0 4 8 (-134601616162645) false).map Grid.toRows)
private def box29512_3_gram13_left : Option (Grid 12) := box29512_3_gram13_leftRows.map Grid.ofRows
private theorem box29512_3_gram13_left_eq : splitChild? row29512Orientation.signs box29512_3_gram13_run0 0 0 4 8 (-134601616162645) false = box29512_3_gram13_left := by decide +kernel

private def box29512_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram13_run0 0 0 4 8 (-134601616162645) true).map Grid.toRows)
private def box29512_3_gram13_right : Option (Grid 12) := box29512_3_gram13_rightRows.map Grid.ofRows
private theorem box29512_3_gram13_right_eq : splitChild? row29512Orientation.signs box29512_3_gram13_run0 0 0 4 8 (-134601616162645) true = box29512_3_gram13_right := by decide +kernel

private def box29512_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram13_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908494818140))).map Grid.toRows)
private def box29512_3_gram14_run0 : Option (Grid 12) := box29512_3_gram14_run0Rows.map Grid.ofRows
private theorem box29512_3_gram14_run0_eq : (box29512_3_gram13_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908494818140)) = box29512_3_gram14_run0 := by decide +kernel

private theorem box29512_3_gram14_run : box29512_3_gram13_left.bind (run row29512Orientation.signs 7 0x9740943085a4a284908494818140) = box29512_3_gram14_run0 :=
  box29512_3_gram14_run0_eq

private def box29512_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram14_run0 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box29512_3_gram14_left : Option (Grid 12) := box29512_3_gram14_leftRows.map Grid.ofRows
private theorem box29512_3_gram14_left_eq : splitChild? row29512Orientation.signs box29512_3_gram14_run0 0 0 0 8 (182293738467435) false = box29512_3_gram14_left := by decide +kernel

private def box29512_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram14_run0 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box29512_3_gram14_right : Option (Grid 12) := box29512_3_gram14_rightRows.map Grid.ofRows
private theorem box29512_3_gram14_right_eq : splitChild? row29512Orientation.signs box29512_3_gram14_run0 0 0 0 8 (182293738467435) true = box29512_3_gram14_right := by decide +kernel

private def box29512_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram14_left.bind (run row29512Orientation.signs 32 0x96b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a37082879187619740734071408130837470828791768194818761618581a4a1328130213085a3a28332808340))).map Grid.toRows)
private def box29512_3_gram15_run0 : Option (Grid 12) := box29512_3_gram15_run0Rows.map Grid.ofRows
private theorem box29512_3_gram15_run0_eq : (box29512_3_gram14_left.bind (run row29512Orientation.signs 32 0x96b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a37082879187619740734071408130837470828791768194818761618581a4a1328130213085a3a28332808340)) = box29512_3_gram15_run0 := by decide +kernel

private def box29512_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram15_run0.bind (run row29512Orientation.signs 17 0x96b797b69671762197407140213096b7618585a32183908370828672617287919781))).map Grid.toRows)
private def box29512_3_gram15_run32 : Option (Grid 12) := box29512_3_gram15_run32Rows.map Grid.ofRows
private theorem box29512_3_gram15_run32_eq : (box29512_3_gram15_run0.bind (run row29512Orientation.signs 17 0x96b797b69671762197407140213096b7618585a32183908370828672617287919781)) = box29512_3_gram15_run32 := by decide +kernel

private theorem box29512_3_gram15_run : box29512_3_gram14_left.bind (run row29512Orientation.signs 49 0x96b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a37082879187619740734071408130837470828791768194818761618581a4a1328130213085a3a28332808340) = box29512_3_gram15_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x96b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a37082879187619740734071408130837470828791768194818761618581a4a1328130213085a3a28332808340 box29512_3_gram15_run0_eq (box29512_3_gram15_run32_eq)

def box29512_3_gram15 : Tree 12 := .close 49 0x96b797b69671762197407140213096b7618585a3218390837082867261728791978176819481876132809740714081306185837485a37082879187619740734071408130837470828791768194818761618581a4a1328130213085a3a28332808340
private theorem box29512_3_gram15_checked : box29512_3_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram15_run (by decide +kernel)

private def box29512_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram14_right.bind (run row29512Orientation.signs 32 0x216552a3617221303210216552a3617221303210216552a3a2836172768153812130321061858194837485a32183879197409430213090848374879132808740834081408320))).map Grid.toRows)
private def box29512_3_gram16_run0 : Option (Grid 12) := box29512_3_gram16_run0Rows.map Grid.ofRows
private theorem box29512_3_gram16_run0_eq : (box29512_3_gram14_right.bind (run row29512Orientation.signs 32 0x216552a3617221303210216552a3617221303210216552a3a2836172768153812130321061858194837485a32183879197409430213090848374879132808740834081408320)) = box29512_3_gram16_run0 := by decide +kernel

private def box29512_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram16_run0.bind (run row29512Orientation.signs 3 0x216552a36172))).map Grid.toRows)
private def box29512_3_gram16_run32 : Option (Grid 12) := box29512_3_gram16_run32Rows.map Grid.ofRows
private theorem box29512_3_gram16_run32_eq : (box29512_3_gram16_run0.bind (run row29512Orientation.signs 3 0x216552a36172)) = box29512_3_gram16_run32 := by decide +kernel

private theorem box29512_3_gram16_run : box29512_3_gram14_right.bind (run row29512Orientation.signs 35 0x216552a3617221303210216552a3617221303210216552a3a2836172768153812130321061858194837485a32183879197409430213090848374879132808740834081408320) = box29512_3_gram16_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x216552a3617221303210216552a3617221303210216552a3a2836172768153812130321061858194837485a32183879197409430213090848374879132808740834081408320 box29512_3_gram16_run0_eq (box29512_3_gram16_run32_eq)

def box29512_3_gram16 : Tree 12 := .close 35 0x216552a3617221303210216552a3617221303210216552a3a2836172768153812130321061858194837485a32183879197409430213090848374879132808740834081408320
private theorem box29512_3_gram16_checked : box29512_3_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram16_run (by decide +kernel)

def box29512_3_gram14 : Tree 12 := .split 7 0x9740943085a4a284908494818140 0 8 (182293738467435) box29512_3_gram15 box29512_3_gram16
private theorem box29512_3_gram14_checked : box29512_3_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram14_run box29512_3_gram14_left_eq box29512_3_gram14_right_eq box29512_3_gram15_checked box29512_3_gram16_checked

private def box29512_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374))).map Grid.toRows)
private def box29512_3_gram17_run0 : Option (Grid 12) := box29512_3_gram17_run0Rows.map Grid.ofRows
private theorem box29512_3_gram17_run0_eq : (box29512_3_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374)) = box29512_3_gram17_run0 := by decide +kernel

private theorem box29512_3_gram17_run : box29512_3_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374) = box29512_3_gram17_run0 :=
  box29512_3_gram17_run0_eq

private def box29512_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram17_run0 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box29512_3_gram17_left : Option (Grid 12) := box29512_3_gram17_leftRows.map Grid.ofRows
private theorem box29512_3_gram17_left_eq : splitChild? row29512Orientation.signs box29512_3_gram17_run0 0 0 0 8 (182293738467435) false = box29512_3_gram17_left := by decide +kernel

private def box29512_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram17_run0 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box29512_3_gram17_right : Option (Grid 12) := box29512_3_gram17_rightRows.map Grid.ofRows
private theorem box29512_3_gram17_right_eq : splitChild? row29512Orientation.signs box29512_3_gram17_run0 0 0 0 8 (182293738467435) true = box29512_3_gram17_right := by decide +kernel

private def box29512_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram17_left.bind (run row29512Orientation.signs 31 0x817661a5a672768186718761a6518740618761a587a4a283a6727681a740a340a14061a5a685a084a041a184a132a2832130a28442803280834081408130))).map Grid.toRows)
private def box29512_3_gram18_run0 : Option (Grid 12) := box29512_3_gram18_run0Rows.map Grid.ofRows
private theorem box29512_3_gram18_run0_eq : (box29512_3_gram17_left.bind (run row29512Orientation.signs 31 0x817661a5a672768186718761a6518740618761a587a4a283a6727681a740a340a14061a5a685a084a041a184a132a2832130a28442803280834081408130)) = box29512_3_gram18_run0 := by decide +kernel

private theorem box29512_3_gram18_run : box29512_3_gram17_left.bind (run row29512Orientation.signs 31 0x817661a5a672768186718761a6518740618761a587a4a283a6727681a740a340a14061a5a685a084a041a184a132a2832130a28442803280834081408130) = box29512_3_gram18_run0 :=
  box29512_3_gram18_run0_eq

def box29512_3_gram18 : Tree 12 := .close 31 0x817661a5a672768186718761a6518740618761a587a4a283a6727681a740a340a14061a5a685a084a041a184a132a2832130a28442803280834081408130
private theorem box29512_3_gram18_checked : box29512_3_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram18_run (by decide +kernel)

private def box29512_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram17_right.bind (run row29512Orientation.signs 3 0xa28481308320))).map Grid.toRows)
private def box29512_3_gram19_run0 : Option (Grid 12) := box29512_3_gram19_run0Rows.map Grid.ofRows
private theorem box29512_3_gram19_run0_eq : (box29512_3_gram17_right.bind (run row29512Orientation.signs 3 0xa28481308320)) = box29512_3_gram19_run0 := by decide +kernel

private theorem box29512_3_gram19_run : box29512_3_gram17_right.bind (run row29512Orientation.signs 3 0xa28481308320) = box29512_3_gram19_run0 :=
  box29512_3_gram19_run0_eq

private def box29512_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram19_run0 0 0 4 8 (-122824281062045) false).map Grid.toRows)
private def box29512_3_gram19_left : Option (Grid 12) := box29512_3_gram19_leftRows.map Grid.ofRows
private theorem box29512_3_gram19_left_eq : splitChild? row29512Orientation.signs box29512_3_gram19_run0 0 0 4 8 (-122824281062045) false = box29512_3_gram19_left := by decide +kernel

private def box29512_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram19_run0 0 0 4 8 (-122824281062045) true).map Grid.toRows)
private def box29512_3_gram19_right : Option (Grid 12) := box29512_3_gram19_rightRows.map Grid.ofRows
private theorem box29512_3_gram19_right_eq : splitChild? row29512Orientation.signs box29512_3_gram19_run0 0 0 4 8 (-122824281062045) true = box29512_3_gram19_right := by decide +kernel

private def box29512_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram19_left.bind (run row29512Orientation.signs 21 0x61a5638575a4a184837485a3a13287919740813021306320a78490848374a28394813280874083408140))).map Grid.toRows)
private def box29512_3_gram20_run0 : Option (Grid 12) := box29512_3_gram20_run0Rows.map Grid.ofRows
private theorem box29512_3_gram20_run0_eq : (box29512_3_gram19_left.bind (run row29512Orientation.signs 21 0x61a5638575a4a184837485a3a13287919740813021306320a78490848374a28394813280874083408140)) = box29512_3_gram20_run0 := by decide +kernel

private theorem box29512_3_gram20_run : box29512_3_gram19_left.bind (run row29512Orientation.signs 21 0x61a5638575a4a184837485a3a13287919740813021306320a78490848374a28394813280874083408140) = box29512_3_gram20_run0 :=
  box29512_3_gram20_run0_eq

private def box29512_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram20_run0 0 0 0 8 (193779682616840) false).map Grid.toRows)
private def box29512_3_gram20_left : Option (Grid 12) := box29512_3_gram20_leftRows.map Grid.ofRows
private theorem box29512_3_gram20_left_eq : splitChild? row29512Orientation.signs box29512_3_gram20_run0 0 0 0 8 (193779682616840) false = box29512_3_gram20_left := by decide +kernel

private def box29512_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram20_run0 0 0 0 8 (193779682616840) true).map Grid.toRows)
private def box29512_3_gram20_right : Option (Grid 12) := box29512_3_gram20_rightRows.map Grid.ofRows
private theorem box29512_3_gram20_right_eq : splitChild? row29512Orientation.signs box29512_3_gram20_run0 0 0 0 8 (193779682616840) true = box29512_3_gram20_right := by decide +kernel

private def box29512_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram20_left.bind (run row29512Orientation.signs 32 0x507470646043708275627681758164815481638186718761526150418740213054866485618521656184608485a352a3a2836472874264327681548153814280328083408140))).map Grid.toRows)
private def box29512_3_gram21_run0 : Option (Grid 12) := box29512_3_gram21_run0Rows.map Grid.ofRows
private theorem box29512_3_gram21_run0_eq : (box29512_3_gram20_left.bind (run row29512Orientation.signs 32 0x507470646043708275627681758164815481638186718761526150418740213054866485618521656184608485a352a3a2836472874264327681548153814280328083408140)) = box29512_3_gram21_run0 := by decide +kernel

private def box29512_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram21_run0.bind (run row29512Orientation.signs 3 0x507470646043))).map Grid.toRows)
private def box29512_3_gram21_run32 : Option (Grid 12) := box29512_3_gram21_run32Rows.map Grid.ofRows
private theorem box29512_3_gram21_run32_eq : (box29512_3_gram21_run0.bind (run row29512Orientation.signs 3 0x507470646043)) = box29512_3_gram21_run32 := by decide +kernel

private theorem box29512_3_gram21_run : box29512_3_gram20_left.bind (run row29512Orientation.signs 35 0x507470646043708275627681758164815481638186718761526150418740213054866485618521656184608485a352a3a2836472874264327681548153814280328083408140) = box29512_3_gram21_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x507470646043708275627681758164815481638186718761526150418740213054866485618521656184608485a352a3a2836472874264327681548153814280328083408140 box29512_3_gram21_run0_eq (box29512_3_gram21_run32_eq)

def box29512_3_gram21 : Tree 12 := .close 35 0x507470646043708275627681758164815481638186718761526150418740213054866485618521656184608485a352a3a2836472874264327681548153814280328083408140
private theorem box29512_3_gram21_checked : box29512_3_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram21_run (by decide +kernel)

private def box29512_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram20_right.bind (run row29512Orientation.signs 20 0xa165a684a18486726472617276816481423187212130618564832183328087408340814081308320))).map Grid.toRows)
private def box29512_3_gram22_run0 : Option (Grid 12) := box29512_3_gram22_run0Rows.map Grid.ofRows
private theorem box29512_3_gram22_run0_eq : (box29512_3_gram20_right.bind (run row29512Orientation.signs 20 0xa165a684a18486726472617276816481423187212130618564832183328087408340814081308320)) = box29512_3_gram22_run0 := by decide +kernel

private theorem box29512_3_gram22_run : box29512_3_gram20_right.bind (run row29512Orientation.signs 20 0xa165a684a18486726472617276816481423187212130618564832183328087408340814081308320) = box29512_3_gram22_run0 :=
  box29512_3_gram22_run0_eq

def box29512_3_gram22 : Tree 12 := .close 20 0xa165a684a18486726472617276816481423187212130618564832183328087408340814081308320
private theorem box29512_3_gram22_checked : box29512_3_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram22_run (by decide +kernel)

def box29512_3_gram20 : Tree 12 := .split 21 0x61a5638575a4a184837485a3a13287919740813021306320a78490848374a28394813280874083408140 0 8 (193779682616840) box29512_3_gram21 box29512_3_gram22
private theorem box29512_3_gram20_checked : box29512_3_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram20_run box29512_3_gram20_left_eq box29512_3_gram20_right_eq box29512_3_gram21_checked box29512_3_gram22_checked

private def box29512_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram19_right.bind (run row29512Orientation.signs 18 0x6451618761a5a68587a454a1a740a140a084a041a184a1322130a283a284328083408140))).map Grid.toRows)
private def box29512_3_gram23_run0 : Option (Grid 12) := box29512_3_gram23_run0Rows.map Grid.ofRows
private theorem box29512_3_gram23_run0_eq : (box29512_3_gram19_right.bind (run row29512Orientation.signs 18 0x6451618761a5a68587a454a1a740a140a084a041a184a1322130a283a284328083408140)) = box29512_3_gram23_run0 := by decide +kernel

private theorem box29512_3_gram23_run : box29512_3_gram19_right.bind (run row29512Orientation.signs 18 0x6451618761a5a68587a454a1a740a140a084a041a184a1322130a283a284328083408140) = box29512_3_gram23_run0 :=
  box29512_3_gram23_run0_eq

private def box29512_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram23_run0 0 0 0 8 (193779682616840) false).map Grid.toRows)
private def box29512_3_gram23_left : Option (Grid 12) := box29512_3_gram23_leftRows.map Grid.ofRows
private theorem box29512_3_gram23_left_eq : splitChild? row29512Orientation.signs box29512_3_gram23_run0 0 0 0 8 (193779682616840) false = box29512_3_gram23_left := by decide +kernel

private def box29512_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram23_run0 0 0 0 8 (193779682616840) true).map Grid.toRows)
private def box29512_3_gram23_right : Option (Grid 12) := box29512_3_gram23_rightRows.map Grid.ofRows
private theorem box29512_3_gram23_right_eq : splitChild? row29512Orientation.signs box29512_3_gram23_run0 0 0 0 8 (193779682616840) true = box29512_3_gram23_right := by decide +kernel

private def box29512_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram23_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140))).map Grid.toRows)
private def box29512_3_gram24_run0 : Option (Grid 12) := box29512_3_gram24_run0Rows.map Grid.ofRows
private theorem box29512_3_gram24_run0_eq : (box29512_3_gram23_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140)) = box29512_3_gram24_run0 := by decide +kernel

private theorem box29512_3_gram24_run : box29512_3_gram23_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464727681648142808140) = box29512_3_gram24_run0 :=
  box29512_3_gram24_run0_eq

def box29512_3_gram24 : Tree 12 := .close 9 0xa165a684a184618464727681648142808140
private theorem box29512_3_gram24_checked : box29512_3_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram24_run (by decide +kernel)

private def box29512_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram23_right.bind (run row29512Orientation.signs 21 0x817661a5a165a684867261727681648187618721213061a5a68421836472768164814280328083408140))).map Grid.toRows)
private def box29512_3_gram25_run0 : Option (Grid 12) := box29512_3_gram25_run0Rows.map Grid.ofRows
private theorem box29512_3_gram25_run0_eq : (box29512_3_gram23_right.bind (run row29512Orientation.signs 21 0x817661a5a165a684867261727681648187618721213061a5a68421836472768164814280328083408140)) = box29512_3_gram25_run0 := by decide +kernel

private theorem box29512_3_gram25_run : box29512_3_gram23_right.bind (run row29512Orientation.signs 21 0x817661a5a165a684867261727681648187618721213061a5a68421836472768164814280328083408140) = box29512_3_gram25_run0 :=
  box29512_3_gram25_run0_eq

def box29512_3_gram25 : Tree 12 := .close 21 0x817661a5a165a684867261727681648187618721213061a5a68421836472768164814280328083408140
private theorem box29512_3_gram25_checked : box29512_3_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram25_run (by decide +kernel)

def box29512_3_gram23 : Tree 12 := .split 18 0x6451618761a5a68587a454a1a740a140a084a041a184a1322130a283a284328083408140 0 8 (193779682616840) box29512_3_gram24 box29512_3_gram25
private theorem box29512_3_gram23_checked : box29512_3_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram23_run box29512_3_gram23_left_eq box29512_3_gram23_right_eq box29512_3_gram24_checked box29512_3_gram25_checked

def box29512_3_gram19 : Tree 12 := .split 3 0xa28481308320 4 8 (-122824281062045) box29512_3_gram20 box29512_3_gram23
private theorem box29512_3_gram19_checked : box29512_3_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram19_run box29512_3_gram19_left_eq box29512_3_gram19_right_eq box29512_3_gram20_checked box29512_3_gram23_checked

def box29512_3_gram17 : Tree 12 := .split 2 0x85a48374 0 8 (182293738467435) box29512_3_gram18 box29512_3_gram19
private theorem box29512_3_gram17_checked : box29512_3_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram17_run box29512_3_gram17_left_eq box29512_3_gram17_right_eq box29512_3_gram18_checked box29512_3_gram19_checked

def box29512_3_gram13 : Tree 12 := .split 1 0x8320 4 8 (-134601616162645) box29512_3_gram14 box29512_3_gram17
private theorem box29512_3_gram13_checked : box29512_3_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram13_run box29512_3_gram13_left_eq box29512_3_gram13_right_eq box29512_3_gram14_checked box29512_3_gram17_checked

def box29512_3_gram7 : Tree 12 := .split 0 0x0 0 8 (159321850168625) box29512_3_gram8 box29512_3_gram13
private theorem box29512_3_gram7_checked : box29512_3_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram7_run box29512_3_gram7_left_eq box29512_3_gram7_right_eq box29512_3_gram8_checked box29512_3_gram13_checked

def box29512_3_gram5 : Tree 12 := .split 0 0x0 4 8 (-158156286363845) box29512_3_gram6 box29512_3_gram7
private theorem box29512_3_gram5_checked : box29512_3_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram5_run box29512_3_gram5_left_eq box29512_3_gram5_right_eq box29512_3_gram6_checked box29512_3_gram7_checked

def box29512_3_gram1 : Tree 12 := .split 0 0x0 0 8 (113378073571005) box29512_3_gram2 box29512_3_gram5
private theorem box29512_3_gram1_checked : box29512_3_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram1_run box29512_3_gram1_left_eq box29512_3_gram1_right_eq box29512_3_gram2_checked box29512_3_gram5_checked

private theorem box29512_3_gram26_run : box29512_3_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram0_right

private def box29512_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_right 0 0 0 8 (113378073571005) false).map Grid.toRows)
private def box29512_3_gram26_left : Option (Grid 12) := box29512_3_gram26_leftRows.map Grid.ofRows
private theorem box29512_3_gram26_left_eq : splitChild? row29512Orientation.signs box29512_3_gram0_right 0 0 0 8 (113378073571005) false = box29512_3_gram26_left := by decide +kernel

private def box29512_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram0_right 0 0 0 8 (113378073571005) true).map Grid.toRows)
private def box29512_3_gram26_right : Option (Grid 12) := box29512_3_gram26_rightRows.map Grid.ofRows
private theorem box29512_3_gram26_right_eq : splitChild? row29512Orientation.signs box29512_3_gram0_right 0 0 0 8 (113378073571005) true = box29512_3_gram26_right := by decide +kernel

private def box29512_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram26_left.bind (run row29512Orientation.signs 24 0x873187a0a780a7408740834073407140813070a8a098a0749083804383718740834081408130a7848174847083708740))).map Grid.toRows)
private def box29512_3_gram27_run0 : Option (Grid 12) := box29512_3_gram27_run0Rows.map Grid.ofRows
private theorem box29512_3_gram27_run0_eq : (box29512_3_gram26_left.bind (run row29512Orientation.signs 24 0x873187a0a780a7408740834073407140813070a8a098a0749083804383718740834081408130a7848174847083708740)) = box29512_3_gram27_run0 := by decide +kernel

private theorem box29512_3_gram27_run : box29512_3_gram26_left.bind (run row29512Orientation.signs 24 0x873187a0a780a7408740834073407140813070a8a098a0749083804383718740834081408130a7848174847083708740) = box29512_3_gram27_run0 :=
  box29512_3_gram27_run0_eq

def box29512_3_gram27 : Tree 12 := .close 24 0x873187a0a780a7408740834073407140813070a8a098a0749083804383718740834081408130a7848174847083708740
private theorem box29512_3_gram27_checked : box29512_3_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram27_run (by decide +kernel)

private theorem box29512_3_gram28_run : box29512_3_gram26_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram26_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram26_right

private def box29512_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram26_right 0 0 4 8 (-63937605559043) false).map Grid.toRows)
private def box29512_3_gram28_left : Option (Grid 12) := box29512_3_gram28_leftRows.map Grid.ofRows
private theorem box29512_3_gram28_left_eq : splitChild? row29512Orientation.signs box29512_3_gram26_right 0 0 4 8 (-63937605559043) false = box29512_3_gram28_left := by decide +kernel

private def box29512_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram26_right 0 0 4 8 (-63937605559043) true).map Grid.toRows)
private def box29512_3_gram28_right : Option (Grid 12) := box29512_3_gram28_rightRows.map Grid.ofRows
private theorem box29512_3_gram28_right_eq : splitChild? row29512Orientation.signs box29512_3_gram26_right 0 0 4 8 (-63937605559043) true = box29512_3_gram28_right := by decide +kernel

private def box29512_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram28_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_3_gram29_run0 : Option (Grid 12) := box29512_3_gram29_run0Rows.map Grid.ofRows
private theorem box29512_3_gram29_run0_eq : (box29512_3_gram28_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_3_gram29_run0 := by decide +kernel

private theorem box29512_3_gram29_run : box29512_3_gram28_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_3_gram29_run0 :=
  box29512_3_gram29_run0_eq

private def box29512_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram29_run0 0 0 0 8 (159321850168625) false).map Grid.toRows)
private def box29512_3_gram29_left : Option (Grid 12) := box29512_3_gram29_leftRows.map Grid.ofRows
private theorem box29512_3_gram29_left_eq : splitChild? row29512Orientation.signs box29512_3_gram29_run0 0 0 0 8 (159321850168625) false = box29512_3_gram29_left := by decide +kernel

private def box29512_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram29_run0 0 0 0 8 (159321850168625) true).map Grid.toRows)
private def box29512_3_gram29_right : Option (Grid 12) := box29512_3_gram29_rightRows.map Grid.ofRows
private theorem box29512_3_gram29_right_eq : splitChild? row29512Orientation.signs box29512_3_gram29_run0 0 0 0 8 (159321850168625) true = box29512_3_gram29_right := by decide +kernel

private def box29512_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram29_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_3_gram30_run0 : Option (Grid 12) := box29512_3_gram30_run0Rows.map Grid.ofRows
private theorem box29512_3_gram30_run0_eq : (box29512_3_gram29_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_3_gram30_run0 := by decide +kernel

private theorem box29512_3_gram30_run : box29512_3_gram29_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_3_gram30_run0 :=
  box29512_3_gram30_run0_eq

private def box29512_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram30_run0 0 0 4 8 (-87492275760244) false).map Grid.toRows)
private def box29512_3_gram30_left : Option (Grid 12) := box29512_3_gram30_leftRows.map Grid.ofRows
private theorem box29512_3_gram30_left_eq : splitChild? row29512Orientation.signs box29512_3_gram30_run0 0 0 4 8 (-87492275760244) false = box29512_3_gram30_left := by decide +kernel

private def box29512_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram30_run0 0 0 4 8 (-87492275760244) true).map Grid.toRows)
private def box29512_3_gram30_right : Option (Grid 12) := box29512_3_gram30_rightRows.map Grid.ofRows
private theorem box29512_3_gram30_right_eq : splitChild? row29512Orientation.signs box29512_3_gram30_run0 0 0 4 8 (-87492275760244) true = box29512_3_gram30_right := by decide +kernel

private def box29512_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram30_left.bind (run row29512Orientation.signs 4 0x873181a483408140))).map Grid.toRows)
private def box29512_3_gram31_run0 : Option (Grid 12) := box29512_3_gram31_run0Rows.map Grid.ofRows
private theorem box29512_3_gram31_run0_eq : (box29512_3_gram30_left.bind (run row29512Orientation.signs 4 0x873181a483408140)) = box29512_3_gram31_run0 := by decide +kernel

private theorem box29512_3_gram31_run : box29512_3_gram30_left.bind (run row29512Orientation.signs 4 0x873181a483408140) = box29512_3_gram31_run0 :=
  box29512_3_gram31_run0_eq

private def box29512_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram31_run0 0 0 0 8 (136349961869815) false).map Grid.toRows)
private def box29512_3_gram31_left : Option (Grid 12) := box29512_3_gram31_leftRows.map Grid.ofRows
private theorem box29512_3_gram31_left_eq : splitChild? row29512Orientation.signs box29512_3_gram31_run0 0 0 0 8 (136349961869815) false = box29512_3_gram31_left := by decide +kernel

private def box29512_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram31_run0 0 0 0 8 (136349961869815) true).map Grid.toRows)
private def box29512_3_gram31_right : Option (Grid 12) := box29512_3_gram31_rightRows.map Grid.ofRows
private theorem box29512_3_gram31_right_eq : splitChild? row29512Orientation.signs box29512_3_gram31_run0 0 0 0 8 (136349961869815) true = box29512_3_gram31_right := by decide +kernel

private def box29512_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram31_left.bind (run row29512Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29512_3_gram32_run0 : Option (Grid 12) := box29512_3_gram32_run0Rows.map Grid.ofRows
private theorem box29512_3_gram32_run0_eq : (box29512_3_gram31_left.bind (run row29512Orientation.signs 2 0x80728740)) = box29512_3_gram32_run0 := by decide +kernel

private theorem box29512_3_gram32_run : box29512_3_gram31_left.bind (run row29512Orientation.signs 2 0x80728740) = box29512_3_gram32_run0 :=
  box29512_3_gram32_run0_eq

def box29512_3_gram32 : Tree 12 := .close 2 0x80728740
private theorem box29512_3_gram32_checked : box29512_3_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram32_run (by decide +kernel)

private def box29512_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram31_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087318340))).map Grid.toRows)
private def box29512_3_gram33_run0 : Option (Grid 12) := box29512_3_gram33_run0Rows.map Grid.ofRows
private theorem box29512_3_gram33_run0_eq : (box29512_3_gram31_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087318340)) = box29512_3_gram33_run0 := by decide +kernel

private theorem box29512_3_gram33_run : box29512_3_gram31_right.bind (run row29512Orientation.signs 6 0x40a8a087a784874087318340) = box29512_3_gram33_run0 :=
  box29512_3_gram33_run0_eq

def box29512_3_gram33 : Tree 12 := .close 6 0x40a8a087a784874087318340
private theorem box29512_3_gram33_checked : box29512_3_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram33_run (by decide +kernel)

def box29512_3_gram31 : Tree 12 := .split 4 0x873181a483408140 0 8 (136349961869815) box29512_3_gram32 box29512_3_gram33
private theorem box29512_3_gram31_checked : box29512_3_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram31_run box29512_3_gram31_left_eq box29512_3_gram31_right_eq box29512_3_gram32_checked box29512_3_gram33_checked

private def box29512_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram30_right.bind (run row29512Orientation.signs 6 0x80728740873181a483408140))).map Grid.toRows)
private def box29512_3_gram34_run0 : Option (Grid 12) := box29512_3_gram34_run0Rows.map Grid.ofRows
private theorem box29512_3_gram34_run0_eq : (box29512_3_gram30_right.bind (run row29512Orientation.signs 6 0x80728740873181a483408140)) = box29512_3_gram34_run0 := by decide +kernel

private theorem box29512_3_gram34_run : box29512_3_gram30_right.bind (run row29512Orientation.signs 6 0x80728740873181a483408140) = box29512_3_gram34_run0 :=
  box29512_3_gram34_run0_eq

def box29512_3_gram34 : Tree 12 := .close 6 0x80728740873181a483408140
private theorem box29512_3_gram34_checked : box29512_3_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram34_run (by decide +kernel)

def box29512_3_gram30 : Tree 12 := .split 1 0x8130 4 8 (-87492275760244) box29512_3_gram31 box29512_3_gram34
private theorem box29512_3_gram30_checked : box29512_3_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram30_run box29512_3_gram30_left_eq box29512_3_gram30_right_eq box29512_3_gram31_checked box29512_3_gram34_checked

private theorem box29512_3_gram35_run : box29512_3_gram29_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram29_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram29_right

private def box29512_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram29_right 0 0 4 8 (-87492275760244) false).map Grid.toRows)
private def box29512_3_gram35_left : Option (Grid 12) := box29512_3_gram35_leftRows.map Grid.ofRows
private theorem box29512_3_gram35_left_eq : splitChild? row29512Orientation.signs box29512_3_gram29_right 0 0 4 8 (-87492275760244) false = box29512_3_gram35_left := by decide +kernel

private def box29512_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram29_right 0 0 4 8 (-87492275760244) true).map Grid.toRows)
private def box29512_3_gram35_right : Option (Grid 12) := box29512_3_gram35_rightRows.map Grid.ofRows
private theorem box29512_3_gram35_right_eq : splitChild? row29512Orientation.signs box29512_3_gram29_right 0 0 4 8 (-87492275760244) true = box29512_3_gram35_right := by decide +kernel

private theorem box29512_3_gram36_run : box29512_3_gram35_left.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram35_left :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram35_left

private def box29512_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram35_left 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box29512_3_gram36_left : Option (Grid 12) := box29512_3_gram36_leftRows.map Grid.ofRows
private theorem box29512_3_gram36_left_eq : splitChild? row29512Orientation.signs box29512_3_gram35_left 0 0 0 8 (182293738467435) false = box29512_3_gram36_left := by decide +kernel

private def box29512_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram35_left 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box29512_3_gram36_right : Option (Grid 12) := box29512_3_gram36_rightRows.map Grid.ofRows
private theorem box29512_3_gram36_right_eq : splitChild? row29512Orientation.signs box29512_3_gram35_left 0 0 0 8 (182293738467435) true = box29512_3_gram36_right := by decide +kernel

private def box29512_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram36_left.bind (run row29512Orientation.signs 32 0x876176b996b7618797b687a661a581a4978196817681a651a740a140618761a5a16581a4a184a084a6536381a651a1876187a087a784874087424280834081408130))).map Grid.toRows)
private def box29512_3_gram37_run0 : Option (Grid 12) := box29512_3_gram37_run0Rows.map Grid.ofRows
private theorem box29512_3_gram37_run0_eq : (box29512_3_gram36_left.bind (run row29512Orientation.signs 32 0x876176b996b7618797b687a661a581a4978196817681a651a740a140618761a5a16581a4a184a084a6536381a651a1876187a087a784874087424280834081408130)) = box29512_3_gram37_run0 := by decide +kernel

private def box29512_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram37_run0.bind (run row29512Orientation.signs 1 0x8761))).map Grid.toRows)
private def box29512_3_gram37_run32 : Option (Grid 12) := box29512_3_gram37_run32Rows.map Grid.ofRows
private theorem box29512_3_gram37_run32_eq : (box29512_3_gram37_run0.bind (run row29512Orientation.signs 1 0x8761)) = box29512_3_gram37_run32 := by decide +kernel

private theorem box29512_3_gram37_run : box29512_3_gram36_left.bind (run row29512Orientation.signs 33 0x876176b996b7618797b687a661a581a4978196817681a651a740a140618761a5a16581a4a184a084a6536381a651a1876187a087a784874087424280834081408130) = box29512_3_gram37_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x876176b996b7618797b687a661a581a4978196817681a651a740a140618761a5a16581a4a184a084a6536381a651a1876187a087a784874087424280834081408130 box29512_3_gram37_run0_eq (box29512_3_gram37_run32_eq)

def box29512_3_gram37 : Tree 12 := .close 33 0x876176b996b7618797b687a661a581a4978196817681a651a740a140618761a5a16581a4a184a084a6536381a651a1876187a087a784874087424280834081408130
private theorem box29512_3_gram37_checked : box29512_3_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram37_run (by decide +kernel)

private def box29512_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram36_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_3_gram38_run0 : Option (Grid 12) := box29512_3_gram38_run0Rows.map Grid.ofRows
private theorem box29512_3_gram38_run0_eq : (box29512_3_gram36_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_3_gram38_run0 := by decide +kernel

private theorem box29512_3_gram38_run : box29512_3_gram36_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_3_gram38_run0 :=
  box29512_3_gram38_run0_eq

private def box29512_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram38_run0 0 0 4 8 (-99269610860844) false).map Grid.toRows)
private def box29512_3_gram38_left : Option (Grid 12) := box29512_3_gram38_leftRows.map Grid.ofRows
private theorem box29512_3_gram38_left_eq : splitChild? row29512Orientation.signs box29512_3_gram38_run0 0 0 4 8 (-99269610860844) false = box29512_3_gram38_left := by decide +kernel

private def box29512_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram38_run0 0 0 4 8 (-99269610860844) true).map Grid.toRows)
private def box29512_3_gram38_right : Option (Grid 12) := box29512_3_gram38_rightRows.map Grid.ofRows
private theorem box29512_3_gram38_right_eq : splitChild? row29512Orientation.signs box29512_3_gram38_run0 0 0 4 8 (-99269610860844) true = box29512_3_gram38_right := by decide +kernel

private theorem box29512_3_gram39_run : box29512_3_gram38_left.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram38_left :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram38_left

private def box29512_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram38_left 0 0 0 8 (193779682616840) false).map Grid.toRows)
private def box29512_3_gram39_left : Option (Grid 12) := box29512_3_gram39_leftRows.map Grid.ofRows
private theorem box29512_3_gram39_left_eq : splitChild? row29512Orientation.signs box29512_3_gram38_left 0 0 0 8 (193779682616840) false = box29512_3_gram39_left := by decide +kernel

private def box29512_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram38_left 0 0 0 8 (193779682616840) true).map Grid.toRows)
private def box29512_3_gram39_right : Option (Grid 12) := box29512_3_gram39_rightRows.map Grid.ofRows
private theorem box29512_3_gram39_right_eq : splitChild? row29512Orientation.signs box29512_3_gram38_left 0 0 0 8 (193779682616840) true = box29512_3_gram39_right := by decide +kernel

private def box29512_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram39_left.bind (run row29512Orientation.signs 16 0xa165a684648161a5a1846184647276816481a1876187a7846482874242808140))).map Grid.toRows)
private def box29512_3_gram40_run0 : Option (Grid 12) := box29512_3_gram40_run0Rows.map Grid.ofRows
private theorem box29512_3_gram40_run0_eq : (box29512_3_gram39_left.bind (run row29512Orientation.signs 16 0xa165a684648161a5a1846184647276816481a1876187a7846482874242808140)) = box29512_3_gram40_run0 := by decide +kernel

private theorem box29512_3_gram40_run : box29512_3_gram39_left.bind (run row29512Orientation.signs 16 0xa165a684648161a5a1846184647276816481a1876187a7846482874242808140) = box29512_3_gram40_run0 :=
  box29512_3_gram40_run0_eq

def box29512_3_gram40 : Tree 12 := .close 16 0xa165a684648161a5a1846184647276816481a1876187a7846482874242808140
private theorem box29512_3_gram40_checked : box29512_3_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram40_run (by decide +kernel)

private def box29512_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram39_right.bind (run row29512Orientation.signs 27 0x8761874176b996b797b6718661a5a165a684968176816481618761a5a685a1846472a132978176818740a28487424280328083408140))).map Grid.toRows)
private def box29512_3_gram41_run0 : Option (Grid 12) := box29512_3_gram41_run0Rows.map Grid.ofRows
private theorem box29512_3_gram41_run0_eq : (box29512_3_gram39_right.bind (run row29512Orientation.signs 27 0x8761874176b996b797b6718661a5a165a684968176816481618761a5a685a1846472a132978176818740a28487424280328083408140)) = box29512_3_gram41_run0 := by decide +kernel

private theorem box29512_3_gram41_run : box29512_3_gram39_right.bind (run row29512Orientation.signs 27 0x8761874176b996b797b6718661a5a165a684968176816481618761a5a685a1846472a132978176818740a28487424280328083408140) = box29512_3_gram41_run0 :=
  box29512_3_gram41_run0_eq

def box29512_3_gram41 : Tree 12 := .close 27 0x8761874176b996b797b6718661a5a165a684968176816481618761a5a685a1846472a132978176818740a28487424280328083408140
private theorem box29512_3_gram41_checked : box29512_3_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram41_run (by decide +kernel)

def box29512_3_gram39 : Tree 12 := .split 0 0x0 0 8 (193779682616840) box29512_3_gram40 box29512_3_gram41
private theorem box29512_3_gram39_checked : box29512_3_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram39_run box29512_3_gram39_left_eq box29512_3_gram39_right_eq box29512_3_gram40_checked box29512_3_gram41_checked

private def box29512_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram38_right.bind (run row29512Orientation.signs 3 0x873183408140))).map Grid.toRows)
private def box29512_3_gram42_run0 : Option (Grid 12) := box29512_3_gram42_run0Rows.map Grid.ofRows
private theorem box29512_3_gram42_run0_eq : (box29512_3_gram38_right.bind (run row29512Orientation.signs 3 0x873183408140)) = box29512_3_gram42_run0 := by decide +kernel

private theorem box29512_3_gram42_run : box29512_3_gram38_right.bind (run row29512Orientation.signs 3 0x873183408140) = box29512_3_gram42_run0 :=
  box29512_3_gram42_run0_eq

private def box29512_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram42_run0 0 0 0 8 (193779682616840) false).map Grid.toRows)
private def box29512_3_gram42_left : Option (Grid 12) := box29512_3_gram42_leftRows.map Grid.ofRows
private theorem box29512_3_gram42_left_eq : splitChild? row29512Orientation.signs box29512_3_gram42_run0 0 0 0 8 (193779682616840) false = box29512_3_gram42_left := by decide +kernel

private def box29512_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram42_run0 0 0 0 8 (193779682616840) true).map Grid.toRows)
private def box29512_3_gram42_right : Option (Grid 12) := box29512_3_gram42_rightRows.map Grid.ofRows
private theorem box29512_3_gram42_right_eq : splitChild? row29512Orientation.signs box29512_3_gram42_run0 0 0 0 8 (193779682616840) true = box29512_3_gram42_right := by decide +kernel

private def box29512_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram42_left.bind (run row29512Orientation.signs 14 0xa165a68464816487618761a5a165a18476816481a1876187a7848740))).map Grid.toRows)
private def box29512_3_gram43_run0 : Option (Grid 12) := box29512_3_gram43_run0Rows.map Grid.ofRows
private theorem box29512_3_gram43_run0_eq : (box29512_3_gram42_left.bind (run row29512Orientation.signs 14 0xa165a68464816487618761a5a165a18476816481a1876187a7848740)) = box29512_3_gram43_run0 := by decide +kernel

private theorem box29512_3_gram43_run : box29512_3_gram42_left.bind (run row29512Orientation.signs 14 0xa165a68464816487618761a5a165a18476816481a1876187a7848740) = box29512_3_gram43_run0 :=
  box29512_3_gram43_run0_eq

def box29512_3_gram43 : Tree 12 := .close 14 0xa165a68464816487618761a5a165a18476816481a1876187a7848740
private theorem box29512_3_gram43_checked : box29512_3_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram43_run (by decide +kernel)

private def box29512_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram42_right.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481a6516487618761a5a685a184647276818740a187a78487424280))).map Grid.toRows)
private def box29512_3_gram44_run0 : Option (Grid 12) := box29512_3_gram44_run0Rows.map Grid.ofRows
private theorem box29512_3_gram44_run0_eq : (box29512_3_gram42_right.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481a6516487618761a5a685a184647276818740a187a78487424280)) = box29512_3_gram44_run0 := by decide +kernel

private theorem box29512_3_gram44_run : box29512_3_gram42_right.bind (run row29512Orientation.signs 19 0x817661a5a165a68476816481a6516487618761a5a685a184647276818740a187a78487424280) = box29512_3_gram44_run0 :=
  box29512_3_gram44_run0_eq

def box29512_3_gram44 : Tree 12 := .close 19 0x817661a5a165a68476816481a6516487618761a5a685a184647276818740a187a78487424280
private theorem box29512_3_gram44_checked : box29512_3_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram44_run (by decide +kernel)

def box29512_3_gram42 : Tree 12 := .split 3 0x873183408140 0 8 (193779682616840) box29512_3_gram43 box29512_3_gram44
private theorem box29512_3_gram42_checked : box29512_3_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram42_run box29512_3_gram42_left_eq box29512_3_gram42_right_eq box29512_3_gram43_checked box29512_3_gram44_checked

def box29512_3_gram38 : Tree 12 := .split 2 0x81308320 4 8 (-99269610860844) box29512_3_gram39 box29512_3_gram42
private theorem box29512_3_gram38_checked : box29512_3_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram38_run box29512_3_gram38_left_eq box29512_3_gram38_right_eq box29512_3_gram39_checked box29512_3_gram42_checked

def box29512_3_gram36 : Tree 12 := .split 0 0x0 0 8 (182293738467435) box29512_3_gram37 box29512_3_gram38
private theorem box29512_3_gram36_checked : box29512_3_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram36_run box29512_3_gram36_left_eq box29512_3_gram36_right_eq box29512_3_gram37_checked box29512_3_gram38_checked

private theorem box29512_3_gram45_run : box29512_3_gram35_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram35_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram35_right

private def box29512_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram35_right 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box29512_3_gram45_left : Option (Grid 12) := box29512_3_gram45_leftRows.map Grid.ofRows
private theorem box29512_3_gram45_left_eq : splitChild? row29512Orientation.signs box29512_3_gram35_right 0 0 0 8 (182293738467435) false = box29512_3_gram45_left := by decide +kernel

private def box29512_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram35_right 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box29512_3_gram45_right : Option (Grid 12) := box29512_3_gram45_rightRows.map Grid.ofRows
private theorem box29512_3_gram45_right_eq : splitChild? row29512Orientation.signs box29512_3_gram35_right 0 0 0 8 (182293738467435) true = box29512_3_gram45_right := by decide +kernel

private def box29512_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram45_left.bind (run row29512Orientation.signs 27 0x81a77186817661a5a165a653a651a740a1406310a18761876087a7847184a0847682a0828740a284a253874242803280834081408130))).map Grid.toRows)
private def box29512_3_gram46_run0 : Option (Grid 12) := box29512_3_gram46_run0Rows.map Grid.ofRows
private theorem box29512_3_gram46_run0_eq : (box29512_3_gram45_left.bind (run row29512Orientation.signs 27 0x81a77186817661a5a165a653a651a740a1406310a18761876087a7847184a0847682a0828740a284a253874242803280834081408130)) = box29512_3_gram46_run0 := by decide +kernel

private theorem box29512_3_gram46_run : box29512_3_gram45_left.bind (run row29512Orientation.signs 27 0x81a77186817661a5a165a653a651a740a1406310a18761876087a7847184a0847682a0828740a284a253874242803280834081408130) = box29512_3_gram46_run0 :=
  box29512_3_gram46_run0_eq

def box29512_3_gram46 : Tree 12 := .close 27 0x81a77186817661a5a165a653a651a740a1406310a18761876087a7847184a0847682a0828740a284a253874242803280834081408130
private theorem box29512_3_gram46_checked : box29512_3_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram46_run (by decide +kernel)

private def box29512_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram45_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_3_gram47_run0 : Option (Grid 12) := box29512_3_gram47_run0Rows.map Grid.ofRows
private theorem box29512_3_gram47_run0_eq : (box29512_3_gram45_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_3_gram47_run0 := by decide +kernel

private theorem box29512_3_gram47_run : box29512_3_gram45_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_3_gram47_run0 :=
  box29512_3_gram47_run0_eq

private def box29512_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram47_run0 0 0 4 8 (-75714940659644) false).map Grid.toRows)
private def box29512_3_gram47_left : Option (Grid 12) := box29512_3_gram47_leftRows.map Grid.ofRows
private theorem box29512_3_gram47_left_eq : splitChild? row29512Orientation.signs box29512_3_gram47_run0 0 0 4 8 (-75714940659644) false = box29512_3_gram47_left := by decide +kernel

private def box29512_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram47_run0 0 0 4 8 (-75714940659644) true).map Grid.toRows)
private def box29512_3_gram47_right : Option (Grid 12) := box29512_3_gram47_rightRows.map Grid.ofRows
private theorem box29512_3_gram47_right_eq : splitChild? row29512Orientation.signs box29512_3_gram47_run0 0 0 4 8 (-75714940659644) true = box29512_3_gram47_right := by decide +kernel

private def box29512_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram47_left.bind (run row29512Orientation.signs 17 0xa165a6846481618761a5a1846487a187647276818740a685a7848731428083408140))).map Grid.toRows)
private def box29512_3_gram48_run0 : Option (Grid 12) := box29512_3_gram48_run0Rows.map Grid.ofRows
private theorem box29512_3_gram48_run0_eq : (box29512_3_gram47_left.bind (run row29512Orientation.signs 17 0xa165a6846481618761a5a1846487a187647276818740a685a7848731428083408140)) = box29512_3_gram48_run0 := by decide +kernel

private theorem box29512_3_gram48_run : box29512_3_gram47_left.bind (run row29512Orientation.signs 17 0xa165a6846481618761a5a1846487a187647276818740a685a7848731428083408140) = box29512_3_gram48_run0 :=
  box29512_3_gram48_run0_eq

def box29512_3_gram48 : Tree 12 := .close 17 0xa165a6846481618761a5a1846487a187647276818740a685a7848731428083408140
private theorem box29512_3_gram48_checked : box29512_3_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram48_run (by decide +kernel)

private def box29512_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram47_right.bind (run row29512Orientation.signs 17 0xa165a684648161a5a1846487a1876187a685a7846472768187408731428083408140))).map Grid.toRows)
private def box29512_3_gram49_run0 : Option (Grid 12) := box29512_3_gram49_run0Rows.map Grid.ofRows
private theorem box29512_3_gram49_run0_eq : (box29512_3_gram47_right.bind (run row29512Orientation.signs 17 0xa165a684648161a5a1846487a1876187a685a7846472768187408731428083408140)) = box29512_3_gram49_run0 := by decide +kernel

private theorem box29512_3_gram49_run : box29512_3_gram47_right.bind (run row29512Orientation.signs 17 0xa165a684648161a5a1846487a1876187a685a7846472768187408731428083408140) = box29512_3_gram49_run0 :=
  box29512_3_gram49_run0_eq

def box29512_3_gram49 : Tree 12 := .close 17 0xa165a684648161a5a1846487a1876187a685a7846472768187408731428083408140
private theorem box29512_3_gram49_checked : box29512_3_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram49_run (by decide +kernel)

def box29512_3_gram47 : Tree 12 := .split 2 0x81308320 4 8 (-75714940659644) box29512_3_gram48 box29512_3_gram49
private theorem box29512_3_gram47_checked : box29512_3_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram47_run box29512_3_gram47_left_eq box29512_3_gram47_right_eq box29512_3_gram48_checked box29512_3_gram49_checked

def box29512_3_gram45 : Tree 12 := .split 0 0x0 0 8 (182293738467435) box29512_3_gram46 box29512_3_gram47
private theorem box29512_3_gram45_checked : box29512_3_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram45_run box29512_3_gram45_left_eq box29512_3_gram45_right_eq box29512_3_gram46_checked box29512_3_gram47_checked

def box29512_3_gram35 : Tree 12 := .split 0 0x0 4 8 (-87492275760244) box29512_3_gram36 box29512_3_gram45
private theorem box29512_3_gram35_checked : box29512_3_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram35_run box29512_3_gram35_left_eq box29512_3_gram35_right_eq box29512_3_gram36_checked box29512_3_gram45_checked

def box29512_3_gram29 : Tree 12 := .split 1 0x8374 0 8 (159321850168625) box29512_3_gram30 box29512_3_gram35
private theorem box29512_3_gram29_checked : box29512_3_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram29_run box29512_3_gram29_left_eq box29512_3_gram29_right_eq box29512_3_gram30_checked box29512_3_gram35_checked

private theorem box29512_3_gram50_run : box29512_3_gram28_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram28_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram28_right

private def box29512_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram28_right 0 0 0 8 (159321850168625) false).map Grid.toRows)
private def box29512_3_gram50_left : Option (Grid 12) := box29512_3_gram50_leftRows.map Grid.ofRows
private theorem box29512_3_gram50_left_eq : splitChild? row29512Orientation.signs box29512_3_gram28_right 0 0 0 8 (159321850168625) false = box29512_3_gram50_left := by decide +kernel

private def box29512_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram28_right 0 0 0 8 (159321850168625) true).map Grid.toRows)
private def box29512_3_gram50_right : Option (Grid 12) := box29512_3_gram50_rightRows.map Grid.ofRows
private theorem box29512_3_gram50_right_eq : splitChild? row29512Orientation.signs box29512_3_gram28_right 0 0 0 8 (159321850168625) true = box29512_3_gram50_right := by decide +kernel

private def box29512_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram50_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_3_gram51_run0 : Option (Grid 12) := box29512_3_gram51_run0Rows.map Grid.ofRows
private theorem box29512_3_gram51_run0_eq : (box29512_3_gram50_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_3_gram51_run0 := by decide +kernel

private theorem box29512_3_gram51_run : box29512_3_gram50_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_3_gram51_run0 :=
  box29512_3_gram51_run0_eq

def box29512_3_gram51 : Tree 12 := .close 3 0x847242808740
private theorem box29512_3_gram51_checked : box29512_3_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram51_run (by decide +kernel)

private theorem box29512_3_gram52_run : box29512_3_gram50_right.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram50_right :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram50_right

private def box29512_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram50_right 0 0 4 8 (-40382935357843) false).map Grid.toRows)
private def box29512_3_gram52_left : Option (Grid 12) := box29512_3_gram52_leftRows.map Grid.ofRows
private theorem box29512_3_gram52_left_eq : splitChild? row29512Orientation.signs box29512_3_gram50_right 0 0 4 8 (-40382935357843) false = box29512_3_gram52_left := by decide +kernel

private def box29512_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram50_right 0 0 4 8 (-40382935357843) true).map Grid.toRows)
private def box29512_3_gram52_right : Option (Grid 12) := box29512_3_gram52_rightRows.map Grid.ofRows
private theorem box29512_3_gram52_right_eq : splitChild? row29512Orientation.signs box29512_3_gram50_right 0 0 4 8 (-40382935357843) true = box29512_3_gram52_right := by decide +kernel

private theorem box29512_3_gram53_run : box29512_3_gram52_left.bind (run row29512Orientation.signs 0 0x0) = box29512_3_gram52_left :=
  run_from_zero row29512Orientation.signs 0 box29512_3_gram52_left

private def box29512_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram52_left 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box29512_3_gram53_left : Option (Grid 12) := box29512_3_gram53_leftRows.map Grid.ofRows
private theorem box29512_3_gram53_left_eq : splitChild? row29512Orientation.signs box29512_3_gram52_left 0 0 0 8 (182293738467435) false = box29512_3_gram53_left := by decide +kernel

private def box29512_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_3_gram52_left 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box29512_3_gram53_right : Option (Grid 12) := box29512_3_gram53_rightRows.map Grid.ofRows
private theorem box29512_3_gram53_right_eq : splitChild? row29512Orientation.signs box29512_3_gram52_left 0 0 0 8 (182293738467435) true = box29512_3_gram53_right := by decide +kernel

private def box29512_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram53_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_3_gram54_run0 : Option (Grid 12) := box29512_3_gram54_run0Rows.map Grid.ofRows
private theorem box29512_3_gram54_run0_eq : (box29512_3_gram53_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_3_gram54_run0 := by decide +kernel

private theorem box29512_3_gram54_run : box29512_3_gram53_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_3_gram54_run0 :=
  box29512_3_gram54_run0_eq

def box29512_3_gram54 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_3_gram54_checked : box29512_3_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box29512_3_gram54_run (by decide +kernel)

private def box29512_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram53_right.bind (run row29512Orientation.signs 20 0x918797b69681768196b761a5a165a184a1876187a784718476829781874087318340814081308320))).map Grid.toRows)
private def box29512_3_gram55_run0 : Option (Grid 12) := box29512_3_gram55_run0Rows.map Grid.ofRows
private theorem box29512_3_gram55_run0_eq : (box29512_3_gram53_right.bind (run row29512Orientation.signs 20 0x918797b69681768196b761a5a165a184a1876187a784718476829781874087318340814081308320)) = box29512_3_gram55_run0 := by decide +kernel

private theorem box29512_3_gram55_run : box29512_3_gram53_right.bind (run row29512Orientation.signs 20 0x918797b69681768196b761a5a165a184a1876187a784718476829781874087318340814081308320) = box29512_3_gram55_run0 :=
  box29512_3_gram55_run0_eq

def box29512_3_gram55 : Tree 12 := .close 20 0x918797b69681768196b761a5a165a184a1876187a784718476829781874087318340814081308320
private theorem box29512_3_gram55_checked : box29512_3_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram55_run (by decide +kernel)

def box29512_3_gram53 : Tree 12 := .split 0 0x0 0 8 (182293738467435) box29512_3_gram54 box29512_3_gram55
private theorem box29512_3_gram53_checked : box29512_3_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box29512_3_gram53_run box29512_3_gram53_left_eq box29512_3_gram53_right_eq box29512_3_gram54_checked box29512_3_gram55_checked

private def box29512_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_3_gram52_right.bind (run row29512Orientation.signs 17 0x83b9b387b87683747682874087939743948183417340814081307084837487424280))).map Grid.toRows)
private def box29512_3_gram56_run0 : Option (Grid 12) := box29512_3_gram56_run0Rows.map Grid.ofRows
private theorem box29512_3_gram56_run0_eq : (box29512_3_gram52_right.bind (run row29512Orientation.signs 17 0x83b9b387b87683747682874087939743948183417340814081307084837487424280)) = box29512_3_gram56_run0 := by decide +kernel

private theorem box29512_3_gram56_run : box29512_3_gram52_right.bind (run row29512Orientation.signs 17 0x83b9b387b87683747682874087939743948183417340814081307084837487424280) = box29512_3_gram56_run0 :=
  box29512_3_gram56_run0_eq

def box29512_3_gram56 : Tree 12 := .close 17 0x83b9b387b87683747682874087939743948183417340814081307084837487424280
private theorem box29512_3_gram56_checked : box29512_3_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box29512_3_gram56_run (by decide +kernel)

def box29512_3_gram52 : Tree 12 := .split 0 0x0 4 8 (-40382935357843) box29512_3_gram53 box29512_3_gram56
private theorem box29512_3_gram52_checked : box29512_3_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram52_run box29512_3_gram52_left_eq box29512_3_gram52_right_eq box29512_3_gram53_checked box29512_3_gram56_checked

def box29512_3_gram50 : Tree 12 := .split 0 0x0 0 8 (159321850168625) box29512_3_gram51 box29512_3_gram52
private theorem box29512_3_gram50_checked : box29512_3_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram50_run box29512_3_gram50_left_eq box29512_3_gram50_right_eq box29512_3_gram51_checked box29512_3_gram52_checked

def box29512_3_gram28 : Tree 12 := .split 0 0x0 4 8 (-63937605559043) box29512_3_gram29 box29512_3_gram50
private theorem box29512_3_gram28_checked : box29512_3_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram28_run box29512_3_gram28_left_eq box29512_3_gram28_right_eq box29512_3_gram29_checked box29512_3_gram50_checked

def box29512_3_gram26 : Tree 12 := .split 0 0x0 0 8 (113378073571005) box29512_3_gram27 box29512_3_gram28
private theorem box29512_3_gram26_checked : box29512_3_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_3_gram26_run box29512_3_gram26_left_eq box29512_3_gram26_right_eq box29512_3_gram27_checked box29512_3_gram28_checked

def box29512_3_gram0 : Tree 12 := .split 12 0xa74021306320a98654a3a153a04342703270734071407310 4 8 (-111046945961444) box29512_3_gram1 box29512_3_gram26
private theorem box29512_3_gram0_checked : box29512_3_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_3_start = true :=
  Tree.checkToFrom_split_eq box29512_3_gram0_run box29512_3_gram0_left_eq box29512_3_gram0_right_eq box29512_3_gram1_checked box29512_3_gram26_checked

def box29512_3 : CoherenceTree 12 := .box box29512_3_gram0

theorem box29512_3_checked : box29512_3.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29512_3_gram0)
    box29512_3_start_eq box29512_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
