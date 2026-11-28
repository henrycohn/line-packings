module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11137_7_start : Option (Grid 12) := box11137_7_startRows.map Grid.ofRows
private theorem box11137_7_start_eq : (some (angleStart row11137Pattern row11137Cuts (206373934487043, 206743370393976))) = box11137_7_start := by decide +kernel

private def box11137_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_start.bind (run row11137Orientation.signs 14 0x40216597519751a395b793a753a7ba97a18782a493846384b184a083))).map Grid.toRows)
private def box11137_7_gram0_run0 : Option (Grid 12) := box11137_7_gram0_run0Rows.map Grid.ofRows
private theorem box11137_7_gram0_run0_eq : (box11137_7_start.bind (run row11137Orientation.signs 14 0x40216597519751a395b793a753a7ba97a18782a493846384b184a083)) = box11137_7_gram0_run0 := by decide +kernel

private theorem box11137_7_gram0_run : box11137_7_start.bind (run row11137Orientation.signs 14 0x40216597519751a395b793a753a7ba97a18782a493846384b184a083) = box11137_7_gram0_run0 :=
  box11137_7_gram0_run0_eq

private def box11137_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram0_run0 0 0 1 10 (99861638987948) false).map Grid.toRows)
private def box11137_7_gram0_left : Option (Grid 12) := box11137_7_gram0_leftRows.map Grid.ofRows
private theorem box11137_7_gram0_left_eq : splitChild? row11137Orientation.signs box11137_7_gram0_run0 0 0 1 10 (99861638987948) false = box11137_7_gram0_left := by decide +kernel

private def box11137_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram0_run0 0 0 1 10 (99861638987948) true).map Grid.toRows)
private def box11137_7_gram0_right : Option (Grid 12) := box11137_7_gram0_rightRows.map Grid.ofRows
private theorem box11137_7_gram0_right_eq : splitChild? row11137Orientation.signs box11137_7_gram0_run0 0 0 1 10 (99861638987948) true = box11137_7_gram0_right := by decide +kernel

private def box11137_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram0_left.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b56381ba71a671b271726121a0b197916472a3a1837183a243814343818431a0313210b17561a4b184a16481a38143a6712140431063a781a7519771a391a7a16440a1a671a641a031))).map Grid.toRows)
private def box11137_7_gram1_run0 : Option (Grid 12) := box11137_7_gram1_run0Rows.map Grid.ofRows
private theorem box11137_7_gram1_run0_eq : (box11137_7_gram0_left.bind (run row11137Orientation.signs 32 0x321032a632762176a2b572b56381ba71a671b271726121a0b197916472a3a1837183a243814343818431a0313210b17561a4b184a16481a38143a6712140431063a781a7519771a391a7a16440a1a671a641a031)) = box11137_7_gram1_run0 := by decide +kernel

private def box11137_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram1_run0.bind (run row11137Orientation.signs 10 0x321032a632762176a2b572b56381ba71a671b271))).map Grid.toRows)
private def box11137_7_gram1_run32 : Option (Grid 12) := box11137_7_gram1_run32Rows.map Grid.ofRows
private theorem box11137_7_gram1_run32_eq : (box11137_7_gram1_run0.bind (run row11137Orientation.signs 10 0x321032a632762176a2b572b56381ba71a671b271)) = box11137_7_gram1_run32 := by decide +kernel

private theorem box11137_7_gram1_run : box11137_7_gram0_left.bind (run row11137Orientation.signs 42 0x321032a632762176a2b572b56381ba71a671b271726121a0b197916472a3a1837183a243814343818431a0313210b17561a4b184a16481a38143a6712140431063a781a7519771a391a7a16440a1a671a641a031) = box11137_7_gram1_run32 :=
  run_from_eq row11137Orientation.signs 32 10 0x321032a632762176a2b572b56381ba71a671b271726121a0b197916472a3a1837183a243814343818431a0313210b17561a4b184a16481a38143a6712140431063a781a7519771a391a7a16440a1a671a641a031 box11137_7_gram1_run0_eq (box11137_7_gram1_run32_eq)

def box11137_7_gram1 : Tree 12 := .close 42 0x321032a632762176a2b572b56381ba71a671b271726121a0b197916472a3a1837183a243814343818431a0313210b17561a4b184a16481a38143a6712140431063a781a7519771a391a7a16440a1a671a641a031
private theorem box11137_7_gram1_checked : box11137_7_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram1_run (by decide +kernel)

private def box11137_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram0_right.bind (run row11137Orientation.signs 5 0x72a332109041214081a3))).map Grid.toRows)
private def box11137_7_gram2_run0 : Option (Grid 12) := box11137_7_gram2_run0Rows.map Grid.ofRows
private theorem box11137_7_gram2_run0_eq : (box11137_7_gram0_right.bind (run row11137Orientation.signs 5 0x72a332109041214081a3)) = box11137_7_gram2_run0 := by decide +kernel

private theorem box11137_7_gram2_run : box11137_7_gram0_right.bind (run row11137Orientation.signs 5 0x72a332109041214081a3) = box11137_7_gram2_run0 :=
  box11137_7_gram2_run0_eq

private def box11137_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram2_run0 0 0 1 10 (134419716826057) false).map Grid.toRows)
private def box11137_7_gram2_left : Option (Grid 12) := box11137_7_gram2_leftRows.map Grid.ofRows
private theorem box11137_7_gram2_left_eq : splitChild? row11137Orientation.signs box11137_7_gram2_run0 0 0 1 10 (134419716826057) false = box11137_7_gram2_left := by decide +kernel

private def box11137_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram2_run0 0 0 1 10 (134419716826057) true).map Grid.toRows)
private def box11137_7_gram2_right : Option (Grid 12) := box11137_7_gram2_rightRows.map Grid.ofRows
private theorem box11137_7_gram2_right_eq : splitChild? row11137Orientation.signs box11137_7_gram2_run0 0 0 1 10 (134419716826057) true = box11137_7_gram2_right := by decide +kernel

private theorem box11137_7_gram3_run : box11137_7_gram2_left.bind (run row11137Orientation.signs 0 0x0) = box11137_7_gram2_left :=
  run_from_zero row11137Orientation.signs 0 box11137_7_gram2_left

private def box11137_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram2_left 0 0 1 10 (117140677907002) false).map Grid.toRows)
private def box11137_7_gram3_left : Option (Grid 12) := box11137_7_gram3_leftRows.map Grid.ofRows
private theorem box11137_7_gram3_left_eq : splitChild? row11137Orientation.signs box11137_7_gram2_left 0 0 1 10 (117140677907002) false = box11137_7_gram3_left := by decide +kernel

private def box11137_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram2_left 0 0 1 10 (117140677907002) true).map Grid.toRows)
private def box11137_7_gram3_right : Option (Grid 12) := box11137_7_gram3_rightRows.map Grid.ofRows
private theorem box11137_7_gram3_right_eq : splitChild? row11137Orientation.signs box11137_7_gram2_left 0 0 1 10 (117140677907002) true = box11137_7_gram3_right := by decide +kernel

private def box11137_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram3_left.bind (run row11137Orientation.signs 14 0xa095a964506290a16081a6718671657151a091a781a771a350a1a031))).map Grid.toRows)
private def box11137_7_gram4_run0 : Option (Grid 12) := box11137_7_gram4_run0Rows.map Grid.ofRows
private theorem box11137_7_gram4_run0_eq : (box11137_7_gram3_left.bind (run row11137Orientation.signs 14 0xa095a964506290a16081a6718671657151a091a781a771a350a1a031)) = box11137_7_gram4_run0 := by decide +kernel

private theorem box11137_7_gram4_run : box11137_7_gram3_left.bind (run row11137Orientation.signs 14 0xa095a964506290a16081a6718671657151a091a781a771a350a1a031) = box11137_7_gram4_run0 :=
  box11137_7_gram4_run0_eq

def box11137_7_gram4 : Tree 12 := .close 14 0xa095a964506290a16081a6718671657151a091a781a771a350a1a031
private theorem box11137_7_gram4_checked : box11137_7_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram4_run (by decide +kernel)

private def box11137_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram3_right.bind (run row11137Orientation.signs 2 0x708181a3))).map Grid.toRows)
private def box11137_7_gram5_run0 : Option (Grid 12) := box11137_7_gram5_run0Rows.map Grid.ofRows
private theorem box11137_7_gram5_run0_eq : (box11137_7_gram3_right.bind (run row11137Orientation.signs 2 0x708181a3)) = box11137_7_gram5_run0 := by decide +kernel

private theorem box11137_7_gram5_run : box11137_7_gram3_right.bind (run row11137Orientation.signs 2 0x708181a3) = box11137_7_gram5_run0 :=
  box11137_7_gram5_run0_eq

private def box11137_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram5_run0 0 0 1 10 (125780197366529) false).map Grid.toRows)
private def box11137_7_gram5_left : Option (Grid 12) := box11137_7_gram5_leftRows.map Grid.ofRows
private theorem box11137_7_gram5_left_eq : splitChild? row11137Orientation.signs box11137_7_gram5_run0 0 0 1 10 (125780197366529) false = box11137_7_gram5_left := by decide +kernel

private def box11137_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram5_run0 0 0 1 10 (125780197366529) true).map Grid.toRows)
private def box11137_7_gram5_right : Option (Grid 12) := box11137_7_gram5_rightRows.map Grid.ofRows
private theorem box11137_7_gram5_right_eq : splitChild? row11137Orientation.signs box11137_7_gram5_run0 0 0 1 10 (125780197366529) true = box11137_7_gram5_right := by decide +kernel

private def box11137_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram5_left.bind (run row11137Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box11137_7_gram6_run0 : Option (Grid 12) := box11137_7_gram6_run0Rows.map Grid.ofRows
private theorem box11137_7_gram6_run0_eq : (box11137_7_gram5_left.bind (run row11137Orientation.signs 1 0x91a4)) = box11137_7_gram6_run0 := by decide +kernel

private theorem box11137_7_gram6_run : box11137_7_gram5_left.bind (run row11137Orientation.signs 1 0x91a4) = box11137_7_gram6_run0 :=
  box11137_7_gram6_run0_eq

private def box11137_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram6_run0 0 0 1 10 (121460437636765) false).map Grid.toRows)
private def box11137_7_gram6_left : Option (Grid 12) := box11137_7_gram6_leftRows.map Grid.ofRows
private theorem box11137_7_gram6_left_eq : splitChild? row11137Orientation.signs box11137_7_gram6_run0 0 0 1 10 (121460437636765) false = box11137_7_gram6_left := by decide +kernel

private def box11137_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram6_run0 0 0 1 10 (121460437636765) true).map Grid.toRows)
private def box11137_7_gram6_right : Option (Grid 12) := box11137_7_gram6_rightRows.map Grid.ofRows
private theorem box11137_7_gram6_right_eq : splitChild? row11137Orientation.signs box11137_7_gram6_run0 0 0 1 10 (121460437636765) true = box11137_7_gram6_right := by decide +kernel

private def box11137_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram6_left.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a9519771a390a390a140a1a031))).map Grid.toRows)
private def box11137_7_gram7_run0 : Option (Grid 12) := box11137_7_gram7_run0Rows.map Grid.ofRows
private theorem box11137_7_gram7_run0_eq : (box11137_7_gram6_left.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a9519771a390a390a140a1a031)) = box11137_7_gram7_run0 := by decide +kernel

private theorem box11137_7_gram7_run : box11137_7_gram6_left.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a9519771a390a390a140a1a031) = box11137_7_gram7_run0 :=
  box11137_7_gram7_run0_eq

def box11137_7_gram7 : Tree 12 := .close 13 0x52a1a25151a021a0a250a24050a9519771a390a390a140a1a031
private theorem box11137_7_gram7_checked : box11137_7_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram7_run (by decide +kernel)

private theorem box11137_7_gram8_run : box11137_7_gram6_right.bind (run row11137Orientation.signs 0 0x0) = box11137_7_gram6_right :=
  run_from_zero row11137Orientation.signs 0 box11137_7_gram6_right

private def box11137_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram6_right 0 0 1 10 (123620317501647) false).map Grid.toRows)
private def box11137_7_gram8_left : Option (Grid 12) := box11137_7_gram8_leftRows.map Grid.ofRows
private theorem box11137_7_gram8_left_eq : splitChild? row11137Orientation.signs box11137_7_gram6_right 0 0 1 10 (123620317501647) false = box11137_7_gram8_left := by decide +kernel

private def box11137_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram6_right 0 0 1 10 (123620317501647) true).map Grid.toRows)
private def box11137_7_gram8_right : Option (Grid 12) := box11137_7_gram8_rightRows.map Grid.ofRows
private theorem box11137_7_gram8_right_eq : splitChild? row11137Orientation.signs box11137_7_gram6_right 0 0 1 10 (123620317501647) true = box11137_7_gram8_right := by decide +kernel

private def box11137_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram8_left.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a9519771a390a390a140a1a031))).map Grid.toRows)
private def box11137_7_gram9_run0 : Option (Grid 12) := box11137_7_gram9_run0Rows.map Grid.ofRows
private theorem box11137_7_gram9_run0_eq : (box11137_7_gram8_left.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a9519771a390a390a140a1a031)) = box11137_7_gram9_run0 := by decide +kernel

private theorem box11137_7_gram9_run : box11137_7_gram8_left.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a9519771a390a390a140a1a031) = box11137_7_gram9_run0 :=
  box11137_7_gram9_run0_eq

def box11137_7_gram9 : Tree 12 := .close 12 0xa25151a021a0a250a24050a9519771a390a390a140a1a031
private theorem box11137_7_gram9_checked : box11137_7_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram9_run (by decide +kernel)

private def box11137_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram8_right.bind (run row11137Orientation.signs 7 0x91645062608161a481a3a671a041))).map Grid.toRows)
private def box11137_7_gram10_run0 : Option (Grid 12) := box11137_7_gram10_run0Rows.map Grid.ofRows
private theorem box11137_7_gram10_run0_eq : (box11137_7_gram8_right.bind (run row11137Orientation.signs 7 0x91645062608161a481a3a671a041)) = box11137_7_gram10_run0 := by decide +kernel

private theorem box11137_7_gram10_run : box11137_7_gram8_right.bind (run row11137Orientation.signs 7 0x91645062608161a481a3a671a041) = box11137_7_gram10_run0 :=
  box11137_7_gram10_run0_eq

private def box11137_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram10_run0 0 0 0 10 (24002719984932) false).map Grid.toRows)
private def box11137_7_gram10_left : Option (Grid 12) := box11137_7_gram10_leftRows.map Grid.ofRows
private theorem box11137_7_gram10_left_eq : splitChild? row11137Orientation.signs box11137_7_gram10_run0 0 0 0 10 (24002719984932) false = box11137_7_gram10_left := by decide +kernel

private def box11137_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram10_run0 0 0 0 10 (24002719984932) true).map Grid.toRows)
private def box11137_7_gram10_right : Option (Grid 12) := box11137_7_gram10_rightRows.map Grid.ofRows
private theorem box11137_7_gram10_right_eq : splitChild? row11137Orientation.signs box11137_7_gram10_run0 0 0 0 10 (24002719984932) true = box11137_7_gram10_right := by decide +kernel

private def box11137_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram10_left.bind (run row11137Orientation.signs 1 0x30a1))).map Grid.toRows)
private def box11137_7_gram11_run0 : Option (Grid 12) := box11137_7_gram11_run0Rows.map Grid.ofRows
private theorem box11137_7_gram11_run0_eq : (box11137_7_gram10_left.bind (run row11137Orientation.signs 1 0x30a1)) = box11137_7_gram11_run0 := by decide +kernel

private theorem box11137_7_gram11_run : box11137_7_gram10_left.bind (run row11137Orientation.signs 1 0x30a1) = box11137_7_gram11_run0 :=
  box11137_7_gram11_run0_eq

def box11137_7_gram11 : Tree 12 := .close 1 0x30a1
private theorem box11137_7_gram11_checked : box11137_7_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram11_run (by decide +kernel)

private def box11137_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram10_right.bind (run row11137Orientation.signs 9 0x54a0542050a990a550a490a390a140a1a031))).map Grid.toRows)
private def box11137_7_gram12_run0 : Option (Grid 12) := box11137_7_gram12_run0Rows.map Grid.ofRows
private theorem box11137_7_gram12_run0_eq : (box11137_7_gram10_right.bind (run row11137Orientation.signs 9 0x54a0542050a990a550a490a390a140a1a031)) = box11137_7_gram12_run0 := by decide +kernel

private theorem box11137_7_gram12_run : box11137_7_gram10_right.bind (run row11137Orientation.signs 9 0x54a0542050a990a550a490a390a140a1a031) = box11137_7_gram12_run0 :=
  box11137_7_gram12_run0_eq

def box11137_7_gram12 : Tree 12 := .close 9 0x54a0542050a990a550a490a390a140a1a031
private theorem box11137_7_gram12_checked : box11137_7_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11137_7_gram12_run (by decide +kernel)

def box11137_7_gram10 : Tree 12 := .split 7 0x91645062608161a481a3a671a041 0 10 (24002719984932) box11137_7_gram11 box11137_7_gram12
private theorem box11137_7_gram10_checked : box11137_7_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram10_run box11137_7_gram10_left_eq box11137_7_gram10_right_eq box11137_7_gram11_checked box11137_7_gram12_checked

def box11137_7_gram8 : Tree 12 := .split 0 0x0 1 10 (123620317501647) box11137_7_gram9 box11137_7_gram10
private theorem box11137_7_gram8_checked : box11137_7_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram8_run box11137_7_gram8_left_eq box11137_7_gram8_right_eq box11137_7_gram9_checked box11137_7_gram10_checked

def box11137_7_gram6 : Tree 12 := .split 1 0x91a4 1 10 (121460437636765) box11137_7_gram7 box11137_7_gram8
private theorem box11137_7_gram6_checked : box11137_7_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box11137_7_gram6_run box11137_7_gram6_left_eq box11137_7_gram6_right_eq box11137_7_gram7_checked box11137_7_gram8_checked

private def box11137_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram5_right.bind (run row11137Orientation.signs 12 0x5496a2b5b295653253623240408163a781a343a1a671a041))).map Grid.toRows)
private def box11137_7_gram13_run0 : Option (Grid 12) := box11137_7_gram13_run0Rows.map Grid.ofRows
private theorem box11137_7_gram13_run0_eq : (box11137_7_gram5_right.bind (run row11137Orientation.signs 12 0x5496a2b5b295653253623240408163a781a343a1a671a041)) = box11137_7_gram13_run0 := by decide +kernel

private theorem box11137_7_gram13_run : box11137_7_gram5_right.bind (run row11137Orientation.signs 12 0x5496a2b5b295653253623240408163a781a343a1a671a041) = box11137_7_gram13_run0 :=
  box11137_7_gram13_run0_eq

private def box11137_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram13_run0 0 0 1 10 (130099957096293) false).map Grid.toRows)
private def box11137_7_gram13_left : Option (Grid 12) := box11137_7_gram13_leftRows.map Grid.ofRows
private theorem box11137_7_gram13_left_eq : splitChild? row11137Orientation.signs box11137_7_gram13_run0 0 0 1 10 (130099957096293) false = box11137_7_gram13_left := by decide +kernel

private def box11137_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram13_run0 0 0 1 10 (130099957096293) true).map Grid.toRows)
private def box11137_7_gram13_right : Option (Grid 12) := box11137_7_gram13_rightRows.map Grid.ofRows
private theorem box11137_7_gram13_right_eq : splitChild? row11137Orientation.signs box11137_7_gram13_run0 0 0 1 10 (130099957096293) true = box11137_7_gram13_right := by decide +kernel

private def box11137_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram13_left.bind (run row11137Orientation.signs 4 0x5362324091a443a1))).map Grid.toRows)
private def box11137_7_gram14_run0 : Option (Grid 12) := box11137_7_gram14_run0Rows.map Grid.ofRows
private theorem box11137_7_gram14_run0_eq : (box11137_7_gram13_left.bind (run row11137Orientation.signs 4 0x5362324091a443a1)) = box11137_7_gram14_run0 := by decide +kernel

private theorem box11137_7_gram14_run : box11137_7_gram13_left.bind (run row11137Orientation.signs 4 0x5362324091a443a1) = box11137_7_gram14_run0 :=
  box11137_7_gram14_run0_eq

private def box11137_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram14_run0 0 0 1 10 (127940077231411) false).map Grid.toRows)
private def box11137_7_gram14_left : Option (Grid 12) := box11137_7_gram14_leftRows.map Grid.ofRows
private theorem box11137_7_gram14_left_eq : splitChild? row11137Orientation.signs box11137_7_gram14_run0 0 0 1 10 (127940077231411) false = box11137_7_gram14_left := by decide +kernel

private def box11137_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram14_run0 0 0 1 10 (127940077231411) true).map Grid.toRows)
private def box11137_7_gram14_right : Option (Grid 12) := box11137_7_gram14_rightRows.map Grid.ofRows
private theorem box11137_7_gram14_right_eq : splitChild? row11137Orientation.signs box11137_7_gram14_run0 0 0 1 10 (127940077231411) true = box11137_7_gram14_right := by decide +kernel

private def box11137_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram14_left.bind (run row11137Orientation.signs 5 0x91645062608161a490a3))).map Grid.toRows)
private def box11137_7_gram15_run0 : Option (Grid 12) := box11137_7_gram15_run0Rows.map Grid.ofRows
private theorem box11137_7_gram15_run0_eq : (box11137_7_gram14_left.bind (run row11137Orientation.signs 5 0x91645062608161a490a3)) = box11137_7_gram15_run0 := by decide +kernel

private theorem box11137_7_gram15_run : box11137_7_gram14_left.bind (run row11137Orientation.signs 5 0x91645062608161a490a3) = box11137_7_gram15_run0 :=
  box11137_7_gram15_run0_eq

private def box11137_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram15_run0 0 0 0 10 (24903352010815) false).map Grid.toRows)
private def box11137_7_gram15_left : Option (Grid 12) := box11137_7_gram15_leftRows.map Grid.ofRows
private theorem box11137_7_gram15_left_eq : splitChild? row11137Orientation.signs box11137_7_gram15_run0 0 0 0 10 (24903352010815) false = box11137_7_gram15_left := by decide +kernel

private def box11137_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram15_run0 0 0 0 10 (24903352010815) true).map Grid.toRows)
private def box11137_7_gram15_right : Option (Grid 12) := box11137_7_gram15_rightRows.map Grid.ofRows
private theorem box11137_7_gram15_right_eq : splitChild? row11137Orientation.signs box11137_7_gram15_run0 0 0 0 10 (24903352010815) true = box11137_7_gram15_right := by decide +kernel

private def box11137_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram15_left.bind (run row11137Orientation.signs 15 0x40b8b497b087b0a5976484a374a3804350a243a140a17481a03143a0a240))).map Grid.toRows)
private def box11137_7_gram16_run0 : Option (Grid 12) := box11137_7_gram16_run0Rows.map Grid.ofRows
private theorem box11137_7_gram16_run0_eq : (box11137_7_gram15_left.bind (run row11137Orientation.signs 15 0x40b8b497b087b0a5976484a374a3804350a243a140a17481a03143a0a240)) = box11137_7_gram16_run0 := by decide +kernel

private theorem box11137_7_gram16_run : box11137_7_gram15_left.bind (run row11137Orientation.signs 15 0x40b8b497b087b0a5976484a374a3804350a243a140a17481a03143a0a240) = box11137_7_gram16_run0 :=
  box11137_7_gram16_run0_eq

def box11137_7_gram16 : Tree 12 := .close 15 0x40b8b497b087b0a5976484a374a3804350a243a140a17481a03143a0a240
private theorem box11137_7_gram16_checked : box11137_7_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram16_run (by decide +kernel)

private def box11137_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram15_right.bind (run row11137Orientation.signs 8 0x54a0542050a990a550a490a140a1a031))).map Grid.toRows)
private def box11137_7_gram17_run0 : Option (Grid 12) := box11137_7_gram17_run0Rows.map Grid.ofRows
private theorem box11137_7_gram17_run0_eq : (box11137_7_gram15_right.bind (run row11137Orientation.signs 8 0x54a0542050a990a550a490a140a1a031)) = box11137_7_gram17_run0 := by decide +kernel

private theorem box11137_7_gram17_run : box11137_7_gram15_right.bind (run row11137Orientation.signs 8 0x54a0542050a990a550a490a140a1a031) = box11137_7_gram17_run0 :=
  box11137_7_gram17_run0_eq

def box11137_7_gram17 : Tree 12 := .close 8 0x54a0542050a990a550a490a140a1a031
private theorem box11137_7_gram17_checked : box11137_7_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11137_7_gram17_run (by decide +kernel)

def box11137_7_gram15 : Tree 12 := .split 5 0x91645062608161a490a3 0 10 (24903352010815) box11137_7_gram16 box11137_7_gram17
private theorem box11137_7_gram15_checked : box11137_7_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11137_7_gram15_run box11137_7_gram15_left_eq box11137_7_gram15_right_eq box11137_7_gram16_checked box11137_7_gram17_checked

private def box11137_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram14_right.bind (run row11137Orientation.signs 32 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b17551a4b69491645062653260818671324063a7b4965496b67561a472a380735362653274814081a6718240324063a774a381a371a370a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_7_gram18_run0 : Option (Grid 12) := box11137_7_gram18_run0Rows.map Grid.ofRows
private theorem box11137_7_gram18_run0_eq : (box11137_7_gram14_right.bind (run row11137Orientation.signs 32 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b17551a4b69491645062653260818671324063a7b4965496b67561a472a380735362653274814081a6718240324063a774a381a371a370a343a140a1a671a041a031)) = box11137_7_gram18_run0 := by decide +kernel

private def box11137_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram18_run0.bind (run row11137Orientation.signs 28 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b175))).map Grid.toRows)
private def box11137_7_gram18_run32 : Option (Grid 12) := box11137_7_gram18_run32Rows.map Grid.ofRows
private theorem box11137_7_gram18_run32_eq : (box11137_7_gram18_run0.bind (run row11137Orientation.signs 28 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b175)) = box11137_7_gram18_run32 := by decide +kernel

private theorem box11137_7_gram18_run : box11137_7_gram14_right.bind (run row11137Orientation.signs 60 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b17551a4b69491645062653260818671324063a7b4965496b67561a472a380735362653274814081a6718240324063a774a381a371a370a343a140a1a671a041a031) = box11137_7_gram18_run32 :=
  run_from_eq row11137Orientation.signs 32 28 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b17551a4b69491645062653260818671324063a7b4965496b67561a472a380735362653274814081a6718240324063a774a381a371a370a343a140a1a671a041a031 box11137_7_gram18_run0_eq (box11137_7_gram18_run32_eq)

private def box11137_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram18_run32 0 0 0 10 (25801463293357) false).map Grid.toRows)
private def box11137_7_gram18_left : Option (Grid 12) := box11137_7_gram18_leftRows.map Grid.ofRows
private theorem box11137_7_gram18_left_eq : splitChild? row11137Orientation.signs box11137_7_gram18_run32 0 0 0 10 (25801463293357) false = box11137_7_gram18_left := by decide +kernel

private def box11137_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_7_gram18_run32 0 0 0 10 (25801463293357) true).map Grid.toRows)
private def box11137_7_gram18_right : Option (Grid 12) := box11137_7_gram18_rightRows.map Grid.ofRows
private theorem box11137_7_gram18_right_eq : splitChild? row11137Orientation.signs box11137_7_gram18_run32 0 0 0 10 (25801463293357) true = box11137_7_gram18_right := by decide +kernel

private def box11137_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram18_left.bind (run row11137Orientation.signs 9 0xb0a8ba97976474a3b04243a140a1a03143a0))).map Grid.toRows)
private def box11137_7_gram19_run0 : Option (Grid 12) := box11137_7_gram19_run0Rows.map Grid.ofRows
private theorem box11137_7_gram19_run0_eq : (box11137_7_gram18_left.bind (run row11137Orientation.signs 9 0xb0a8ba97976474a3b04243a140a1a03143a0)) = box11137_7_gram19_run0 := by decide +kernel

private theorem box11137_7_gram19_run : box11137_7_gram18_left.bind (run row11137Orientation.signs 9 0xb0a8ba97976474a3b04243a140a1a03143a0) = box11137_7_gram19_run0 :=
  box11137_7_gram19_run0_eq

def box11137_7_gram19 : Tree 12 := .close 9 0xb0a8ba97976474a3b04243a140a1a03143a0
private theorem box11137_7_gram19_checked : box11137_7_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box11137_7_gram19_run (by decide +kernel)

private def box11137_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram18_right.bind (run row11137Orientation.signs 15 0x20766094906470a3906270626052653253a192a190a150a140a1a03151a0))).map Grid.toRows)
private def box11137_7_gram20_run0 : Option (Grid 12) := box11137_7_gram20_run0Rows.map Grid.ofRows
private theorem box11137_7_gram20_run0_eq : (box11137_7_gram18_right.bind (run row11137Orientation.signs 15 0x20766094906470a3906270626052653253a192a190a150a140a1a03151a0)) = box11137_7_gram20_run0 := by decide +kernel

private theorem box11137_7_gram20_run : box11137_7_gram18_right.bind (run row11137Orientation.signs 15 0x20766094906470a3906270626052653253a192a190a150a140a1a03151a0) = box11137_7_gram20_run0 :=
  box11137_7_gram20_run0_eq

def box11137_7_gram20 : Tree 12 := .close 15 0x20766094906470a3906270626052653253a192a190a150a140a1a03151a0
private theorem box11137_7_gram20_checked : box11137_7_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11137_7_gram20_run (by decide +kernel)

def box11137_7_gram18 : Tree 12 := .split 60 0x50a172b551a4b28482a3a273b052b497b496549682b572b5b6946532b27185402130b4965496b6945043536254a1b671b197b496b675b17551a4b69491645062653260818671324063a7b4965496b67561a472a380735362653274814081a6718240324063a774a381a371a370a343a140a1a671a041a031 0 10 (25801463293357) box11137_7_gram19 box11137_7_gram20
private theorem box11137_7_gram18_checked : box11137_7_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram18_run box11137_7_gram18_left_eq box11137_7_gram18_right_eq box11137_7_gram19_checked box11137_7_gram20_checked

def box11137_7_gram14 : Tree 12 := .split 4 0x5362324091a443a1 1 10 (127940077231411) box11137_7_gram15 box11137_7_gram18
private theorem box11137_7_gram14_checked : box11137_7_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11137_7_gram14_run box11137_7_gram14_left_eq box11137_7_gram14_right_eq box11137_7_gram15_checked box11137_7_gram18_checked

private def box11137_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram13_right.bind (run row11137Orientation.signs 32 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5b29561a474a392a382a372a38073a253504353625062653254a1b681748160814081a671867182403240b17561a451a481a371a370a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_7_gram21_run0 : Option (Grid 12) := box11137_7_gram21_run0Rows.map Grid.ofRows
private theorem box11137_7_gram21_run0_eq : (box11137_7_gram13_right.bind (run row11137Orientation.signs 32 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5b29561a474a392a382a372a38073a253504353625062653254a1b681748160814081a671867182403240b17561a451a481a371a370a343a140a1a671a041a031)) = box11137_7_gram21_run0 := by decide +kernel

private def box11137_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram21_run0.bind (run row11137Orientation.signs 32 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5))).map Grid.toRows)
private def box11137_7_gram21_run32 : Option (Grid 12) := box11137_7_gram21_run32Rows.map Grid.ofRows
private theorem box11137_7_gram21_run32_eq : (box11137_7_gram21_run0.bind (run row11137Orientation.signs 32 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5)) = box11137_7_gram21_run32 := by decide +kernel

private def box11137_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram21_run32.bind (run row11137Orientation.signs 26 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b49654962176))).map Grid.toRows)
private def box11137_7_gram21_run64 : Option (Grid 12) := box11137_7_gram21_run64Rows.map Grid.ofRows
private theorem box11137_7_gram21_run64_eq : (box11137_7_gram21_run32.bind (run row11137Orientation.signs 26 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b49654962176)) = box11137_7_gram21_run64 := by decide +kernel

private theorem box11137_7_gram21_run : box11137_7_gram13_right.bind (run row11137Orientation.signs 90 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5b29561a474a392a382a372a38073a253504353625062653254a1b681748160814081a671867182403240b17561a451a481a371a370a343a140a1a671a041a031) = box11137_7_gram21_run64 :=
  run_from_eq row11137Orientation.signs 32 58 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5b29561a474a392a382a372a38073a253504353625062653254a1b681748160814081a671867182403240b17561a451a481a371a370a343a140a1a671a041a031 box11137_7_gram21_run0_eq (run_from_eq row11137Orientation.signs 32 26 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5 box11137_7_gram21_run32_eq (box11137_7_gram21_run64_eq))

def box11137_7_gram21 : Tree 12 := .close 90 0x312032ba21b8b386b186a2b582b5b694b2a382a3ba83b183a273b342b2717261b480218085403210b3a8b3a7ba97b4965496217682b572b5b694a964b042653254a1b681b271b497b197a687b496217672b5b17591a451a4b6949164b052b6814081867185402130b2a863a7b087b496549682a5b29561a474a392a382a372a38073a253504353625062653254a1b681748160814081a671867182403240b17561a451a481a371a370a343a140a1a671a041a031
private theorem box11137_7_gram21_checked : box11137_7_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_7_gram21_run (by decide +kernel)

def box11137_7_gram13 : Tree 12 := .split 12 0x5496a2b5b295653253623240408163a781a343a1a671a041 1 10 (130099957096293) box11137_7_gram14 box11137_7_gram21
private theorem box11137_7_gram13_checked : box11137_7_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram13_run box11137_7_gram13_left_eq box11137_7_gram13_right_eq box11137_7_gram14_checked box11137_7_gram21_checked

def box11137_7_gram5 : Tree 12 := .split 2 0x708181a3 1 10 (125780197366529) box11137_7_gram6 box11137_7_gram13
private theorem box11137_7_gram5_checked : box11137_7_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram5_run box11137_7_gram5_left_eq box11137_7_gram5_right_eq box11137_7_gram6_checked box11137_7_gram13_checked

def box11137_7_gram3 : Tree 12 := .split 0 0x0 1 10 (117140677907002) box11137_7_gram4 box11137_7_gram5
private theorem box11137_7_gram3_checked : box11137_7_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_7_gram3_run box11137_7_gram3_left_eq box11137_7_gram3_right_eq box11137_7_gram4_checked box11137_7_gram5_checked

private def box11137_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram2_right.bind (run row11137Orientation.signs 32 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7b197b49682b591849864916490a370a38073506253a143a1b68170816081408186718571b2717261a0312140a187b17561a481a371a351a370a340a1a671a031))).map Grid.toRows)
private def box11137_7_gram22_run0 : Option (Grid 12) := box11137_7_gram22_run0Rows.map Grid.ofRows
private theorem box11137_7_gram22_run0_eq : (box11137_7_gram2_right.bind (run row11137Orientation.signs 32 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7b197b49682b591849864916490a370a38073506253a143a1b68170816081408186718571b2717261a0312140a187b17561a481a371a351a370a340a1a671a031)) = box11137_7_gram22_run0 := by decide +kernel

private def box11137_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_7_gram22_run0.bind (run row11137Orientation.signs 26 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7))).map Grid.toRows)
private def box11137_7_gram22_run32 : Option (Grid 12) := box11137_7_gram22_run32Rows.map Grid.ofRows
private theorem box11137_7_gram22_run32_eq : (box11137_7_gram22_run0.bind (run row11137Orientation.signs 26 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7)) = box11137_7_gram22_run32 := by decide +kernel

private theorem box11137_7_gram22_run : box11137_7_gram2_right.bind (run row11137Orientation.signs 58 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7b197b49682b591849864916490a370a38073506253a143a1b68170816081408186718571b2717261a0312140a187b17561a481a371a351a370a340a1a671a031) = box11137_7_gram22_run32 :=
  run_from_eq row11137Orientation.signs 32 26 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7b197b49682b591849864916490a370a38073506253a143a1b68170816081408186718571b2717261a0312140a187b17561a481a371a351a370a340a1a671a031 box11137_7_gram22_run0_eq (box11137_7_gram22_run32_eq)

def box11137_7_gram22 : Tree 12 := .close 58 0x91409130931090b840b8b4969065b6949864b0738073b0526532b681b28190814081b27182403240214084b9b3a850a8b39863a7b197b49682b591849864916490a370a38073506253a143a1b68170816081408186718571b2717261a0312140a187b17561a481a371a351a370a340a1a671a031
private theorem box11137_7_gram22_checked : box11137_7_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_7_gram22_run (by decide +kernel)

def box11137_7_gram2 : Tree 12 := .split 5 0x72a332109041214081a3 1 10 (134419716826057) box11137_7_gram3 box11137_7_gram22
private theorem box11137_7_gram2_checked : box11137_7_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_7_gram2_run box11137_7_gram2_left_eq box11137_7_gram2_right_eq box11137_7_gram3_checked box11137_7_gram22_checked

def box11137_7_gram0 : Tree 12 := .split 14 0x40216597519751a395b793a753a7ba97a18782a493846384b184a083 1 10 (99861638987948) box11137_7_gram1 box11137_7_gram2
private theorem box11137_7_gram0_checked : box11137_7_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_7_start = true :=
  Tree.checkToFrom_split_eq box11137_7_gram0_run box11137_7_gram0_left_eq box11137_7_gram0_right_eq box11137_7_gram1_checked box11137_7_gram2_checked

def box11137_7 : CoherenceTree 12 := .box box11137_7_gram0

theorem box11137_7_checked : box11137_7.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11137_7_gram0)
    box11137_7_start_eq box11137_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
