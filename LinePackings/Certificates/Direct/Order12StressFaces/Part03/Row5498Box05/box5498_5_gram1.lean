module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box05.Bounds

/-! # Gram checks for row 5498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram0_left.bind (run row5498Orientation.signs 8 0x213032107263506260323261213032103261))).map Grid.toRows)
private def box5498_5_gram1_run0 : Option (Grid 12) := box5498_5_gram1_run0Rows.map Grid.ofRows
private theorem box5498_5_gram1_run0_eq : (box5498_5_gram0_left.bind (run row5498Orientation.signs 8 0x213032107263506260323261213032103261)) = box5498_5_gram1_run0 := by decide +kernel

private def box5498_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram1_run0.bind (run row5498Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5498_5_gram1_run8 : Option (Grid 12) := box5498_5_gram1_run8Rows.map Grid.ofRows
private theorem box5498_5_gram1_run8_eq : (box5498_5_gram1_run0.bind (run row5498Orientation.signs 1 0x2130)) = box5498_5_gram1_run8 := by decide +kernel

private theorem box5498_5_gram1_run : box5498_5_gram0_left.bind (run row5498Orientation.signs 9 0x213032107263506260323261213032103261) = box5498_5_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x213032107263506260323261213032103261 box5498_5_gram1_run0_eq (box5498_5_gram1_run8_eq)

private def box5498_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_run8 0 0 3 8 (112494026408898) false).map Grid.toRows)
private def box5498_5_gram1_left : Option (Grid 12) := box5498_5_gram1_leftRows.map Grid.ofRows
private theorem box5498_5_gram1_left_eq : splitChild? row5498Orientation.signs box5498_5_gram1_run8 0 0 3 8 (112494026408898) false = box5498_5_gram1_left := by decide +kernel

private def box5498_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_run8 0 0 3 8 (112494026408898) true).map Grid.toRows)
private def box5498_5_gram1_right : Option (Grid 12) := box5498_5_gram1_rightRows.map Grid.ofRows
private theorem box5498_5_gram1_right_eq : splitChild? row5498Orientation.signs box5498_5_gram1_run8 0 0 3 8 (112494026408898) true = box5498_5_gram1_right := by decide +kernel

private theorem box5498_5_gram2_run : box5498_5_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram1_left

private def box5498_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_left 0 0 2 8 (-159249262494504) false).map Grid.toRows)
private def box5498_5_gram2_left : Option (Grid 12) := box5498_5_gram2_leftRows.map Grid.ofRows
private theorem box5498_5_gram2_left_eq : splitChild? row5498Orientation.signs box5498_5_gram1_left 0 0 2 8 (-159249262494504) false = box5498_5_gram2_left := by decide +kernel

private def box5498_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_left 0 0 2 8 (-159249262494504) true).map Grid.toRows)
private def box5498_5_gram2_right : Option (Grid 12) := box5498_5_gram2_rightRows.map Grid.ofRows
private theorem box5498_5_gram2_right_eq : splitChild? row5498Orientation.signs box5498_5_gram1_left 0 0 2 8 (-159249262494504) true = box5498_5_gram2_right := by decide +kernel

private def box5498_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_5_gram3_run0 : Option (Grid 12) := box5498_5_gram3_run0Rows.map Grid.ofRows
private theorem box5498_5_gram3_run0_eq : (box5498_5_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_5_gram3_run0 := by decide +kernel

private theorem box5498_5_gram3_run : box5498_5_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_5_gram3_run0 :=
  box5498_5_gram3_run0_eq

private def box5498_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram3_run0 0 0 3 8 (65738790323292) false).map Grid.toRows)
private def box5498_5_gram3_left : Option (Grid 12) := box5498_5_gram3_leftRows.map Grid.ofRows
private theorem box5498_5_gram3_left_eq : splitChild? row5498Orientation.signs box5498_5_gram3_run0 0 0 3 8 (65738790323292) false = box5498_5_gram3_left := by decide +kernel

private def box5498_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram3_run0 0 0 3 8 (65738790323292) true).map Grid.toRows)
private def box5498_5_gram3_right : Option (Grid 12) := box5498_5_gram3_rightRows.map Grid.ofRows
private theorem box5498_5_gram3_right_eq : splitChild? row5498Orientation.signs box5498_5_gram3_run0 0 0 3 8 (65738790323292) true = box5498_5_gram3_right := by decide +kernel

private def box5498_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram3_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_5_gram4_run0 : Option (Grid 12) := box5498_5_gram4_run0Rows.map Grid.ofRows
private theorem box5498_5_gram4_run0_eq : (box5498_5_gram3_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_5_gram4_run0 := by decide +kernel

private theorem box5498_5_gram4_run : box5498_5_gram3_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_5_gram4_run0 :=
  box5498_5_gram4_run0_eq

private def box5498_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram4_run0 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram4_left : Option (Grid 12) := box5498_5_gram4_leftRows.map Grid.ofRows
private theorem box5498_5_gram4_left_eq : splitChild? row5498Orientation.signs box5498_5_gram4_run0 0 0 2 3 (80429427495512) false = box5498_5_gram4_left := by decide +kernel

private def box5498_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram4_run0 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram4_right : Option (Grid 12) := box5498_5_gram4_rightRows.map Grid.ofRows
private theorem box5498_5_gram4_right_eq : splitChild? row5498Orientation.signs box5498_5_gram4_run0 0 0 2 3 (80429427495512) true = box5498_5_gram4_right := by decide +kernel

private def box5498_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram4_left.bind (run row5498Orientation.signs 4 0x2130532050626032))).map Grid.toRows)
private def box5498_5_gram5_run0 : Option (Grid 12) := box5498_5_gram5_run0Rows.map Grid.ofRows
private theorem box5498_5_gram5_run0_eq : (box5498_5_gram4_left.bind (run row5498Orientation.signs 4 0x2130532050626032)) = box5498_5_gram5_run0 := by decide +kernel

private theorem box5498_5_gram5_run : box5498_5_gram4_left.bind (run row5498Orientation.signs 4 0x2130532050626032) = box5498_5_gram5_run0 :=
  box5498_5_gram5_run0_eq

private def box5498_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram5_run0 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram5_left : Option (Grid 12) := box5498_5_gram5_leftRows.map Grid.ofRows
private theorem box5498_5_gram5_left_eq : splitChild? row5498Orientation.signs box5498_5_gram5_run0 0 0 2 8 (-182626880537307) false = box5498_5_gram5_left := by decide +kernel

private def box5498_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram5_run0 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram5_right : Option (Grid 12) := box5498_5_gram5_rightRows.map Grid.ofRows
private theorem box5498_5_gram5_right_eq : splitChild? row5498Orientation.signs box5498_5_gram5_run0 0 0 2 8 (-182626880537307) true = box5498_5_gram5_right := by decide +kernel

private def box5498_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram5_left.bind (run row5498Orientation.signs 8 0x853253873285835275835382536265828652))).map Grid.toRows)
private def box5498_5_gram6_run0 : Option (Grid 12) := box5498_5_gram6_run0Rows.map Grid.ofRows
private theorem box5498_5_gram6_run0_eq : (box5498_5_gram5_left.bind (run row5498Orientation.signs 8 0x853253873285835275835382536265828652)) = box5498_5_gram6_run0 := by decide +kernel

private def box5498_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram6_run0.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_5_gram6_run8 : Option (Grid 12) := box5498_5_gram6_run8Rows.map Grid.ofRows
private theorem box5498_5_gram6_run8_eq : (box5498_5_gram6_run0.bind (run row5498Orientation.signs 1 0x8532)) = box5498_5_gram6_run8 := by decide +kernel

private theorem box5498_5_gram6_run : box5498_5_gram5_left.bind (run row5498Orientation.signs 9 0x853253873285835275835382536265828652) = box5498_5_gram6_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x853253873285835275835382536265828652 box5498_5_gram6_run0_eq (box5498_5_gram6_run8_eq)

def box5498_5_gram6 : Tree 12 := .close 9 0x853253873285835275835382536265828652
private theorem box5498_5_gram6_checked : box5498_5_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram6_run (by decide +kernel)

private def box5498_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132))).map Grid.toRows)
private def box5498_5_gram7_run0 : Option (Grid 12) := box5498_5_gram7_run0Rows.map Grid.ofRows
private theorem box5498_5_gram7_run0_eq : (box5498_5_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132)) = box5498_5_gram7_run0 := by decide +kernel

private theorem box5498_5_gram7_run : box5498_5_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132) = box5498_5_gram7_run0 :=
  box5498_5_gram7_run0_eq

def box5498_5_gram7 : Tree 12 := .close 8 0x71327231728532857583718353828132
private theorem box5498_5_gram7_checked : box5498_5_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram7_run (by decide +kernel)

def box5498_5_gram5 : Tree 12 := .split 4 0x2130532050626032 2 8 (-182626880537307) box5498_5_gram6 box5498_5_gram7
private theorem box5498_5_gram5_checked : box5498_5_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram5_run box5498_5_gram5_left_eq box5498_5_gram5_right_eq box5498_5_gram6_checked box5498_5_gram7_checked

private def box5498_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram4_right.bind (run row5498Orientation.signs 8 0x532032105062603221303210213032102130))).map Grid.toRows)
private def box5498_5_gram8_run0 : Option (Grid 12) := box5498_5_gram8_run0Rows.map Grid.ofRows
private theorem box5498_5_gram8_run0_eq : (box5498_5_gram4_right.bind (run row5498Orientation.signs 8 0x532032105062603221303210213032102130)) = box5498_5_gram8_run0 := by decide +kernel

private def box5498_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram8_run0.bind (run row5498Orientation.signs 1 0x5320))).map Grid.toRows)
private def box5498_5_gram8_run8 : Option (Grid 12) := box5498_5_gram8_run8Rows.map Grid.ofRows
private theorem box5498_5_gram8_run8_eq : (box5498_5_gram8_run0.bind (run row5498Orientation.signs 1 0x5320)) = box5498_5_gram8_run8 := by decide +kernel

private theorem box5498_5_gram8_run : box5498_5_gram4_right.bind (run row5498Orientation.signs 9 0x532032105062603221303210213032102130) = box5498_5_gram8_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x532032105062603221303210213032102130 box5498_5_gram8_run0_eq (box5498_5_gram8_run8_eq)

private def box5498_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram8_run8 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram8_left : Option (Grid 12) := box5498_5_gram8_leftRows.map Grid.ofRows
private theorem box5498_5_gram8_left_eq : splitChild? row5498Orientation.signs box5498_5_gram8_run8 0 0 2 8 (-182626880537307) false = box5498_5_gram8_left := by decide +kernel

private def box5498_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram8_run8 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram8_right : Option (Grid 12) := box5498_5_gram8_rightRows.map Grid.ofRows
private theorem box5498_5_gram8_right_eq : splitChild? row5498Orientation.signs box5498_5_gram8_run8 0 0 2 8 (-182626880537307) true = box5498_5_gram8_right := by decide +kernel

private def box5498_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram8_left.bind (run row5498Orientation.signs 8 0xb285b582b285b58253628032b2856582816280628652))).map Grid.toRows)
private def box5498_5_gram9_run0 : Option (Grid 12) := box5498_5_gram9_run0Rows.map Grid.ofRows
private theorem box5498_5_gram9_run0_eq : (box5498_5_gram8_left.bind (run row5498Orientation.signs 8 0xb285b582b285b58253628032b2856582816280628652)) = box5498_5_gram9_run0 := by decide +kernel

private def box5498_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram9_run0.bind (run row5498Orientation.signs 3 0xb285b582b285))).map Grid.toRows)
private def box5498_5_gram9_run8 : Option (Grid 12) := box5498_5_gram9_run8Rows.map Grid.ofRows
private theorem box5498_5_gram9_run8_eq : (box5498_5_gram9_run0.bind (run row5498Orientation.signs 3 0xb285b582b285)) = box5498_5_gram9_run8 := by decide +kernel

private theorem box5498_5_gram9_run : box5498_5_gram8_left.bind (run row5498Orientation.signs 11 0xb285b582b285b58253628032b2856582816280628652) = box5498_5_gram9_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0xb285b582b285b58253628032b2856582816280628652 box5498_5_gram9_run0_eq (box5498_5_gram9_run8_eq)

private def box5498_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram9_run8 0 0 3 8 (42361172280489) false).map Grid.toRows)
private def box5498_5_gram9_left : Option (Grid 12) := box5498_5_gram9_leftRows.map Grid.ofRows
private theorem box5498_5_gram9_left_eq : splitChild? row5498Orientation.signs box5498_5_gram9_run8 0 0 3 8 (42361172280489) false = box5498_5_gram9_left := by decide +kernel

private def box5498_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram9_run8 0 0 3 8 (42361172280489) true).map Grid.toRows)
private def box5498_5_gram9_right : Option (Grid 12) := box5498_5_gram9_rightRows.map Grid.ofRows
private theorem box5498_5_gram9_right_eq : splitChild? row5498Orientation.signs box5498_5_gram9_run8 0 0 3 8 (42361172280489) true = box5498_5_gram9_right := by decide +kernel

private def box5498_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram9_left.bind (run row5498Orientation.signs 8 0x86b5b564b58264516521512064b8b497508775837483518370838073538286328132803243818630))).map Grid.toRows)
private def box5498_5_gram10_run0 : Option (Grid 12) := box5498_5_gram10_run0Rows.map Grid.ofRows
private theorem box5498_5_gram10_run0_eq : (box5498_5_gram9_left.bind (run row5498Orientation.signs 8 0x86b5b564b58264516521512064b8b497508775837483518370838073538286328132803243818630)) = box5498_5_gram10_run0 := by decide +kernel

private def box5498_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram10_run0.bind (run row5498Orientation.signs 8 0x86b5b564b58264516521512064b8b4975087758374835183))).map Grid.toRows)
private def box5498_5_gram10_run8 : Option (Grid 12) := box5498_5_gram10_run8Rows.map Grid.ofRows
private theorem box5498_5_gram10_run8_eq : (box5498_5_gram10_run0.bind (run row5498Orientation.signs 8 0x86b5b564b58264516521512064b8b4975087758374835183)) = box5498_5_gram10_run8 := by decide +kernel

private def box5498_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram10_run8.bind (run row5498Orientation.signs 4 0x86b5b564b5826451))).map Grid.toRows)
private def box5498_5_gram10_run16 : Option (Grid 12) := box5498_5_gram10_run16Rows.map Grid.ofRows
private theorem box5498_5_gram10_run16_eq : (box5498_5_gram10_run8.bind (run row5498Orientation.signs 4 0x86b5b564b5826451)) = box5498_5_gram10_run16 := by decide +kernel

private theorem box5498_5_gram10_run : box5498_5_gram9_left.bind (run row5498Orientation.signs 20 0x86b5b564b58264516521512064b8b497508775837483518370838073538286328132803243818630) = box5498_5_gram10_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x86b5b564b58264516521512064b8b497508775837483518370838073538286328132803243818630 box5498_5_gram10_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x86b5b564b58264516521512064b8b4975087758374835183 box5498_5_gram10_run8_eq (box5498_5_gram10_run16_eq))

def box5498_5_gram10 : Tree 12 := .close 20 0x86b5b564b58264516521512064b8b497508775837483518370838073538286328132803243818630
private theorem box5498_5_gram10_checked : box5498_5_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram10_run (by decide +kernel)

private def box5498_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_5_gram11_run0 : Option (Grid 12) := box5498_5_gram11_run0Rows.map Grid.ofRows
private theorem box5498_5_gram11_run0_eq : (box5498_5_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_5_gram11_run0 := by decide +kernel

private theorem box5498_5_gram11_run : box5498_5_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_5_gram11_run0 :=
  box5498_5_gram11_run0_eq

def box5498_5_gram11 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_5_gram11_checked : box5498_5_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram11_run (by decide +kernel)

def box5498_5_gram9 : Tree 12 := .split 11 0xb285b582b285b58253628032b2856582816280628652 3 8 (42361172280489) box5498_5_gram10 box5498_5_gram11
private theorem box5498_5_gram9_checked : box5498_5_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram9_run box5498_5_gram9_left_eq box5498_5_gram9_right_eq box5498_5_gram10_checked box5498_5_gram11_checked

private def box5498_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram8_right.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_5_gram12_run0 : Option (Grid 12) := box5498_5_gram12_run0Rows.map Grid.ofRows
private theorem box5498_5_gram12_run0_eq : (box5498_5_gram8_right.bind (run row5498Orientation.signs 1 0x8062)) = box5498_5_gram12_run0 := by decide +kernel

private theorem box5498_5_gram12_run : box5498_5_gram8_right.bind (run row5498Orientation.signs 1 0x8062) = box5498_5_gram12_run0 :=
  box5498_5_gram12_run0_eq

private def box5498_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram12_run0 0 0 3 8 (42361172280489) false).map Grid.toRows)
private def box5498_5_gram12_left : Option (Grid 12) := box5498_5_gram12_leftRows.map Grid.ofRows
private theorem box5498_5_gram12_left_eq : splitChild? row5498Orientation.signs box5498_5_gram12_run0 0 0 3 8 (42361172280489) false = box5498_5_gram12_left := by decide +kernel

private def box5498_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram12_run0 0 0 3 8 (42361172280489) true).map Grid.toRows)
private def box5498_5_gram12_right : Option (Grid 12) := box5498_5_gram12_rightRows.map Grid.ofRows
private theorem box5498_5_gram12_right_eq : splitChild? row5498Orientation.signs box5498_5_gram12_run0 0 0 3 8 (42361172280489) true = box5498_5_gram12_right := by decide +kernel

private def box5498_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram12_left.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_5_gram13_run0 : Option (Grid 12) := box5498_5_gram13_run0Rows.map Grid.ofRows
private theorem box5498_5_gram13_run0_eq : (box5498_5_gram12_left.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_5_gram13_run0 := by decide +kernel

private theorem box5498_5_gram13_run : box5498_5_gram12_left.bind (run row5498Orientation.signs 2 0x83208073) = box5498_5_gram13_run0 :=
  box5498_5_gram13_run0_eq

def box5498_5_gram13 : Tree 12 := .close 2 0x83208073
private theorem box5498_5_gram13_checked : box5498_5_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram13_run (by decide +kernel)

private def box5498_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_5_gram14_run0 : Option (Grid 12) := box5498_5_gram14_run0Rows.map Grid.ofRows
private theorem box5498_5_gram14_run0_eq : (box5498_5_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_5_gram14_run0 := by decide +kernel

private theorem box5498_5_gram14_run : box5498_5_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_5_gram14_run0 :=
  box5498_5_gram14_run0_eq

def box5498_5_gram14 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_5_gram14_checked : box5498_5_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram14_run (by decide +kernel)

def box5498_5_gram12 : Tree 12 := .split 1 0x8062 3 8 (42361172280489) box5498_5_gram13 box5498_5_gram14
private theorem box5498_5_gram12_checked : box5498_5_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram12_run box5498_5_gram12_left_eq box5498_5_gram12_right_eq box5498_5_gram13_checked box5498_5_gram14_checked

def box5498_5_gram8 : Tree 12 := .split 9 0x532032105062603221303210213032102130 2 8 (-182626880537307) box5498_5_gram9 box5498_5_gram12
private theorem box5498_5_gram8_checked : box5498_5_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram8_run box5498_5_gram8_left_eq box5498_5_gram8_right_eq box5498_5_gram9_checked box5498_5_gram12_checked

def box5498_5_gram4 : Tree 12 := .split 2 0x53878073 2 3 (80429427495512) box5498_5_gram5 box5498_5_gram8
private theorem box5498_5_gram4_checked : box5498_5_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram4_run box5498_5_gram4_left_eq box5498_5_gram4_right_eq box5498_5_gram5_checked box5498_5_gram8_checked

private def box5498_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_5_gram15_run0 : Option (Grid 12) := box5498_5_gram15_run0Rows.map Grid.ofRows
private theorem box5498_5_gram15_run0_eq : (box5498_5_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_5_gram15_run0 := by decide +kernel

private theorem box5498_5_gram15_run : box5498_5_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_5_gram15_run0 :=
  box5498_5_gram15_run0_eq

private def box5498_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram15_run0 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram15_left : Option (Grid 12) := box5498_5_gram15_leftRows.map Grid.ofRows
private theorem box5498_5_gram15_left_eq : splitChild? row5498Orientation.signs box5498_5_gram15_run0 0 0 2 3 (80429427495512) false = box5498_5_gram15_left := by decide +kernel

private def box5498_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram15_run0 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram15_right : Option (Grid 12) := box5498_5_gram15_rightRows.map Grid.ofRows
private theorem box5498_5_gram15_right_eq : splitChild? row5498Orientation.signs box5498_5_gram15_run0 0 0 2 3 (80429427495512) true = box5498_5_gram15_right := by decide +kernel

private def box5498_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram15_left.bind (run row5498Orientation.signs 5 0x21303261613021306032))).map Grid.toRows)
private def box5498_5_gram16_run0 : Option (Grid 12) := box5498_5_gram16_run0Rows.map Grid.ofRows
private theorem box5498_5_gram16_run0_eq : (box5498_5_gram15_left.bind (run row5498Orientation.signs 5 0x21303261613021306032)) = box5498_5_gram16_run0 := by decide +kernel

private theorem box5498_5_gram16_run : box5498_5_gram15_left.bind (run row5498Orientation.signs 5 0x21303261613021306032) = box5498_5_gram16_run0 :=
  box5498_5_gram16_run0_eq

private def box5498_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram16_run0 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram16_left : Option (Grid 12) := box5498_5_gram16_leftRows.map Grid.ofRows
private theorem box5498_5_gram16_left_eq : splitChild? row5498Orientation.signs box5498_5_gram16_run0 0 0 2 8 (-182626880537307) false = box5498_5_gram16_left := by decide +kernel

private def box5498_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram16_run0 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram16_right : Option (Grid 12) := box5498_5_gram16_rightRows.map Grid.ofRows
private theorem box5498_5_gram16_right_eq : splitChild? row5498Orientation.signs box5498_5_gram16_run0 0 0 2 8 (-182626880537307) true = box5498_5_gram16_right := by decide +kernel

private def box5498_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram16_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b5825362b28565828652))).map Grid.toRows)
private def box5498_5_gram17_run0 : Option (Grid 12) := box5498_5_gram17_run0Rows.map Grid.ofRows
private theorem box5498_5_gram17_run0_eq : (box5498_5_gram16_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b5825362b28565828652)) = box5498_5_gram17_run0 := by decide +kernel

private def box5498_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram17_run0.bind (run row5498Orientation.signs 4 0x75b8b582b285b582))).map Grid.toRows)
private def box5498_5_gram17_run8 : Option (Grid 12) := box5498_5_gram17_run8Rows.map Grid.ofRows
private theorem box5498_5_gram17_run8_eq : (box5498_5_gram17_run0.bind (run row5498Orientation.signs 4 0x75b8b582b285b582)) = box5498_5_gram17_run8 := by decide +kernel

private theorem box5498_5_gram17_run : box5498_5_gram16_left.bind (run row5498Orientation.signs 12 0x75b8b582b285b582b285b582b285b5825362b28565828652) = box5498_5_gram17_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x75b8b582b285b582b285b582b285b5825362b28565828652 box5498_5_gram17_run0_eq (box5498_5_gram17_run8_eq)

private def box5498_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram17_run8 0 0 3 8 (89116408366095) false).map Grid.toRows)
private def box5498_5_gram17_left : Option (Grid 12) := box5498_5_gram17_leftRows.map Grid.ofRows
private theorem box5498_5_gram17_left_eq : splitChild? row5498Orientation.signs box5498_5_gram17_run8 0 0 3 8 (89116408366095) false = box5498_5_gram17_left := by decide +kernel

private def box5498_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram17_run8 0 0 3 8 (89116408366095) true).map Grid.toRows)
private def box5498_5_gram17_right : Option (Grid 12) := box5498_5_gram17_rightRows.map Grid.ofRows
private theorem box5498_5_gram17_right_eq : splitChild? row5498Orientation.signs box5498_5_gram17_run8 0 0 3 8 (89116408366095) true = box5498_5_gram17_right := by decide +kernel

private def box5498_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382))).map Grid.toRows)
private def box5498_5_gram18_run0 : Option (Grid 12) := box5498_5_gram18_run0Rows.map Grid.ofRows
private theorem box5498_5_gram18_run0_eq : (box5498_5_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382)) = box5498_5_gram18_run0 := by decide +kernel

private theorem box5498_5_gram18_run : box5498_5_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382) = box5498_5_gram18_run0 :=
  box5498_5_gram18_run0_eq

def box5498_5_gram18 : Tree 12 := .close 3 0x853253875382
private theorem box5498_5_gram18_checked : box5498_5_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram18_run (by decide +kernel)

private def box5498_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram17_right.bind (run row5498Orientation.signs 6 0x506353625062538765828632))).map Grid.toRows)
private def box5498_5_gram19_run0 : Option (Grid 12) := box5498_5_gram19_run0Rows.map Grid.ofRows
private theorem box5498_5_gram19_run0_eq : (box5498_5_gram17_right.bind (run row5498Orientation.signs 6 0x506353625062538765828632)) = box5498_5_gram19_run0 := by decide +kernel

private theorem box5498_5_gram19_run : box5498_5_gram17_right.bind (run row5498Orientation.signs 6 0x506353625062538765828632) = box5498_5_gram19_run0 :=
  box5498_5_gram19_run0_eq

private def box5498_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram19_run0 0 0 2 3 (64751991216517) false).map Grid.toRows)
private def box5498_5_gram19_left : Option (Grid 12) := box5498_5_gram19_leftRows.map Grid.ofRows
private theorem box5498_5_gram19_left_eq : splitChild? row5498Orientation.signs box5498_5_gram19_run0 0 0 2 3 (64751991216517) false = box5498_5_gram19_left := by decide +kernel

private def box5498_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram19_run0 0 0 2 3 (64751991216517) true).map Grid.toRows)
private def box5498_5_gram19_right : Option (Grid 12) := box5498_5_gram19_rightRows.map Grid.ofRows
private theorem box5498_5_gram19_right_eq : splitChild? row5498Orientation.signs box5498_5_gram19_run0 0 0 2 3 (64751991216517) true = box5498_5_gram19_right := by decide +kernel

private def box5498_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram19_left.bind (run row5498Orientation.signs 6 0x825353828352326121305320))).map Grid.toRows)
private def box5498_5_gram20_run0 : Option (Grid 12) := box5498_5_gram20_run0Rows.map Grid.ofRows
private theorem box5498_5_gram20_run0_eq : (box5498_5_gram19_left.bind (run row5498Orientation.signs 6 0x825353828352326121305320)) = box5498_5_gram20_run0 := by decide +kernel

private theorem box5498_5_gram20_run : box5498_5_gram19_left.bind (run row5498Orientation.signs 6 0x825353828352326121305320) = box5498_5_gram20_run0 :=
  box5498_5_gram20_run0_eq

def box5498_5_gram20 : Tree 12 := .close 6 0x825353828352326121305320
private theorem box5498_5_gram20_checked : box5498_5_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram20_run (by decide +kernel)

private def box5498_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram19_right.bind (run row5498Orientation.signs 8 0x532053875032756050635382506265326032))).map Grid.toRows)
private def box5498_5_gram21_run0 : Option (Grid 12) := box5498_5_gram21_run0Rows.map Grid.ofRows
private theorem box5498_5_gram21_run0_eq : (box5498_5_gram19_right.bind (run row5498Orientation.signs 8 0x532053875032756050635382506265326032)) = box5498_5_gram21_run0 := by decide +kernel

private def box5498_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram21_run0.bind (run row5498Orientation.signs 1 0x5320))).map Grid.toRows)
private def box5498_5_gram21_run8 : Option (Grid 12) := box5498_5_gram21_run8Rows.map Grid.ofRows
private theorem box5498_5_gram21_run8_eq : (box5498_5_gram21_run0.bind (run row5498Orientation.signs 1 0x5320)) = box5498_5_gram21_run8 := by decide +kernel

private theorem box5498_5_gram21_run : box5498_5_gram19_right.bind (run row5498Orientation.signs 9 0x532053875032756050635382506265326032) = box5498_5_gram21_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x532053875032756050635382506265326032 box5498_5_gram21_run0_eq (box5498_5_gram21_run8_eq)

def box5498_5_gram21 : Tree 12 := .close 9 0x532053875032756050635382506265326032
private theorem box5498_5_gram21_checked : box5498_5_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram21_run (by decide +kernel)

def box5498_5_gram19 : Tree 12 := .split 6 0x506353625062538765828632 2 3 (64751991216517) box5498_5_gram20 box5498_5_gram21
private theorem box5498_5_gram19_checked : box5498_5_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram19_run box5498_5_gram19_left_eq box5498_5_gram19_right_eq box5498_5_gram20_checked box5498_5_gram21_checked

def box5498_5_gram17 : Tree 12 := .split 12 0x75b8b582b285b582b285b582b285b5825362b28565828652 3 8 (89116408366095) box5498_5_gram18 box5498_5_gram19
private theorem box5498_5_gram17_checked : box5498_5_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram17_run box5498_5_gram17_left_eq box5498_5_gram17_right_eq box5498_5_gram18_checked box5498_5_gram19_checked

private def box5498_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram16_right.bind (run row5498Orientation.signs 8 0x32755374758374837283538283524381723121305387328553825362813275b8b582658281628632))).map Grid.toRows)
private def box5498_5_gram22_run0 : Option (Grid 12) := box5498_5_gram22_run0Rows.map Grid.ofRows
private theorem box5498_5_gram22_run0_eq : (box5498_5_gram16_right.bind (run row5498Orientation.signs 8 0x32755374758374837283538283524381723121305387328553825362813275b8b582658281628632)) = box5498_5_gram22_run0 := by decide +kernel

private def box5498_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram22_run0.bind (run row5498Orientation.signs 8 0x327553747583748372835382835243817231213053873285))).map Grid.toRows)
private def box5498_5_gram22_run8 : Option (Grid 12) := box5498_5_gram22_run8Rows.map Grid.ofRows
private theorem box5498_5_gram22_run8_eq : (box5498_5_gram22_run0.bind (run row5498Orientation.signs 8 0x327553747583748372835382835243817231213053873285)) = box5498_5_gram22_run8 := by decide +kernel

private def box5498_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram22_run8.bind (run row5498Orientation.signs 4 0x3275537475837483))).map Grid.toRows)
private def box5498_5_gram22_run16 : Option (Grid 12) := box5498_5_gram22_run16Rows.map Grid.ofRows
private theorem box5498_5_gram22_run16_eq : (box5498_5_gram22_run8.bind (run row5498Orientation.signs 4 0x3275537475837483)) = box5498_5_gram22_run16 := by decide +kernel

private theorem box5498_5_gram22_run : box5498_5_gram16_right.bind (run row5498Orientation.signs 20 0x32755374758374837283538283524381723121305387328553825362813275b8b582658281628632) = box5498_5_gram22_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x32755374758374837283538283524381723121305387328553825362813275b8b582658281628632 box5498_5_gram22_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x327553747583748372835382835243817231213053873285 box5498_5_gram22_run8_eq (box5498_5_gram22_run16_eq))

def box5498_5_gram22 : Tree 12 := .close 20 0x32755374758374837283538283524381723121305387328553825362813275b8b582658281628632
private theorem box5498_5_gram22_checked : box5498_5_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram22_run (by decide +kernel)

def box5498_5_gram16 : Tree 12 := .split 5 0x21303261613021306032 2 8 (-182626880537307) box5498_5_gram17 box5498_5_gram22
private theorem box5498_5_gram16_checked : box5498_5_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram16_run box5498_5_gram16_left_eq box5498_5_gram16_right_eq box5498_5_gram17_checked box5498_5_gram22_checked

private def box5498_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram15_right.bind (run row5498Orientation.signs 8 0x321060322130321021303210213032102130))).map Grid.toRows)
private def box5498_5_gram23_run0 : Option (Grid 12) := box5498_5_gram23_run0Rows.map Grid.ofRows
private theorem box5498_5_gram23_run0_eq : (box5498_5_gram15_right.bind (run row5498Orientation.signs 8 0x321060322130321021303210213032102130)) = box5498_5_gram23_run0 := by decide +kernel

private def box5498_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram23_run0.bind (run row5498Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5498_5_gram23_run8 : Option (Grid 12) := box5498_5_gram23_run8Rows.map Grid.ofRows
private theorem box5498_5_gram23_run8_eq : (box5498_5_gram23_run0.bind (run row5498Orientation.signs 1 0x3210)) = box5498_5_gram23_run8 := by decide +kernel

private theorem box5498_5_gram23_run : box5498_5_gram15_right.bind (run row5498Orientation.signs 9 0x321060322130321021303210213032102130) = box5498_5_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x321060322130321021303210213032102130 box5498_5_gram23_run0_eq (box5498_5_gram23_run8_eq)

private def box5498_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram23_run8 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram23_left : Option (Grid 12) := box5498_5_gram23_leftRows.map Grid.ofRows
private theorem box5498_5_gram23_left_eq : splitChild? row5498Orientation.signs box5498_5_gram23_run8 0 0 2 8 (-182626880537307) false = box5498_5_gram23_left := by decide +kernel

private def box5498_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram23_run8 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram23_right : Option (Grid 12) := box5498_5_gram23_rightRows.map Grid.ofRows
private theorem box5498_5_gram23_right_eq : splitChild? row5498Orientation.signs box5498_5_gram23_run8 0 0 2 8 (-182626880537307) true = box5498_5_gram23_right := by decide +kernel

private def box5498_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram23_left.bind (run row5498Orientation.signs 8 0xb285b582b06275b8b285b582b285b582b285b58253625062b285b5826582816286528632))).map Grid.toRows)
private def box5498_5_gram24_run0 : Option (Grid 12) := box5498_5_gram24_run0Rows.map Grid.ofRows
private theorem box5498_5_gram24_run0_eq : (box5498_5_gram23_left.bind (run row5498Orientation.signs 8 0xb285b582b06275b8b285b582b285b582b285b58253625062b285b5826582816286528632)) = box5498_5_gram24_run0 := by decide +kernel

private def box5498_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram24_run0.bind (run row5498Orientation.signs 8 0xb285b582b06275b8b285b582b285b582b285b582))).map Grid.toRows)
private def box5498_5_gram24_run8 : Option (Grid 12) := box5498_5_gram24_run8Rows.map Grid.ofRows
private theorem box5498_5_gram24_run8_eq : (box5498_5_gram24_run0.bind (run row5498Orientation.signs 8 0xb285b582b06275b8b285b582b285b582b285b582)) = box5498_5_gram24_run8 := by decide +kernel

private def box5498_5_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram24_run8.bind (run row5498Orientation.signs 2 0xb285b582))).map Grid.toRows)
private def box5498_5_gram24_run16 : Option (Grid 12) := box5498_5_gram24_run16Rows.map Grid.ofRows
private theorem box5498_5_gram24_run16_eq : (box5498_5_gram24_run8.bind (run row5498Orientation.signs 2 0xb285b582)) = box5498_5_gram24_run16 := by decide +kernel

private theorem box5498_5_gram24_run : box5498_5_gram23_left.bind (run row5498Orientation.signs 18 0xb285b582b06275b8b285b582b285b582b285b58253625062b285b5826582816286528632) = box5498_5_gram24_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0xb285b582b06275b8b285b582b285b582b285b58253625062b285b5826582816286528632 box5498_5_gram24_run0_eq (run_from_eq row5498Orientation.signs 8 2 0xb285b582b06275b8b285b582b285b582b285b582 box5498_5_gram24_run8_eq (box5498_5_gram24_run16_eq))

private def box5498_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram24_run16 0 0 3 8 (89116408366095) false).map Grid.toRows)
private def box5498_5_gram24_left : Option (Grid 12) := box5498_5_gram24_leftRows.map Grid.ofRows
private theorem box5498_5_gram24_left_eq : splitChild? row5498Orientation.signs box5498_5_gram24_run16 0 0 3 8 (89116408366095) false = box5498_5_gram24_left := by decide +kernel

private def box5498_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram24_run16 0 0 3 8 (89116408366095) true).map Grid.toRows)
private def box5498_5_gram24_right : Option (Grid 12) := box5498_5_gram24_rightRows.map Grid.ofRows
private theorem box5498_5_gram24_right_eq : splitChild? row5498Orientation.signs box5498_5_gram24_run16 0 0 3 8 (89116408366095) true = box5498_5_gram24_right := by decide +kernel

private def box5498_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram24_left.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b470532074834283506343814031538781324381))).map Grid.toRows)
private def box5498_5_gram25_run0 : Option (Grid 12) := box5498_5_gram25_run0Rows.map Grid.ofRows
private theorem box5498_5_gram25_run0_eq : (box5498_5_gram24_left.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b470532074834283506343814031538781324381)) = box5498_5_gram25_run0 := by decide +kernel

private def box5498_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram25_run0.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b4705320))).map Grid.toRows)
private def box5498_5_gram25_run8 : Option (Grid 12) := box5498_5_gram25_run8Rows.map Grid.ofRows
private theorem box5498_5_gram25_run8_eq : (box5498_5_gram25_run0.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b4705320)) = box5498_5_gram25_run8 := by decide +kernel

private def box5498_5_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram25_run8.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431))).map Grid.toRows)
private def box5498_5_gram25_run16 : Option (Grid 12) := box5498_5_gram25_run16Rows.map Grid.ofRows
private theorem box5498_5_gram25_run16_eq : (box5498_5_gram25_run8.bind (run row5498Orientation.signs 8 0x6421213064b842b83285b46586536453425365326431)) = box5498_5_gram25_run16 := by decide +kernel

private def box5498_5_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram25_run16.bind (run row5498Orientation.signs 3 0x6421213064b8))).map Grid.toRows)
private def box5498_5_gram25_run24 : Option (Grid 12) := box5498_5_gram25_run24Rows.map Grid.ofRows
private theorem box5498_5_gram25_run24_eq : (box5498_5_gram25_run16.bind (run row5498Orientation.signs 3 0x6421213064b8)) = box5498_5_gram25_run24 := by decide +kernel

private theorem box5498_5_gram25_run : box5498_5_gram24_left.bind (run row5498Orientation.signs 27 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b470532074834283506343814031538781324381) = box5498_5_gram25_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b470532074834283506343814031538781324381 box5498_5_gram25_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b4705320 box5498_5_gram25_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x6421213064b842b83285b46586536453425365326431 box5498_5_gram25_run16_eq (box5498_5_gram25_run24_eq)))

def box5498_5_gram25 : Tree 12 := .close 27 0x6421213064b842b83285b46586536453425365326431432164b842b8538775435382b470532074834283506343814031538781324381
private theorem box5498_5_gram25_checked : box5498_5_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram25_run (by decide +kernel)

private def box5498_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram24_right.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b3655063506265325320538750636532532075b85063b5825387b28365828632))).map Grid.toRows)
private def box5498_5_gram26_run0 : Option (Grid 12) := box5498_5_gram26_run0Rows.map Grid.ofRows
private theorem box5498_5_gram26_run0_eq : (box5498_5_gram24_right.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b3655063506265325320538750636532532075b85063b5825387b28365828632)) = box5498_5_gram26_run0 := by decide +kernel

private def box5498_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram26_run0.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b3655063506265325320538750636532))).map Grid.toRows)
private def box5498_5_gram26_run8 : Option (Grid 12) := box5498_5_gram26_run8Rows.map Grid.ofRows
private theorem box5498_5_gram26_run8_eq : (box5498_5_gram26_run0.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120b3655063506265325320538750636532)) = box5498_5_gram26_run8 := by decide +kernel

private def box5498_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram26_run8.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120))).map Grid.toRows)
private def box5498_5_gram26_run16 : Option (Grid 12) := box5498_5_gram26_run16Rows.map Grid.ofRows
private theorem box5498_5_gram26_run16_eq : (box5498_5_gram26_run8.bind (run row5498Orientation.signs 8 0xb184b453b162815261525132435153205120)) = box5498_5_gram26_run16 := by decide +kernel

private def box5498_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram26_run16.bind (run row5498Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5498_5_gram26_run24 : Option (Grid 12) := box5498_5_gram26_run24Rows.map Grid.ofRows
private theorem box5498_5_gram26_run24_eq : (box5498_5_gram26_run16.bind (run row5498Orientation.signs 1 0xb184)) = box5498_5_gram26_run24 := by decide +kernel

private theorem box5498_5_gram26_run : box5498_5_gram24_right.bind (run row5498Orientation.signs 25 0xb184b453b162815261525132435153205120b3655063506265325320538750636532532075b85063b5825387b28365828632) = box5498_5_gram26_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0xb184b453b162815261525132435153205120b3655063506265325320538750636532532075b85063b5825387b28365828632 box5498_5_gram26_run0_eq (run_from_eq row5498Orientation.signs 8 9 0xb184b453b162815261525132435153205120b3655063506265325320538750636532 box5498_5_gram26_run8_eq (run_from_eq row5498Orientation.signs 8 1 0xb184b453b162815261525132435153205120 box5498_5_gram26_run16_eq (box5498_5_gram26_run24_eq)))

def box5498_5_gram26 : Tree 12 := .close 25 0xb184b453b162815261525132435153205120b3655063506265325320538750636532532075b85063b5825387b28365828632
private theorem box5498_5_gram26_checked : box5498_5_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram26_run (by decide +kernel)

def box5498_5_gram24 : Tree 12 := .split 18 0xb285b582b06275b8b285b582b285b582b285b58253625062b285b5826582816286528632 3 8 (89116408366095) box5498_5_gram25 box5498_5_gram26
private theorem box5498_5_gram24_checked : box5498_5_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram24_run box5498_5_gram24_left_eq box5498_5_gram24_right_eq box5498_5_gram25_checked box5498_5_gram26_checked

private def box5498_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram23_right.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031b2857483b58243815062813265828162))).map Grid.toRows)
private def box5498_5_gram27_run0 : Option (Grid 12) := box5498_5_gram27_run0Rows.map Grid.ofRows
private theorem box5498_5_gram27_run0_eq : (box5498_5_gram23_right.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031b2857483b58243815062813265828162)) = box5498_5_gram27_run0 := by decide +kernel

private def box5498_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram27_run0.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031))).map Grid.toRows)
private def box5498_5_gram27_run8 : Option (Grid 12) := box5498_5_gram27_run8Rows.map Grid.ofRows
private theorem box5498_5_gram27_run8_eq : (box5498_5_gram27_run0.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031)) = box5498_5_gram27_run8 := by decide +kernel

private def box5498_5_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram27_run8.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031))).map Grid.toRows)
private def box5498_5_gram27_run16 : Option (Grid 12) := box5498_5_gram27_run16Rows.map Grid.ofRows
private theorem box5498_5_gram27_run16_eq : (box5498_5_gram27_run8.bind (run row5498Orientation.signs 8 0x513251205387754350435382534251424031432142305320748342834031)) = box5498_5_gram27_run16 := by decide +kernel

private def box5498_5_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram27_run16.bind (run row5498Orientation.signs 7 0x5132512053877543504353825342))).map Grid.toRows)
private def box5498_5_gram27_run24 : Option (Grid 12) := box5498_5_gram27_run24Rows.map Grid.ofRows
private theorem box5498_5_gram27_run24_eq : (box5498_5_gram27_run16.bind (run row5498Orientation.signs 7 0x5132512053877543504353825342)) = box5498_5_gram27_run24 := by decide +kernel

private theorem box5498_5_gram27_run : box5498_5_gram23_right.bind (run row5498Orientation.signs 31 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031b2857483b58243815062813265828162) = box5498_5_gram27_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031b2857483b58243815062813265828162 box5498_5_gram27_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031 box5498_5_gram27_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x513251205387754350435382534251424031432142305320748342834031 box5498_5_gram27_run16_eq (box5498_5_gram27_run24_eq)))

def box5498_5_gram27 : Tree 12 := .close 31 0x513251205387754350435382534251424031432142305320748342834031432142b85387b47075404210b0624031b2857483b58243815062813265828162
private theorem box5498_5_gram27_checked : box5498_5_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram27_run (by decide +kernel)

def box5498_5_gram23 : Tree 12 := .split 9 0x321060322130321021303210213032102130 2 8 (-182626880537307) box5498_5_gram24 box5498_5_gram27
private theorem box5498_5_gram23_checked : box5498_5_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram23_run box5498_5_gram23_left_eq box5498_5_gram23_right_eq box5498_5_gram24_checked box5498_5_gram27_checked

def box5498_5_gram15 : Tree 12 := .split 1 0x5387 2 3 (80429427495512) box5498_5_gram16 box5498_5_gram23
private theorem box5498_5_gram15_checked : box5498_5_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram15_run box5498_5_gram15_left_eq box5498_5_gram15_right_eq box5498_5_gram16_checked box5498_5_gram23_checked

def box5498_5_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (65738790323292) box5498_5_gram4 box5498_5_gram15
private theorem box5498_5_gram3_checked : box5498_5_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram3_run box5498_5_gram3_left_eq box5498_5_gram3_right_eq box5498_5_gram4_checked box5498_5_gram15_checked

private theorem box5498_5_gram28_run : box5498_5_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram2_right

private def box5498_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram2_right 0 0 3 8 (65738790323292) false).map Grid.toRows)
private def box5498_5_gram28_left : Option (Grid 12) := box5498_5_gram28_leftRows.map Grid.ofRows
private theorem box5498_5_gram28_left_eq : splitChild? row5498Orientation.signs box5498_5_gram2_right 0 0 3 8 (65738790323292) false = box5498_5_gram28_left := by decide +kernel

private def box5498_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram2_right 0 0 3 8 (65738790323292) true).map Grid.toRows)
private def box5498_5_gram28_right : Option (Grid 12) := box5498_5_gram28_rightRows.map Grid.ofRows
private theorem box5498_5_gram28_right_eq : splitChild? row5498Orientation.signs box5498_5_gram2_right 0 0 3 8 (65738790323292) true = box5498_5_gram28_right := by decide +kernel

private def box5498_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram28_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_5_gram29_run0 : Option (Grid 12) := box5498_5_gram29_run0Rows.map Grid.ofRows
private theorem box5498_5_gram29_run0_eq : (box5498_5_gram28_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_5_gram29_run0 := by decide +kernel

private theorem box5498_5_gram29_run : box5498_5_gram28_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_5_gram29_run0 :=
  box5498_5_gram29_run0_eq

private def box5498_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram29_run0 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram29_left : Option (Grid 12) := box5498_5_gram29_leftRows.map Grid.ofRows
private theorem box5498_5_gram29_left_eq : splitChild? row5498Orientation.signs box5498_5_gram29_run0 0 0 2 3 (80429427495512) false = box5498_5_gram29_left := by decide +kernel

private def box5498_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram29_run0 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram29_right : Option (Grid 12) := box5498_5_gram29_rightRows.map Grid.ofRows
private theorem box5498_5_gram29_right_eq : splitChild? row5498Orientation.signs box5498_5_gram29_run0 0 0 2 3 (80429427495512) true = box5498_5_gram29_right := by decide +kernel

private def box5498_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram29_left.bind (run row5498Orientation.signs 7 0x5062658272312130718381326032))).map Grid.toRows)
private def box5498_5_gram30_run0 : Option (Grid 12) := box5498_5_gram30_run0Rows.map Grid.ofRows
private theorem box5498_5_gram30_run0_eq : (box5498_5_gram29_left.bind (run row5498Orientation.signs 7 0x5062658272312130718381326032)) = box5498_5_gram30_run0 := by decide +kernel

private theorem box5498_5_gram30_run : box5498_5_gram29_left.bind (run row5498Orientation.signs 7 0x5062658272312130718381326032) = box5498_5_gram30_run0 :=
  box5498_5_gram30_run0_eq

private def box5498_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram30_run0 0 0 2 8 (-135871644451701) false).map Grid.toRows)
private def box5498_5_gram30_left : Option (Grid 12) := box5498_5_gram30_leftRows.map Grid.ofRows
private theorem box5498_5_gram30_left_eq : splitChild? row5498Orientation.signs box5498_5_gram30_run0 0 0 2 8 (-135871644451701) false = box5498_5_gram30_left := by decide +kernel

private def box5498_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram30_run0 0 0 2 8 (-135871644451701) true).map Grid.toRows)
private def box5498_5_gram30_right : Option (Grid 12) := box5498_5_gram30_rightRows.map Grid.ofRows
private theorem box5498_5_gram30_right_eq : splitChild? row5498Orientation.signs box5498_5_gram30_run0 0 0 2 8 (-135871644451701) true = box5498_5_gram30_right := by decide +kernel

private def box5498_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_5_gram31_run0 : Option (Grid 12) := box5498_5_gram31_run0Rows.map Grid.ofRows
private theorem box5498_5_gram31_run0_eq : (box5498_5_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_5_gram31_run0 := by decide +kernel

private theorem box5498_5_gram31_run : box5498_5_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_5_gram31_run0 :=
  box5498_5_gram31_run0_eq

def box5498_5_gram31 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_5_gram31_checked : box5498_5_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram31_run (by decide +kernel)

private def box5498_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_5_gram32_run0 : Option (Grid 12) := box5498_5_gram32_run0Rows.map Grid.ofRows
private theorem box5498_5_gram32_run0_eq : (box5498_5_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_5_gram32_run0 := by decide +kernel

private theorem box5498_5_gram32_run : box5498_5_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_5_gram32_run0 :=
  box5498_5_gram32_run0_eq

def box5498_5_gram32 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_5_gram32_checked : box5498_5_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram32_run (by decide +kernel)

def box5498_5_gram30 : Tree 12 := .split 7 0x5062658272312130718381326032 2 8 (-135871644451701) box5498_5_gram31 box5498_5_gram32
private theorem box5498_5_gram30_checked : box5498_5_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram30_run box5498_5_gram30_left_eq box5498_5_gram30_right_eq box5498_5_gram31_checked box5498_5_gram32_checked

private def box5498_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram29_right.bind (run row5498Orientation.signs 8 0x7285758353827231837082302130832053207183506281328032321080626032213032102130))).map Grid.toRows)
private def box5498_5_gram33_run0 : Option (Grid 12) := box5498_5_gram33_run0Rows.map Grid.ofRows
private theorem box5498_5_gram33_run0_eq : (box5498_5_gram29_right.bind (run row5498Orientation.signs 8 0x7285758353827231837082302130832053207183506281328032321080626032213032102130)) = box5498_5_gram33_run0 := by decide +kernel

private def box5498_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram33_run0.bind (run row5498Orientation.signs 8 0x72857583538272318370823021308320532071835062))).map Grid.toRows)
private def box5498_5_gram33_run8 : Option (Grid 12) := box5498_5_gram33_run8Rows.map Grid.ofRows
private theorem box5498_5_gram33_run8_eq : (box5498_5_gram33_run0.bind (run row5498Orientation.signs 8 0x72857583538272318370823021308320532071835062)) = box5498_5_gram33_run8 := by decide +kernel

private def box5498_5_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram33_run8.bind (run row5498Orientation.signs 3 0x728575835382))).map Grid.toRows)
private def box5498_5_gram33_run16 : Option (Grid 12) := box5498_5_gram33_run16Rows.map Grid.ofRows
private theorem box5498_5_gram33_run16_eq : (box5498_5_gram33_run8.bind (run row5498Orientation.signs 3 0x728575835382)) = box5498_5_gram33_run16 := by decide +kernel

private theorem box5498_5_gram33_run : box5498_5_gram29_right.bind (run row5498Orientation.signs 19 0x7285758353827231837082302130832053207183506281328032321080626032213032102130) = box5498_5_gram33_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x7285758353827231837082302130832053207183506281328032321080626032213032102130 box5498_5_gram33_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x72857583538272318370823021308320532071835062 box5498_5_gram33_run8_eq (box5498_5_gram33_run16_eq))

def box5498_5_gram33 : Tree 12 := .close 19 0x7285758353827231837082302130832053207183506281328032321080626032213032102130
private theorem box5498_5_gram33_checked : box5498_5_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram33_run (by decide +kernel)

def box5498_5_gram29 : Tree 12 := .split 2 0x53878073 2 3 (80429427495512) box5498_5_gram30 box5498_5_gram33
private theorem box5498_5_gram29_checked : box5498_5_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram29_run box5498_5_gram29_left_eq box5498_5_gram29_right_eq box5498_5_gram30_checked box5498_5_gram33_checked

private theorem box5498_5_gram34_run : box5498_5_gram28_right.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram28_right :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram28_right

private def box5498_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram28_right 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram34_left : Option (Grid 12) := box5498_5_gram34_leftRows.map Grid.ofRows
private theorem box5498_5_gram34_left_eq : splitChild? row5498Orientation.signs box5498_5_gram28_right 0 0 2 3 (80429427495512) false = box5498_5_gram34_left := by decide +kernel

private def box5498_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram28_right 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram34_right : Option (Grid 12) := box5498_5_gram34_rightRows.map Grid.ofRows
private theorem box5498_5_gram34_right_eq : splitChild? row5498Orientation.signs box5498_5_gram28_right 0 0 2 3 (80429427495512) true = box5498_5_gram34_right := by decide +kernel

private def box5498_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram34_left.bind (run row5498Orientation.signs 8 0x82538372536272312130538732877285718365828632813232617231754021307483718350624381403181324381326161302130658286328132603232612130))).map Grid.toRows)
private def box5498_5_gram35_run0 : Option (Grid 12) := box5498_5_gram35_run0Rows.map Grid.ofRows
private theorem box5498_5_gram35_run0_eq : (box5498_5_gram34_left.bind (run row5498Orientation.signs 8 0x82538372536272312130538732877285718365828632813232617231754021307483718350624381403181324381326161302130658286328132603232612130)) = box5498_5_gram35_run0 := by decide +kernel

private def box5498_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram35_run0.bind (run row5498Orientation.signs 8 0x825383725362723121305387328772857183658286328132326172317540213074837183506243814031813243813261))).map Grid.toRows)
private def box5498_5_gram35_run8 : Option (Grid 12) := box5498_5_gram35_run8Rows.map Grid.ofRows
private theorem box5498_5_gram35_run8_eq : (box5498_5_gram35_run0.bind (run row5498Orientation.signs 8 0x825383725362723121305387328772857183658286328132326172317540213074837183506243814031813243813261)) = box5498_5_gram35_run8 := by decide +kernel

private def box5498_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram35_run8.bind (run row5498Orientation.signs 8 0x8253837253627231213053873287728571836582863281323261723175402130))).map Grid.toRows)
private def box5498_5_gram35_run16 : Option (Grid 12) := box5498_5_gram35_run16Rows.map Grid.ofRows
private theorem box5498_5_gram35_run16_eq : (box5498_5_gram35_run8.bind (run row5498Orientation.signs 8 0x8253837253627231213053873287728571836582863281323261723175402130)) = box5498_5_gram35_run16 := by decide +kernel

private def box5498_5_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram35_run16.bind (run row5498Orientation.signs 8 0x82538372536272312130538732877285))).map Grid.toRows)
private def box5498_5_gram35_run24 : Option (Grid 12) := box5498_5_gram35_run24Rows.map Grid.ofRows
private theorem box5498_5_gram35_run24_eq : (box5498_5_gram35_run16.bind (run row5498Orientation.signs 8 0x82538372536272312130538732877285)) = box5498_5_gram35_run24 := by decide +kernel

private theorem box5498_5_gram35_run : box5498_5_gram34_left.bind (run row5498Orientation.signs 32 0x82538372536272312130538732877285718365828632813232617231754021307483718350624381403181324381326161302130658286328132603232612130) = box5498_5_gram35_run24 :=
  run_from_eq row5498Orientation.signs 8 24 0x82538372536272312130538732877285718365828632813232617231754021307483718350624381403181324381326161302130658286328132603232612130 box5498_5_gram35_run0_eq (run_from_eq row5498Orientation.signs 8 16 0x825383725362723121305387328772857183658286328132326172317540213074837183506243814031813243813261 box5498_5_gram35_run8_eq (run_from_eq row5498Orientation.signs 8 8 0x8253837253627231213053873287728571836582863281323261723175402130 box5498_5_gram35_run16_eq (box5498_5_gram35_run24_eq)))

def box5498_5_gram35 : Tree 12 := .close 32 0x82538372536272312130538732877285718365828632813232617231754021307483718350624381403181324381326161302130658286328132603232612130
private theorem box5498_5_gram35_checked : box5498_5_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram35_run (by decide +kernel)

private def box5498_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram34_right.bind (run row5498Orientation.signs 8 0x3210218381737132723132107285718375402130321074834031213032105062813260324381213032106582863281322130321081622130))).map Grid.toRows)
private def box5498_5_gram36_run0 : Option (Grid 12) := box5498_5_gram36_run0Rows.map Grid.ofRows
private theorem box5498_5_gram36_run0_eq : (box5498_5_gram34_right.bind (run row5498Orientation.signs 8 0x3210218381737132723132107285718375402130321074834031213032105062813260324381213032106582863281322130321081622130)) = box5498_5_gram36_run0 := by decide +kernel

private def box5498_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram36_run0.bind (run row5498Orientation.signs 8 0x32102183817371327231321072857183754021303210748340312130321050628132603243812130))).map Grid.toRows)
private def box5498_5_gram36_run8 : Option (Grid 12) := box5498_5_gram36_run8Rows.map Grid.ofRows
private theorem box5498_5_gram36_run8_eq : (box5498_5_gram36_run0.bind (run row5498Orientation.signs 8 0x32102183817371327231321072857183754021303210748340312130321050628132603243812130)) = box5498_5_gram36_run8 := by decide +kernel

private def box5498_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram36_run8.bind (run row5498Orientation.signs 8 0x321021838173713272313210728571837540213032107483))).map Grid.toRows)
private def box5498_5_gram36_run16 : Option (Grid 12) := box5498_5_gram36_run16Rows.map Grid.ofRows
private theorem box5498_5_gram36_run16_eq : (box5498_5_gram36_run8.bind (run row5498Orientation.signs 8 0x321021838173713272313210728571837540213032107483)) = box5498_5_gram36_run16 := by decide +kernel

private def box5498_5_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram36_run16.bind (run row5498Orientation.signs 4 0x3210218381737132))).map Grid.toRows)
private def box5498_5_gram36_run24 : Option (Grid 12) := box5498_5_gram36_run24Rows.map Grid.ofRows
private theorem box5498_5_gram36_run24_eq : (box5498_5_gram36_run16.bind (run row5498Orientation.signs 4 0x3210218381737132)) = box5498_5_gram36_run24 := by decide +kernel

private theorem box5498_5_gram36_run : box5498_5_gram34_right.bind (run row5498Orientation.signs 28 0x3210218381737132723132107285718375402130321074834031213032105062813260324381213032106582863281322130321081622130) = box5498_5_gram36_run24 :=
  run_from_eq row5498Orientation.signs 8 20 0x3210218381737132723132107285718375402130321074834031213032105062813260324381213032106582863281322130321081622130 box5498_5_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 12 0x32102183817371327231321072857183754021303210748340312130321050628132603243812130 box5498_5_gram36_run8_eq (run_from_eq row5498Orientation.signs 8 4 0x321021838173713272313210728571837540213032107483 box5498_5_gram36_run16_eq (box5498_5_gram36_run24_eq)))

def box5498_5_gram36 : Tree 12 := .close 28 0x3210218381737132723132107285718375402130321074834031213032105062813260324381213032106582863281322130321081622130
private theorem box5498_5_gram36_checked : box5498_5_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram36_run (by decide +kernel)

def box5498_5_gram34 : Tree 12 := .split 0 0x0 2 3 (80429427495512) box5498_5_gram35 box5498_5_gram36
private theorem box5498_5_gram34_checked : box5498_5_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram34_run box5498_5_gram34_left_eq box5498_5_gram34_right_eq box5498_5_gram35_checked box5498_5_gram36_checked

def box5498_5_gram28 : Tree 12 := .split 0 0x0 3 8 (65738790323292) box5498_5_gram29 box5498_5_gram34
private theorem box5498_5_gram28_checked : box5498_5_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram28_run box5498_5_gram28_left_eq box5498_5_gram28_right_eq box5498_5_gram29_checked box5498_5_gram34_checked

def box5498_5_gram2 : Tree 12 := .split 0 0x0 2 8 (-159249262494504) box5498_5_gram3 box5498_5_gram28
private theorem box5498_5_gram2_checked : box5498_5_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram2_run box5498_5_gram2_left_eq box5498_5_gram2_right_eq box5498_5_gram3_checked box5498_5_gram28_checked

private theorem box5498_5_gram37_run : box5498_5_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram1_right

private def box5498_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_right 0 0 2 8 (-159249262494504) false).map Grid.toRows)
private def box5498_5_gram37_left : Option (Grid 12) := box5498_5_gram37_leftRows.map Grid.ofRows
private theorem box5498_5_gram37_left_eq : splitChild? row5498Orientation.signs box5498_5_gram1_right 0 0 2 8 (-159249262494504) false = box5498_5_gram37_left := by decide +kernel

private def box5498_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram1_right 0 0 2 8 (-159249262494504) true).map Grid.toRows)
private def box5498_5_gram37_right : Option (Grid 12) := box5498_5_gram37_rightRows.map Grid.ofRows
private theorem box5498_5_gram37_right_eq : splitChild? row5498Orientation.signs box5498_5_gram1_right 0 0 2 8 (-159249262494504) true = box5498_5_gram37_right := by decide +kernel

private def box5498_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram37_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_5_gram38_run0 : Option (Grid 12) := box5498_5_gram38_run0Rows.map Grid.ofRows
private theorem box5498_5_gram38_run0_eq : (box5498_5_gram37_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_5_gram38_run0 := by decide +kernel

private theorem box5498_5_gram38_run : box5498_5_gram37_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_5_gram38_run0 :=
  box5498_5_gram38_run0_eq

private def box5498_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram38_run0 0 0 3 8 (159249262494504) false).map Grid.toRows)
private def box5498_5_gram38_left : Option (Grid 12) := box5498_5_gram38_leftRows.map Grid.ofRows
private theorem box5498_5_gram38_left_eq : splitChild? row5498Orientation.signs box5498_5_gram38_run0 0 0 3 8 (159249262494504) false = box5498_5_gram38_left := by decide +kernel

private def box5498_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram38_run0 0 0 3 8 (159249262494504) true).map Grid.toRows)
private def box5498_5_gram38_right : Option (Grid 12) := box5498_5_gram38_rightRows.map Grid.ofRows
private theorem box5498_5_gram38_right_eq : splitChild? row5498Orientation.signs box5498_5_gram38_run0 0 0 3 8 (159249262494504) true = box5498_5_gram38_right := by decide +kernel

private theorem box5498_5_gram39_run : box5498_5_gram38_left.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram38_left :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram38_left

private def box5498_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram38_left 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram39_left : Option (Grid 12) := box5498_5_gram39_leftRows.map Grid.ofRows
private theorem box5498_5_gram39_left_eq : splitChild? row5498Orientation.signs box5498_5_gram38_left 0 0 2 3 (80429427495512) false = box5498_5_gram39_left := by decide +kernel

private def box5498_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram38_left 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram39_right : Option (Grid 12) := box5498_5_gram39_rightRows.map Grid.ofRows
private theorem box5498_5_gram39_right_eq : splitChild? row5498Orientation.signs box5498_5_gram38_left 0 0 2 3 (80429427495512) true = box5498_5_gram39_right := by decide +kernel

private def box5498_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram39_left.bind (run row5498Orientation.signs 8 0xb06232612130b28360323261613021306032))).map Grid.toRows)
private def box5498_5_gram40_run0 : Option (Grid 12) := box5498_5_gram40_run0Rows.map Grid.ofRows
private theorem box5498_5_gram40_run0_eq : (box5498_5_gram39_left.bind (run row5498Orientation.signs 8 0xb06232612130b28360323261613021306032)) = box5498_5_gram40_run0 := by decide +kernel

private def box5498_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram40_run0.bind (run row5498Orientation.signs 1 0xb062))).map Grid.toRows)
private def box5498_5_gram40_run8 : Option (Grid 12) := box5498_5_gram40_run8Rows.map Grid.ofRows
private theorem box5498_5_gram40_run8_eq : (box5498_5_gram40_run0.bind (run row5498Orientation.signs 1 0xb062)) = box5498_5_gram40_run8 := by decide +kernel

private theorem box5498_5_gram40_run : box5498_5_gram39_left.bind (run row5498Orientation.signs 9 0xb06232612130b28360323261613021306032) = box5498_5_gram40_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb06232612130b28360323261613021306032 box5498_5_gram40_run0_eq (box5498_5_gram40_run8_eq)

private def box5498_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram40_run8 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram40_left : Option (Grid 12) := box5498_5_gram40_leftRows.map Grid.ofRows
private theorem box5498_5_gram40_left_eq : splitChild? row5498Orientation.signs box5498_5_gram40_run8 0 0 2 8 (-182626880537307) false = box5498_5_gram40_left := by decide +kernel

private def box5498_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram40_run8 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram40_right : Option (Grid 12) := box5498_5_gram40_rightRows.map Grid.ofRows
private theorem box5498_5_gram40_right_eq : splitChild? row5498Orientation.signs box5498_5_gram40_run8 0 0 2 8 (-182626880537307) true = box5498_5_gram40_right := by decide +kernel

private def box5498_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram40_left.bind (run row5498Orientation.signs 8 0x60525032653053205063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_5_gram41_run0 : Option (Grid 12) := box5498_5_gram41_run0Rows.map Grid.ofRows
private theorem box5498_5_gram41_run0_eq : (box5498_5_gram40_left.bind (run row5498Orientation.signs 8 0x60525032653053205063538775b0b5825362b0625062b283658286528632)) = box5498_5_gram41_run0 := by decide +kernel

private def box5498_5_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram41_run0.bind (run row5498Orientation.signs 7 0x60525032653053205063538775b0))).map Grid.toRows)
private def box5498_5_gram41_run8 : Option (Grid 12) := box5498_5_gram41_run8Rows.map Grid.ofRows
private theorem box5498_5_gram41_run8_eq : (box5498_5_gram41_run0.bind (run row5498Orientation.signs 7 0x60525032653053205063538775b0)) = box5498_5_gram41_run8 := by decide +kernel

private theorem box5498_5_gram41_run : box5498_5_gram40_left.bind (run row5498Orientation.signs 15 0x60525032653053205063538775b0b5825362b0625062b283658286528632) = box5498_5_gram41_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x60525032653053205063538775b0b5825362b0625062b283658286528632 box5498_5_gram41_run0_eq (box5498_5_gram41_run8_eq)

def box5498_5_gram41 : Tree 12 := .close 15 0x60525032653053205063538775b0b5825362b0625062b283658286528632
private theorem box5498_5_gram41_checked : box5498_5_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram41_run (by decide +kernel)

private def box5498_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram40_right.bind (run row5498Orientation.signs 7 0x5362506275b8b582658281628632))).map Grid.toRows)
private def box5498_5_gram42_run0 : Option (Grid 12) := box5498_5_gram42_run0Rows.map Grid.ofRows
private theorem box5498_5_gram42_run0_eq : (box5498_5_gram40_right.bind (run row5498Orientation.signs 7 0x5362506275b8b582658281628632)) = box5498_5_gram42_run0 := by decide +kernel

private theorem box5498_5_gram42_run : box5498_5_gram40_right.bind (run row5498Orientation.signs 7 0x5362506275b8b582658281628632) = box5498_5_gram42_run0 :=
  box5498_5_gram42_run0_eq

private def box5498_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram42_run0 0 0 3 8 (135871644451701) false).map Grid.toRows)
private def box5498_5_gram42_left : Option (Grid 12) := box5498_5_gram42_leftRows.map Grid.ofRows
private theorem box5498_5_gram42_left_eq : splitChild? row5498Orientation.signs box5498_5_gram42_run0 0 0 3 8 (135871644451701) false = box5498_5_gram42_left := by decide +kernel

private def box5498_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram42_run0 0 0 3 8 (135871644451701) true).map Grid.toRows)
private def box5498_5_gram42_right : Option (Grid 12) := box5498_5_gram42_rightRows.map Grid.ofRows
private theorem box5498_5_gram42_right_eq : splitChild? row5498Orientation.signs box5498_5_gram42_run0 0 0 3 8 (135871644451701) true = box5498_5_gram42_right := by decide +kernel

private def box5498_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram42_left.bind (run row5498Orientation.signs 8 0x7421213042b872853285536265327132b4707540538772857543407140317483428343817231538771838132))).map Grid.toRows)
private def box5498_5_gram43_run0 : Option (Grid 12) := box5498_5_gram43_run0Rows.map Grid.ofRows
private theorem box5498_5_gram43_run0_eq : (box5498_5_gram42_left.bind (run row5498Orientation.signs 8 0x7421213042b872853285536265327132b4707540538772857543407140317483428343817231538771838132)) = box5498_5_gram43_run0 := by decide +kernel

private def box5498_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram43_run0.bind (run row5498Orientation.signs 8 0x7421213042b872853285536265327132b47075405387728575434071))).map Grid.toRows)
private def box5498_5_gram43_run8 : Option (Grid 12) := box5498_5_gram43_run8Rows.map Grid.ofRows
private theorem box5498_5_gram43_run8_eq : (box5498_5_gram43_run0.bind (run row5498Orientation.signs 8 0x7421213042b872853285536265327132b47075405387728575434071)) = box5498_5_gram43_run8 := by decide +kernel

private def box5498_5_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram43_run8.bind (run row5498Orientation.signs 6 0x7421213042b8728532855362))).map Grid.toRows)
private def box5498_5_gram43_run16 : Option (Grid 12) := box5498_5_gram43_run16Rows.map Grid.ofRows
private theorem box5498_5_gram43_run16_eq : (box5498_5_gram43_run8.bind (run row5498Orientation.signs 6 0x7421213042b8728532855362)) = box5498_5_gram43_run16 := by decide +kernel

private theorem box5498_5_gram43_run : box5498_5_gram42_left.bind (run row5498Orientation.signs 22 0x7421213042b872853285536265327132b4707540538772857543407140317483428343817231538771838132) = box5498_5_gram43_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x7421213042b872853285536265327132b4707540538772857543407140317483428343817231538771838132 box5498_5_gram43_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x7421213042b872853285536265327132b47075405387728575434071 box5498_5_gram43_run8_eq (box5498_5_gram43_run16_eq))

def box5498_5_gram43 : Tree 12 := .close 22 0x7421213042b872853285536265327132b4707540538772857543407140317483428343817231538771838132
private theorem box5498_5_gram43_checked : box5498_5_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram43_run (by decide +kernel)

private def box5498_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b4707483b06243814071403143877483b28371838173))).map Grid.toRows)
private def box5498_5_gram44_run0 : Option (Grid 12) := box5498_5_gram44_run0Rows.map Grid.ofRows
private theorem box5498_5_gram44_run0_eq : (box5498_5_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b4707483b06243814071403143877483b28371838173)) = box5498_5_gram44_run0 := by decide +kernel

private def box5498_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram44_run0.bind (run row5498Orientation.signs 5 0x21b6b184b4707483b062))).map Grid.toRows)
private def box5498_5_gram44_run8 : Option (Grid 12) := box5498_5_gram44_run8Rows.map Grid.ofRows
private theorem box5498_5_gram44_run8_eq : (box5498_5_gram44_run0.bind (run row5498Orientation.signs 5 0x21b6b184b4707483b062)) = box5498_5_gram44_run8 := by decide +kernel

private theorem box5498_5_gram44_run : box5498_5_gram42_right.bind (run row5498Orientation.signs 13 0x21b6b184b4707483b06243814071403143877483b28371838173) = box5498_5_gram44_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x21b6b184b4707483b06243814071403143877483b28371838173 box5498_5_gram44_run0_eq (box5498_5_gram44_run8_eq)

def box5498_5_gram44 : Tree 12 := .close 13 0x21b6b184b4707483b06243814071403143877483b28371838173
private theorem box5498_5_gram44_checked : box5498_5_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram44_run (by decide +kernel)

def box5498_5_gram42 : Tree 12 := .split 7 0x5362506275b8b582658281628632 3 8 (135871644451701) box5498_5_gram43 box5498_5_gram44
private theorem box5498_5_gram42_checked : box5498_5_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram42_run box5498_5_gram42_left_eq box5498_5_gram42_right_eq box5498_5_gram43_checked box5498_5_gram44_checked

def box5498_5_gram40 : Tree 12 := .split 9 0xb06232612130b28360323261613021306032 2 8 (-182626880537307) box5498_5_gram41 box5498_5_gram42
private theorem box5498_5_gram40_checked : box5498_5_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram40_run box5498_5_gram40_left_eq box5498_5_gram40_right_eq box5498_5_gram41_checked box5498_5_gram42_checked

private def box5498_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram39_right.bind (run row5498Orientation.signs 8 0x3210b0625062603221303210658286322130321021303210b2832130))).map Grid.toRows)
private def box5498_5_gram45_run0 : Option (Grid 12) := box5498_5_gram45_run0Rows.map Grid.ofRows
private theorem box5498_5_gram45_run0_eq : (box5498_5_gram39_right.bind (run row5498Orientation.signs 8 0x3210b0625062603221303210658286322130321021303210b2832130)) = box5498_5_gram45_run0 := by decide +kernel

private def box5498_5_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram45_run0.bind (run row5498Orientation.signs 6 0x3210b0625062603221303210))).map Grid.toRows)
private def box5498_5_gram45_run8 : Option (Grid 12) := box5498_5_gram45_run8Rows.map Grid.ofRows
private theorem box5498_5_gram45_run8_eq : (box5498_5_gram45_run0.bind (run row5498Orientation.signs 6 0x3210b0625062603221303210)) = box5498_5_gram45_run8 := by decide +kernel

private theorem box5498_5_gram45_run : box5498_5_gram39_right.bind (run row5498Orientation.signs 14 0x3210b0625062603221303210658286322130321021303210b2832130) = box5498_5_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x3210b0625062603221303210658286322130321021303210b2832130 box5498_5_gram45_run0_eq (box5498_5_gram45_run8_eq)

private def box5498_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram45_run8 0 0 2 8 (-182626880537307) false).map Grid.toRows)
private def box5498_5_gram45_left : Option (Grid 12) := box5498_5_gram45_leftRows.map Grid.ofRows
private theorem box5498_5_gram45_left_eq : splitChild? row5498Orientation.signs box5498_5_gram45_run8 0 0 2 8 (-182626880537307) false = box5498_5_gram45_left := by decide +kernel

private def box5498_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram45_run8 0 0 2 8 (-182626880537307) true).map Grid.toRows)
private def box5498_5_gram45_right : Option (Grid 12) := box5498_5_gram45_rightRows.map Grid.ofRows
private theorem box5498_5_gram45_right_eq : splitChild? row5498Orientation.signs box5498_5_gram45_run8 0 0 2 8 (-182626880537307) true = box5498_5_gram45_right := by decide +kernel

private def box5498_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram45_left.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582b062506275b0b283b582658286528632))).map Grid.toRows)
private def box5498_5_gram46_run0 : Option (Grid 12) := box5498_5_gram46_run0Rows.map Grid.ofRows
private theorem box5498_5_gram46_run0_eq : (box5498_5_gram45_left.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582b062506275b0b283b582658286528632)) = box5498_5_gram46_run0 := by decide +kernel

private def box5498_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram46_run0.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582))).map Grid.toRows)
private def box5498_5_gram46_run8 : Option (Grid 12) := box5498_5_gram46_run8Rows.map Grid.ofRows
private theorem box5498_5_gram46_run8_eq : (box5498_5_gram46_run0.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582)) = box5498_5_gram46_run8 := by decide +kernel

private def box5498_5_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram46_run8.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b853875063514265324251))).map Grid.toRows)
private def box5498_5_gram46_run16 : Option (Grid 12) := box5498_5_gram46_run16Rows.map Grid.ofRows
private theorem box5498_5_gram46_run16_eq : (box5498_5_gram46_run8.bind (run row5498Orientation.signs 8 0x6154645364526152514265325132435142515320512064b853875063514265324251)) = box5498_5_gram46_run16 := by decide +kernel

private def box5498_5_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram46_run16.bind (run row5498Orientation.signs 8 0x615464536452615251426532513243514251))).map Grid.toRows)
private def box5498_5_gram46_run24 : Option (Grid 12) := box5498_5_gram46_run24Rows.map Grid.ofRows
private theorem box5498_5_gram46_run24_eq : (box5498_5_gram46_run16.bind (run row5498Orientation.signs 8 0x615464536452615251426532513243514251)) = box5498_5_gram46_run24 := by decide +kernel

private def box5498_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram46_run24.bind (run row5498Orientation.signs 1 0x6154))).map Grid.toRows)
private def box5498_5_gram46_run32 : Option (Grid 12) := box5498_5_gram46_run32Rows.map Grid.ofRows
private theorem box5498_5_gram46_run32_eq : (box5498_5_gram46_run24.bind (run row5498Orientation.signs 1 0x6154)) = box5498_5_gram46_run32 := by decide +kernel

private theorem box5498_5_gram46_run : box5498_5_gram45_left.bind (run row5498Orientation.signs 33 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582b062506275b0b283b582658286528632) = box5498_5_gram46_run32 :=
  run_from_eq row5498Orientation.signs 8 25 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582b062506275b0b283b582658286528632 box5498_5_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 17 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582 box5498_5_gram46_run8_eq (run_from_eq row5498Orientation.signs 8 9 0x6154645364526152514265325132435142515320512064b853875063514265324251 box5498_5_gram46_run16_eq (run_from_eq row5498Orientation.signs 8 1 0x615464536452615251426532513243514251 box5498_5_gram46_run24_eq (box5498_5_gram46_run32_eq))))

def box5498_5_gram46 : Tree 12 := .close 33 0x6154645364526152514265325132435142515320512064b85387506351426532425175b05320512042b850b75387b485b582b062506275b0b283b582658286528632
private theorem box5498_5_gram46_checked : box5498_5_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram46_run (by decide +kernel)

private def box5498_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram45_right.bind (run row5498Orientation.signs 8 0x5387403175b050624381b582658281628632))).map Grid.toRows)
private def box5498_5_gram47_run0 : Option (Grid 12) := box5498_5_gram47_run0Rows.map Grid.ofRows
private theorem box5498_5_gram47_run0_eq : (box5498_5_gram45_right.bind (run row5498Orientation.signs 8 0x5387403175b050624381b582658281628632)) = box5498_5_gram47_run0 := by decide +kernel

private def box5498_5_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram47_run0.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_5_gram47_run8 : Option (Grid 12) := box5498_5_gram47_run8Rows.map Grid.ofRows
private theorem box5498_5_gram47_run8_eq : (box5498_5_gram47_run0.bind (run row5498Orientation.signs 1 0x5387)) = box5498_5_gram47_run8 := by decide +kernel

private theorem box5498_5_gram47_run : box5498_5_gram45_right.bind (run row5498Orientation.signs 9 0x5387403175b050624381b582658281628632) = box5498_5_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x5387403175b050624381b582658281628632 box5498_5_gram47_run0_eq (box5498_5_gram47_run8_eq)

private def box5498_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram47_run8 0 0 3 8 (135871644451701) false).map Grid.toRows)
private def box5498_5_gram47_left : Option (Grid 12) := box5498_5_gram47_leftRows.map Grid.ofRows
private theorem box5498_5_gram47_left_eq : splitChild? row5498Orientation.signs box5498_5_gram47_run8 0 0 3 8 (135871644451701) false = box5498_5_gram47_left := by decide +kernel

private def box5498_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram47_run8 0 0 3 8 (135871644451701) true).map Grid.toRows)
private def box5498_5_gram47_right : Option (Grid 12) := box5498_5_gram47_rightRows.map Grid.ofRows
private theorem box5498_5_gram47_right_eq : splitChild? row5498Orientation.signs box5498_5_gram47_run8 0 0 3 8 (135871644451701) true = box5498_5_gram47_right := by decide +kernel

private def box5498_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram47_left.bind (run row5498Orientation.signs 8 0x4352543242514321512042b850635362b4705387748342834381))).map Grid.toRows)
private def box5498_5_gram48_run0 : Option (Grid 12) := box5498_5_gram48_run0Rows.map Grid.ofRows
private theorem box5498_5_gram48_run0_eq : (box5498_5_gram47_left.bind (run row5498Orientation.signs 8 0x4352543242514321512042b850635362b4705387748342834381)) = box5498_5_gram48_run0 := by decide +kernel

private def box5498_5_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram48_run0.bind (run row5498Orientation.signs 5 0x43525432425143215120))).map Grid.toRows)
private def box5498_5_gram48_run8 : Option (Grid 12) := box5498_5_gram48_run8Rows.map Grid.ofRows
private theorem box5498_5_gram48_run8_eq : (box5498_5_gram48_run0.bind (run row5498Orientation.signs 5 0x43525432425143215120)) = box5498_5_gram48_run8 := by decide +kernel

private theorem box5498_5_gram48_run : box5498_5_gram47_left.bind (run row5498Orientation.signs 13 0x4352543242514321512042b850635362b4705387748342834381) = box5498_5_gram48_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x4352543242514321512042b850635362b4705387748342834381 box5498_5_gram48_run0_eq (box5498_5_gram48_run8_eq)

def box5498_5_gram48 : Tree 12 := .close 13 0x4352543242514321512042b850635362b4705387748342834381
private theorem box5498_5_gram48_checked : box5498_5_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram48_run (by decide +kernel)

private def box5498_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram47_right.bind (run row5498Orientation.signs 8 0x214343524271324174314321421042b8538772854071403175b0b4704387b5837483b2837183b083b3828031))).map Grid.toRows)
private def box5498_5_gram49_run0 : Option (Grid 12) := box5498_5_gram49_run0Rows.map Grid.ofRows
private theorem box5498_5_gram49_run0_eq : (box5498_5_gram47_right.bind (run row5498Orientation.signs 8 0x214343524271324174314321421042b8538772854071403175b0b4704387b5837483b2837183b083b3828031)) = box5498_5_gram49_run0 := by decide +kernel

private def box5498_5_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram49_run0.bind (run row5498Orientation.signs 8 0x214343524271324174314321421042b8538772854071403175b0b470))).map Grid.toRows)
private def box5498_5_gram49_run8 : Option (Grid 12) := box5498_5_gram49_run8Rows.map Grid.ofRows
private theorem box5498_5_gram49_run8_eq : (box5498_5_gram49_run0.bind (run row5498Orientation.signs 8 0x214343524271324174314321421042b8538772854071403175b0b470)) = box5498_5_gram49_run8 := by decide +kernel

private def box5498_5_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram49_run8.bind (run row5498Orientation.signs 6 0x214343524271324174314321))).map Grid.toRows)
private def box5498_5_gram49_run16 : Option (Grid 12) := box5498_5_gram49_run16Rows.map Grid.ofRows
private theorem box5498_5_gram49_run16_eq : (box5498_5_gram49_run8.bind (run row5498Orientation.signs 6 0x214343524271324174314321)) = box5498_5_gram49_run16 := by decide +kernel

private theorem box5498_5_gram49_run : box5498_5_gram47_right.bind (run row5498Orientation.signs 22 0x214343524271324174314321421042b8538772854071403175b0b4704387b5837483b2837183b083b3828031) = box5498_5_gram49_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x214343524271324174314321421042b8538772854071403175b0b4704387b5837483b2837183b083b3828031 box5498_5_gram49_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x214343524271324174314321421042b8538772854071403175b0b470 box5498_5_gram49_run8_eq (box5498_5_gram49_run16_eq))

def box5498_5_gram49 : Tree 12 := .close 22 0x214343524271324174314321421042b8538772854071403175b0b4704387b5837483b2837183b083b3828031
private theorem box5498_5_gram49_checked : box5498_5_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram49_run (by decide +kernel)

def box5498_5_gram47 : Tree 12 := .split 9 0x5387403175b050624381b582658281628632 3 8 (135871644451701) box5498_5_gram48 box5498_5_gram49
private theorem box5498_5_gram47_checked : box5498_5_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram47_run box5498_5_gram47_left_eq box5498_5_gram47_right_eq box5498_5_gram48_checked box5498_5_gram49_checked

def box5498_5_gram45 : Tree 12 := .split 14 0x3210b0625062603221303210658286322130321021303210b2832130 2 8 (-182626880537307) box5498_5_gram46 box5498_5_gram47
private theorem box5498_5_gram45_checked : box5498_5_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram45_run box5498_5_gram45_left_eq box5498_5_gram45_right_eq box5498_5_gram46_checked box5498_5_gram47_checked

def box5498_5_gram39 : Tree 12 := .split 0 0x0 2 3 (80429427495512) box5498_5_gram40 box5498_5_gram45
private theorem box5498_5_gram39_checked : box5498_5_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram39_run box5498_5_gram39_left_eq box5498_5_gram39_right_eq box5498_5_gram40_checked box5498_5_gram45_checked

private def box5498_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram38_right.bind (run row5498Orientation.signs 8 0x21b6b1846173b47076b3b06274814031b3874387b28371838163))).map Grid.toRows)
private def box5498_5_gram50_run0 : Option (Grid 12) := box5498_5_gram50_run0Rows.map Grid.ofRows
private theorem box5498_5_gram50_run0_eq : (box5498_5_gram38_right.bind (run row5498Orientation.signs 8 0x21b6b1846173b47076b3b06274814031b3874387b28371838163)) = box5498_5_gram50_run0 := by decide +kernel

private def box5498_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram50_run0.bind (run row5498Orientation.signs 5 0x21b6b1846173b47076b3))).map Grid.toRows)
private def box5498_5_gram50_run8 : Option (Grid 12) := box5498_5_gram50_run8Rows.map Grid.ofRows
private theorem box5498_5_gram50_run8_eq : (box5498_5_gram50_run0.bind (run row5498Orientation.signs 5 0x21b6b1846173b47076b3)) = box5498_5_gram50_run8 := by decide +kernel

private theorem box5498_5_gram50_run : box5498_5_gram38_right.bind (run row5498Orientation.signs 13 0x21b6b1846173b47076b3b06274814031b3874387b28371838163) = box5498_5_gram50_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x21b6b1846173b47076b3b06274814031b3874387b28371838163 box5498_5_gram50_run0_eq (box5498_5_gram50_run8_eq)

def box5498_5_gram50 : Tree 12 := .close 13 0x21b6b1846173b47076b3b06274814031b3874387b28371838163
private theorem box5498_5_gram50_checked : box5498_5_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram50_run (by decide +kernel)

def box5498_5_gram38 : Tree 12 := .split 1 0x8652 3 8 (159249262494504) box5498_5_gram39 box5498_5_gram50
private theorem box5498_5_gram38_checked : box5498_5_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram38_run box5498_5_gram38_left_eq box5498_5_gram38_right_eq box5498_5_gram39_checked box5498_5_gram50_checked

private theorem box5498_5_gram51_run : box5498_5_gram37_right.bind (run row5498Orientation.signs 0 0x0) = box5498_5_gram37_right :=
  run_from_zero row5498Orientation.signs 0 box5498_5_gram37_right

private def box5498_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram37_right 0 0 3 8 (159249262494504) false).map Grid.toRows)
private def box5498_5_gram51_left : Option (Grid 12) := box5498_5_gram51_leftRows.map Grid.ofRows
private theorem box5498_5_gram51_left_eq : splitChild? row5498Orientation.signs box5498_5_gram37_right 0 0 3 8 (159249262494504) false = box5498_5_gram51_left := by decide +kernel

private def box5498_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram37_right 0 0 3 8 (159249262494504) true).map Grid.toRows)
private def box5498_5_gram51_right : Option (Grid 12) := box5498_5_gram51_rightRows.map Grid.ofRows
private theorem box5498_5_gram51_right_eq : splitChild? row5498Orientation.signs box5498_5_gram37_right 0 0 3 8 (159249262494504) true = box5498_5_gram51_right := by decide +kernel

private def box5498_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram51_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_5_gram52_run0 : Option (Grid 12) := box5498_5_gram52_run0Rows.map Grid.ofRows
private theorem box5498_5_gram52_run0_eq : (box5498_5_gram51_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_5_gram52_run0 := by decide +kernel

private theorem box5498_5_gram52_run : box5498_5_gram51_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_5_gram52_run0 :=
  box5498_5_gram52_run0_eq

private def box5498_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram52_run0 0 0 2 3 (80429427495512) false).map Grid.toRows)
private def box5498_5_gram52_left : Option (Grid 12) := box5498_5_gram52_leftRows.map Grid.ofRows
private theorem box5498_5_gram52_left_eq : splitChild? row5498Orientation.signs box5498_5_gram52_run0 0 0 2 3 (80429427495512) false = box5498_5_gram52_left := by decide +kernel

private def box5498_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_5_gram52_run0 0 0 2 3 (80429427495512) true).map Grid.toRows)
private def box5498_5_gram52_right : Option (Grid 12) := box5498_5_gram52_rightRows.map Grid.ofRows
private theorem box5498_5_gram52_right_eq : splitChild? row5498Orientation.signs box5498_5_gram52_run0 0 0 2 3 (80429427495512) true = box5498_5_gram52_right := by decide +kernel

private def box5498_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram52_left.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130748343813261723180314031613021308162506286326032438132616582816221308632326161302130603232612130))).map Grid.toRows)
private def box5498_5_gram53_run0 : Option (Grid 12) := box5498_5_gram53_run0Rows.map Grid.ofRows
private theorem box5498_5_gram53_run0_eq : (box5498_5_gram52_left.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130748343813261723180314031613021308162506286326032438132616582816221308632326161302130603232612130)) = box5498_5_gram53_run0 := by decide +kernel

private def box5498_5_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram53_run0.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b17371327285754021307483438132617231803140316130213081625062863260324381326165828162))).map Grid.toRows)
private def box5498_5_gram53_run8 : Option (Grid 12) := box5498_5_gram53_run8Rows.map Grid.ofRows
private theorem box5498_5_gram53_run8_eq : (box5498_5_gram53_run0.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b17371327285754021307483438132617231803140316130213081625062863260324381326165828162)) = box5498_5_gram53_run8 := by decide +kernel

private def box5498_5_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram53_run8.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b173713272857540213074834381326172318031403161302130))).map Grid.toRows)
private def box5498_5_gram53_run16 : Option (Grid 12) := box5498_5_gram53_run16Rows.map Grid.ofRows
private theorem box5498_5_gram53_run16_eq : (box5498_5_gram53_run8.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b173713272857540213074834381326172318031403161302130)) = box5498_5_gram53_run16 := by decide +kernel

private def box5498_5_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram53_run16.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130))).map Grid.toRows)
private def box5498_5_gram53_run24 : Option (Grid 12) := box5498_5_gram53_run24Rows.map Grid.ofRows
private theorem box5498_5_gram53_run24_eq : (box5498_5_gram53_run16.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130)) = box5498_5_gram53_run24 := by decide +kernel

private def box5498_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram53_run24.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b062))).map Grid.toRows)
private def box5498_5_gram53_run32 : Option (Grid 12) := box5498_5_gram53_run32Rows.map Grid.ofRows
private theorem box5498_5_gram53_run32_eq : (box5498_5_gram53_run24.bind (run row5498Orientation.signs 8 0x21b6b184b471b2717480b470b162b062)) = box5498_5_gram53_run32 := by decide +kernel

private theorem box5498_5_gram53_run : box5498_5_gram52_left.bind (run row5498Orientation.signs 40 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130748343813261723180314031613021308162506286326032438132616582816221308632326161302130603232612130) = box5498_5_gram53_run32 :=
  run_from_eq row5498Orientation.signs 8 32 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130748343813261723180314031613021308162506286326032438132616582816221308632326161302130603232612130 box5498_5_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 24 0x21b6b184b471b2717480b470b162b0628062b2714071b17371327285754021307483438132617231803140316130213081625062863260324381326165828162 box5498_5_gram53_run8_eq (run_from_eq row5498Orientation.signs 8 16 0x21b6b184b471b2717480b470b162b0628062b2714071b173713272857540213074834381326172318031403161302130 box5498_5_gram53_run16_eq (run_from_eq row5498Orientation.signs 8 8 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130 box5498_5_gram53_run24_eq (box5498_5_gram53_run32_eq))))

def box5498_5_gram53 : Tree 12 := .close 40 0x21b6b184b471b2717480b470b162b0628062b2714071b1737132728575402130748343813261723180314031613021308162506286326032438132616582816221308632326161302130603232612130
private theorem box5498_5_gram53_checked : box5498_5_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box5498_5_gram53_run (by decide +kernel)

private def box5498_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram52_right.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187728572314031754021303210748343814031213032108162506286326032438121303210658281628632213032102130))).map Grid.toRows)
private def box5498_5_gram54_run0 : Option (Grid 12) := box5498_5_gram54_run0Rows.map Grid.ofRows
private theorem box5498_5_gram54_run0_eq : (box5498_5_gram52_right.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187728572314031754021303210748343814031213032108162506286326032438121303210658281628632213032102130)) = box5498_5_gram54_run0 := by decide +kernel

private def box5498_5_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run0.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b1877285723140317540213032107483438140312130321081625062863260324381))).map Grid.toRows)
private def box5498_5_gram54_run8 : Option (Grid 12) := box5498_5_gram54_run8Rows.map Grid.ofRows
private theorem box5498_5_gram54_run8_eq : (box5498_5_gram54_run0.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b1877285723140317540213032107483438140312130321081625062863260324381)) = box5498_5_gram54_run8 := by decide +kernel

private def box5498_5_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run8.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b18772857231403175402130321074834381))).map Grid.toRows)
private def box5498_5_gram54_run16 : Option (Grid 12) := box5498_5_gram54_run16Rows.map Grid.ofRows
private theorem box5498_5_gram54_run16_eq : (box5498_5_gram54_run8.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b18772857231403175402130321074834381)) = box5498_5_gram54_run16 := by decide +kernel

private def box5498_5_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run16.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187))).map Grid.toRows)
private def box5498_5_gram54_run24 : Option (Grid 12) := box5498_5_gram54_run24Rows.map Grid.ofRows
private theorem box5498_5_gram54_run24_eq : (box5498_5_gram54_run16.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187)) = box5498_5_gram54_run24 := by decide +kernel

private def box5498_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run24.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b173))).map Grid.toRows)
private def box5498_5_gram54_run32 : Option (Grid 12) := box5498_5_gram54_run32Rows.map Grid.ofRows
private theorem box5498_5_gram54_run32_eq : (box5498_5_gram54_run24.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b173)) = box5498_5_gram54_run32 := by decide +kernel

private def box5498_5_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run32.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b06280627132))).map Grid.toRows)
private def box5498_5_gram54_run40 : Option (Grid 12) := box5498_5_gram54_run40Rows.map Grid.ofRows
private theorem box5498_5_gram54_run40_eq : (box5498_5_gram54_run32.bind (run row5498Orientation.signs 8 0xb184b162b471b2717480b470b1737063b172b162b06280627132)) = box5498_5_gram54_run40 := by decide +kernel

private def box5498_5_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram54_run40.bind (run row5498Orientation.signs 5 0xb184b162b471b2717480))).map Grid.toRows)
private def box5498_5_gram54_run48 : Option (Grid 12) := box5498_5_gram54_run48Rows.map Grid.ofRows
private theorem box5498_5_gram54_run48_eq : (box5498_5_gram54_run40.bind (run row5498Orientation.signs 5 0xb184b162b471b2717480)) = box5498_5_gram54_run48 := by decide +kernel

private theorem box5498_5_gram54_run : box5498_5_gram52_right.bind (run row5498Orientation.signs 53 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187728572314031754021303210748343814031213032108162506286326032438121303210658281628632213032102130) = box5498_5_gram54_run48 :=
  run_from_eq row5498Orientation.signs 8 45 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187728572314031754021303210748343814031213032108162506286326032438121303210658281628632213032102130 box5498_5_gram54_run0_eq (run_from_eq row5498Orientation.signs 8 37 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b1877285723140317540213032107483438140312130321081625062863260324381 box5498_5_gram54_run8_eq (run_from_eq row5498Orientation.signs 8 29 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b18772857231403175402130321074834381 box5498_5_gram54_run16_eq (run_from_eq row5498Orientation.signs 8 21 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187 box5498_5_gram54_run24_eq (run_from_eq row5498Orientation.signs 8 13 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b173 box5498_5_gram54_run32_eq (run_from_eq row5498Orientation.signs 8 5 0xb184b162b471b2717480b470b1737063b172b162b06280627132 box5498_5_gram54_run40_eq (box5498_5_gram54_run48_eq))))))

def box5498_5_gram54 : Tree 12 := .close 53 0xb184b162b471b2717480b470b1737063b172b162b062806271326032b27140717261803176217285b1738162863271326132754021303210b187728572314031754021303210748343814031213032108162506286326032438121303210658281628632213032102130
private theorem box5498_5_gram54_checked : box5498_5_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram54_run (by decide +kernel)

def box5498_5_gram52 : Tree 12 := .split 1 0x7183 2 3 (80429427495512) box5498_5_gram53 box5498_5_gram54
private theorem box5498_5_gram52_checked : box5498_5_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram52_run box5498_5_gram52_left_eq box5498_5_gram52_right_eq box5498_5_gram53_checked box5498_5_gram54_checked

private def box5498_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram51_right.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b84387728574834031b470754043104387b0627481803140314387b28371838163))).map Grid.toRows)
private def box5498_5_gram55_run0 : Option (Grid 12) := box5498_5_gram55_run0Rows.map Grid.ofRows
private theorem box5498_5_gram55_run0_eq : (box5498_5_gram51_right.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b84387728574834031b470754043104387b0627481803140314387b28371838163)) = box5498_5_gram55_run0 := by decide +kernel

private def box5498_5_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram55_run0.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b84387728574834031b470754043104387))).map Grid.toRows)
private def box5498_5_gram55_run8 : Option (Grid 12) := box5498_5_gram55_run8Rows.map Grid.ofRows
private theorem box5498_5_gram55_run8_eq : (box5498_5_gram55_run0.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b84387728574834031b470754043104387)) = box5498_5_gram55_run8 := by decide +kernel

private def box5498_5_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram55_run8.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b8))).map Grid.toRows)
private def box5498_5_gram55_run16 : Option (Grid 12) := box5498_5_gram55_run16Rows.map Grid.ofRows
private theorem box5498_5_gram55_run16_eq : (box5498_5_gram55_run8.bind (run row5498Orientation.signs 8 0x74327241324142314321748032404320421042b8)) = box5498_5_gram55_run16 := by decide +kernel

private def box5498_5_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_5_gram55_run16.bind (run row5498Orientation.signs 2 0x74327241))).map Grid.toRows)
private def box5498_5_gram55_run24 : Option (Grid 12) := box5498_5_gram55_run24Rows.map Grid.ofRows
private theorem box5498_5_gram55_run24_eq : (box5498_5_gram55_run16.bind (run row5498Orientation.signs 2 0x74327241)) = box5498_5_gram55_run24 := by decide +kernel

private theorem box5498_5_gram55_run : box5498_5_gram51_right.bind (run row5498Orientation.signs 26 0x74327241324142314321748032404320421042b84387728574834031b470754043104387b0627481803140314387b28371838163) = box5498_5_gram55_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x74327241324142314321748032404320421042b84387728574834031b470754043104387b0627481803140314387b28371838163 box5498_5_gram55_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x74327241324142314321748032404320421042b84387728574834031b470754043104387 box5498_5_gram55_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x74327241324142314321748032404320421042b8 box5498_5_gram55_run16_eq (box5498_5_gram55_run24_eq)))

def box5498_5_gram55 : Tree 12 := .close 26 0x74327241324142314321748032404320421042b84387728574834031b470754043104387b0627481803140314387b28371838163
private theorem box5498_5_gram55_checked : box5498_5_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box5498_5_gram55_run (by decide +kernel)

def box5498_5_gram51 : Tree 12 := .split 0 0x0 3 8 (159249262494504) box5498_5_gram52 box5498_5_gram55
private theorem box5498_5_gram51_checked : box5498_5_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram51_run box5498_5_gram51_left_eq box5498_5_gram51_right_eq box5498_5_gram52_checked box5498_5_gram55_checked

def box5498_5_gram37 : Tree 12 := .split 0 0x0 2 8 (-159249262494504) box5498_5_gram38 box5498_5_gram51
private theorem box5498_5_gram37_checked : box5498_5_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_5_gram37_run box5498_5_gram37_left_eq box5498_5_gram37_right_eq box5498_5_gram38_checked box5498_5_gram51_checked

def box5498_5_gram1 : Tree 12 := .split 9 0x213032107263506260323261213032103261 3 8 (112494026408898) box5498_5_gram2 box5498_5_gram37
theorem box5498_5_gram1_checked : box5498_5_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_5_gram1_run box5498_5_gram1_left_eq box5498_5_gram1_right_eq box5498_5_gram2_checked box5498_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
