module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram377_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_28_gram617_run0 : Option (Grid 12) := box12112_28_gram617_run0Rows.map Grid.ofRows
private theorem box12112_28_gram617_run0_eq : (box12112_28_gram377_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130)) = box12112_28_gram617_run0 := by decide +kernel

private theorem box12112_28_gram617_run : box12112_28_gram377_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130) = box12112_28_gram617_run0 :=
  box12112_28_gram617_run0_eq

private def box12112_28_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram617_run0 0 0 3 6 (-26040566035374) false).map Grid.toRows)
private def box12112_28_gram617_left : Option (Grid 12) := box12112_28_gram617_leftRows.map Grid.ofRows
private theorem box12112_28_gram617_left_eq : splitChild? row12112Orientation.signs box12112_28_gram617_run0 0 0 3 6 (-26040566035374) false = box12112_28_gram617_left := by decide +kernel

private def box12112_28_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram617_run0 0 0 3 6 (-26040566035374) true).map Grid.toRows)
private def box12112_28_gram617_right : Option (Grid 12) := box12112_28_gram617_rightRows.map Grid.ofRows
private theorem box12112_28_gram617_right_eq : splitChild? row12112Orientation.signs box12112_28_gram617_run0 0 0 3 6 (-26040566035374) true = box12112_28_gram617_right := by decide +kernel

private theorem box12112_28_gram618_run : box12112_28_gram617_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram617_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram617_left

private def box12112_28_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram617_left 0 0 2 8 (-73869947641293) false).map Grid.toRows)
private def box12112_28_gram618_left : Option (Grid 12) := box12112_28_gram618_leftRows.map Grid.ofRows
private theorem box12112_28_gram618_left_eq : splitChild? row12112Orientation.signs box12112_28_gram617_left 0 0 2 8 (-73869947641293) false = box12112_28_gram618_left := by decide +kernel

private def box12112_28_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram617_left 0 0 2 8 (-73869947641293) true).map Grid.toRows)
private def box12112_28_gram618_right : Option (Grid 12) := box12112_28_gram618_rightRows.map Grid.ofRows
private theorem box12112_28_gram618_right_eq : splitChild? row12112Orientation.signs box12112_28_gram617_left 0 0 2 8 (-73869947641293) true = box12112_28_gram618_right := by decide +kernel

private def box12112_28_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram618_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_28_gram619_run0 : Option (Grid 12) := box12112_28_gram619_run0Rows.map Grid.ofRows
private theorem box12112_28_gram619_run0_eq : (box12112_28_gram618_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_28_gram619_run0 := by decide +kernel

private theorem box12112_28_gram619_run : box12112_28_gram618_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_28_gram619_run0 :=
  box12112_28_gram619_run0_eq

private def box12112_28_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram619_run0 0 0 3 6 (-49538679333867) false).map Grid.toRows)
private def box12112_28_gram619_left : Option (Grid 12) := box12112_28_gram619_leftRows.map Grid.ofRows
private theorem box12112_28_gram619_left_eq : splitChild? row12112Orientation.signs box12112_28_gram619_run0 0 0 3 6 (-49538679333867) false = box12112_28_gram619_left := by decide +kernel

private def box12112_28_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram619_run0 0 0 3 6 (-49538679333867) true).map Grid.toRows)
private def box12112_28_gram619_right : Option (Grid 12) := box12112_28_gram619_rightRows.map Grid.ofRows
private theorem box12112_28_gram619_right_eq : splitChild? row12112Orientation.signs box12112_28_gram619_run0 0 0 3 6 (-49538679333867) true = box12112_28_gram619_right := by decide +kernel

private def box12112_28_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram619_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_28_gram620_run0 : Option (Grid 12) := box12112_28_gram620_run0Rows.map Grid.ofRows
private theorem box12112_28_gram620_run0_eq : (box12112_28_gram619_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_28_gram620_run0 := by decide +kernel

private theorem box12112_28_gram620_run : box12112_28_gram619_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_28_gram620_run0 :=
  box12112_28_gram620_run0_eq

def box12112_28_gram620 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_28_gram620_checked : box12112_28_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram620_run (by decide +kernel)

private def box12112_28_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram619_right.bind (run row12112Orientation.signs 3 0x713286737263))).map Grid.toRows)
private def box12112_28_gram621_run0 : Option (Grid 12) := box12112_28_gram621_run0Rows.map Grid.ofRows
private theorem box12112_28_gram621_run0_eq : (box12112_28_gram619_right.bind (run row12112Orientation.signs 3 0x713286737263)) = box12112_28_gram621_run0 := by decide +kernel

private theorem box12112_28_gram621_run : box12112_28_gram619_right.bind (run row12112Orientation.signs 3 0x713286737263) = box12112_28_gram621_run0 :=
  box12112_28_gram621_run0_eq

private def box12112_28_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram621_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram621_left : Option (Grid 12) := box12112_28_gram621_leftRows.map Grid.ofRows
private theorem box12112_28_gram621_left_eq : splitChild? row12112Orientation.signs box12112_28_gram621_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram621_left := by decide +kernel

private def box12112_28_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram621_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram621_right : Option (Grid 12) := box12112_28_gram621_rightRows.map Grid.ofRows
private theorem box12112_28_gram621_right_eq : splitChild? row12112Orientation.signs box12112_28_gram621_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram621_right := by decide +kernel

private def box12112_28_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram621_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_28_gram622_run0 : Option (Grid 12) := box12112_28_gram622_run0Rows.map Grid.ofRows
private theorem box12112_28_gram622_run0_eq : (box12112_28_gram621_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_28_gram622_run0 := by decide +kernel

private theorem box12112_28_gram622_run : box12112_28_gram621_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_28_gram622_run0 :=
  box12112_28_gram622_run0_eq

def box12112_28_gram622 : Tree 12 := .close 2 0x82968632
private theorem box12112_28_gram622_checked : box12112_28_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram621_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram622_run (by decide +kernel)

private def box12112_28_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram621_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132))).map Grid.toRows)
private def box12112_28_gram623_run0 : Option (Grid 12) := box12112_28_gram623_run0Rows.map Grid.ofRows
private theorem box12112_28_gram623_run0_eq : (box12112_28_gram621_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132)) = box12112_28_gram623_run0 := by decide +kernel

private theorem box12112_28_gram623_run : box12112_28_gram621_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132) = box12112_28_gram623_run0 :=
  box12112_28_gram623_run0_eq

private def box12112_28_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram623_run0 0 0 3 6 (-37789622684621) false).map Grid.toRows)
private def box12112_28_gram623_left : Option (Grid 12) := box12112_28_gram623_leftRows.map Grid.ofRows
private theorem box12112_28_gram623_left_eq : splitChild? row12112Orientation.signs box12112_28_gram623_run0 0 0 3 6 (-37789622684621) false = box12112_28_gram623_left := by decide +kernel

private def box12112_28_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram623_run0 0 0 3 6 (-37789622684621) true).map Grid.toRows)
private def box12112_28_gram623_right : Option (Grid 12) := box12112_28_gram623_rightRows.map Grid.ofRows
private theorem box12112_28_gram623_right_eq : splitChild? row12112Orientation.signs box12112_28_gram623_run0 0 0 3 6 (-37789622684621) true = box12112_28_gram623_right := by decide +kernel

private def box12112_28_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram623_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_28_gram624_run0 : Option (Grid 12) := box12112_28_gram624_run0Rows.map Grid.ofRows
private theorem box12112_28_gram624_run0_eq : (box12112_28_gram623_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_28_gram624_run0 := by decide +kernel

private theorem box12112_28_gram624_run : box12112_28_gram623_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_28_gram624_run0 :=
  box12112_28_gram624_run0_eq

def box12112_28_gram624 : Tree 12 := .close 2 0x82968632
private theorem box12112_28_gram624_checked : box12112_28_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram624_run (by decide +kernel)

private def box12112_28_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram623_right.bind (run row12112Orientation.signs 32 0x928692858692958295628652927165988296928672839183958295629362863281329271829692867283918386328132927182969183936271329271928691838673726393626532))).map Grid.toRows)
private def box12112_28_gram625_run0 : Option (Grid 12) := box12112_28_gram625_run0Rows.map Grid.ofRows
private theorem box12112_28_gram625_run0_eq : (box12112_28_gram623_right.bind (run row12112Orientation.signs 32 0x928692858692958295628652927165988296928672839183958295629362863281329271829692867283918386328132927182969183936271329271928691838673726393626532)) = box12112_28_gram625_run0 := by decide +kernel

private def box12112_28_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram625_run0.bind (run row12112Orientation.signs 4 0x9286928586929582))).map Grid.toRows)
private def box12112_28_gram625_run32 : Option (Grid 12) := box12112_28_gram625_run32Rows.map Grid.ofRows
private theorem box12112_28_gram625_run32_eq : (box12112_28_gram625_run0.bind (run row12112Orientation.signs 4 0x9286928586929582)) = box12112_28_gram625_run32 := by decide +kernel

private theorem box12112_28_gram625_run : box12112_28_gram623_right.bind (run row12112Orientation.signs 36 0x928692858692958295628652927165988296928672839183958295629362863281329271829692867283918386328132927182969183936271329271928691838673726393626532) = box12112_28_gram625_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x928692858692958295628652927165988296928672839183958295629362863281329271829692867283918386328132927182969183936271329271928691838673726393626532 box12112_28_gram625_run0_eq (box12112_28_gram625_run32_eq)

def box12112_28_gram625 : Tree 12 := .close 36 0x928692858692958295628652927165988296928672839183958295629362863281329271829692867283918386328132927182969183936271329271928691838673726393626532
private theorem box12112_28_gram625_checked : box12112_28_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram625_run (by decide +kernel)

def box12112_28_gram623 : Tree 12 := .split 7 0x9271918393629271917292868132 3 6 (-37789622684621) box12112_28_gram624 box12112_28_gram625
private theorem box12112_28_gram623_checked : box12112_28_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram623_run box12112_28_gram623_left_eq box12112_28_gram623_right_eq box12112_28_gram624_checked box12112_28_gram625_checked

def box12112_28_gram621 : Tree 12 := .split 3 0x713286737263 2 8 (-96415740332584) box12112_28_gram622 box12112_28_gram623
private theorem box12112_28_gram621_checked : box12112_28_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram619_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram621_run box12112_28_gram621_left_eq box12112_28_gram621_right_eq box12112_28_gram622_checked box12112_28_gram623_checked

def box12112_28_gram619 : Tree 12 := .split 3 0x927172838632 3 6 (-49538679333867) box12112_28_gram620 box12112_28_gram621
private theorem box12112_28_gram619_checked : box12112_28_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram618_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram619_run box12112_28_gram619_left_eq box12112_28_gram619_right_eq box12112_28_gram620_checked box12112_28_gram621_checked

private def box12112_28_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram618_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_28_gram626_run0 : Option (Grid 12) := box12112_28_gram626_run0Rows.map Grid.ofRows
private theorem box12112_28_gram626_run0_eq : (box12112_28_gram618_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_28_gram626_run0 := by decide +kernel

private theorem box12112_28_gram626_run : box12112_28_gram618_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_28_gram626_run0 :=
  box12112_28_gram626_run0_eq

def box12112_28_gram626 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_28_gram626_checked : box12112_28_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram626_run (by decide +kernel)

def box12112_28_gram618 : Tree 12 := .split 0 0x0 2 8 (-73869947641293) box12112_28_gram619 box12112_28_gram626
private theorem box12112_28_gram618_checked : box12112_28_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram618_run box12112_28_gram618_left_eq box12112_28_gram618_right_eq box12112_28_gram619_checked box12112_28_gram626_checked

private def box12112_28_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram617_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_28_gram627_run0 : Option (Grid 12) := box12112_28_gram627_run0Rows.map Grid.ofRows
private theorem box12112_28_gram627_run0_eq : (box12112_28_gram617_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_28_gram627_run0 := by decide +kernel

private theorem box12112_28_gram627_run : box12112_28_gram617_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_28_gram627_run0 :=
  box12112_28_gram627_run0_eq

private def box12112_28_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram627_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
private def box12112_28_gram627_left : Option (Grid 12) := box12112_28_gram627_leftRows.map Grid.ofRows
private theorem box12112_28_gram627_left_eq : splitChild? row12112Orientation.signs box12112_28_gram627_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram627_left := by decide +kernel

private def box12112_28_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram627_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
private def box12112_28_gram627_right : Option (Grid 12) := box12112_28_gram627_rightRows.map Grid.ofRows
private theorem box12112_28_gram627_right_eq : splitChild? row12112Orientation.signs box12112_28_gram627_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram627_right := by decide +kernel

private def box12112_28_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram627_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram628_run0 : Option (Grid 12) := box12112_28_gram628_run0Rows.map Grid.ofRows
private theorem box12112_28_gram628_run0_eq : (box12112_28_gram627_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram628_run0 := by decide +kernel

private theorem box12112_28_gram628_run : box12112_28_gram627_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram628_run0 :=
  box12112_28_gram628_run0_eq

private def box12112_28_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram628_run0 0 0 3 6 (-2542452736881) false).map Grid.toRows)
private def box12112_28_gram628_left : Option (Grid 12) := box12112_28_gram628_leftRows.map Grid.ofRows
private theorem box12112_28_gram628_left_eq : splitChild? row12112Orientation.signs box12112_28_gram628_run0 0 0 3 6 (-2542452736881) false = box12112_28_gram628_left := by decide +kernel

private def box12112_28_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram628_run0 0 0 3 6 (-2542452736881) true).map Grid.toRows)
private def box12112_28_gram628_right : Option (Grid 12) := box12112_28_gram628_rightRows.map Grid.ofRows
private theorem box12112_28_gram628_right_eq : splitChild? row12112Orientation.signs box12112_28_gram628_run0 0 0 3 6 (-2542452736881) true = box12112_28_gram628_right := by decide +kernel

private def box12112_28_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram628_left.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_28_gram629_run0 : Option (Grid 12) := box12112_28_gram629_run0Rows.map Grid.ofRows
private theorem box12112_28_gram629_run0_eq : (box12112_28_gram628_left.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_28_gram629_run0 := by decide +kernel

private theorem box12112_28_gram629_run : box12112_28_gram628_left.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_28_gram629_run0 :=
  box12112_28_gram629_run0_eq

private def box12112_28_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram629_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram629_left : Option (Grid 12) := box12112_28_gram629_leftRows.map Grid.ofRows
private theorem box12112_28_gram629_left_eq : splitChild? row12112Orientation.signs box12112_28_gram629_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram629_left := by decide +kernel

private def box12112_28_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram629_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram629_right : Option (Grid 12) := box12112_28_gram629_rightRows.map Grid.ofRows
private theorem box12112_28_gram629_right_eq : splitChild? row12112Orientation.signs box12112_28_gram629_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram629_right := by decide +kernel

private def box12112_28_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram629_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632))).map Grid.toRows)
private def box12112_28_gram630_run0 : Option (Grid 12) := box12112_28_gram630_run0Rows.map Grid.ofRows
private theorem box12112_28_gram630_run0_eq : (box12112_28_gram629_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632)) = box12112_28_gram630_run0 := by decide +kernel

private theorem box12112_28_gram630_run : box12112_28_gram629_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632) = box12112_28_gram630_run0 :=
  box12112_28_gram630_run0_eq

def box12112_28_gram630 : Tree 12 := .close 8 0x92869285869295629271928672838632
private theorem box12112_28_gram630_checked : box12112_28_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram630_run (by decide +kernel)

private theorem box12112_28_gram631_run : box12112_28_gram629_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram629_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram629_right

private def box12112_28_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram629_right 0 0 3 6 (-14291509386128) false).map Grid.toRows)
private def box12112_28_gram631_left : Option (Grid 12) := box12112_28_gram631_leftRows.map Grid.ofRows
private theorem box12112_28_gram631_left_eq : splitChild? row12112Orientation.signs box12112_28_gram629_right 0 0 3 6 (-14291509386128) false = box12112_28_gram631_left := by decide +kernel

private def box12112_28_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram629_right 0 0 3 6 (-14291509386128) true).map Grid.toRows)
private def box12112_28_gram631_right : Option (Grid 12) := box12112_28_gram631_rightRows.map Grid.ofRows
private theorem box12112_28_gram631_right_eq : splitChild? row12112Orientation.signs box12112_28_gram629_right 0 0 3 6 (-14291509386128) true = box12112_28_gram631_right := by decide +kernel

private def box12112_28_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram631_left.bind (run row12112Orientation.signs 4 0x9362927161326130))).map Grid.toRows)
private def box12112_28_gram632_run0 : Option (Grid 12) := box12112_28_gram632_run0Rows.map Grid.ofRows
private theorem box12112_28_gram632_run0_eq : (box12112_28_gram631_left.bind (run row12112Orientation.signs 4 0x9362927161326130)) = box12112_28_gram632_run0 := by decide +kernel

private theorem box12112_28_gram632_run : box12112_28_gram631_left.bind (run row12112Orientation.signs 4 0x9362927161326130) = box12112_28_gram632_run0 :=
  box12112_28_gram632_run0_eq

private def box12112_28_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram632_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram632_left : Option (Grid 12) := box12112_28_gram632_leftRows.map Grid.ofRows
private theorem box12112_28_gram632_left_eq : splitChild? row12112Orientation.signs box12112_28_gram632_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram632_left := by decide +kernel

private def box12112_28_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram632_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram632_right : Option (Grid 12) := box12112_28_gram632_rightRows.map Grid.ofRows
private theorem box12112_28_gram632_right_eq : splitChild? row12112Orientation.signs box12112_28_gram632_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram632_right := by decide +kernel

private def box12112_28_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram632_left.bind (run row12112Orientation.signs 6 0x829692717283918386328132))).map Grid.toRows)
private def box12112_28_gram633_run0 : Option (Grid 12) := box12112_28_gram633_run0Rows.map Grid.ofRows
private theorem box12112_28_gram633_run0_eq : (box12112_28_gram632_left.bind (run row12112Orientation.signs 6 0x829692717283918386328132)) = box12112_28_gram633_run0 := by decide +kernel

private theorem box12112_28_gram633_run : box12112_28_gram632_left.bind (run row12112Orientation.signs 6 0x829692717283918386328132) = box12112_28_gram633_run0 :=
  box12112_28_gram633_run0_eq

def box12112_28_gram633 : Tree 12 := .close 6 0x829692717283918386328132
private theorem box12112_28_gram633_checked : box12112_28_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram632_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram633_run (by decide +kernel)

private def box12112_28_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram632_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132))).map Grid.toRows)
private def box12112_28_gram634_run0 : Option (Grid 12) := box12112_28_gram634_run0Rows.map Grid.ofRows
private theorem box12112_28_gram634_run0_eq : (box12112_28_gram632_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132)) = box12112_28_gram634_run0 := by decide +kernel

private theorem box12112_28_gram634_run : box12112_28_gram632_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132) = box12112_28_gram634_run0 :=
  box12112_28_gram634_run0_eq

def box12112_28_gram634 : Tree 12 := .close 13 0x6194648384539182863243214310867376324021428572838132
private theorem box12112_28_gram634_checked : box12112_28_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram632_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram634_run (by decide +kernel)

def box12112_28_gram632 : Tree 12 := .split 4 0x9362927161326130 2 8 (-85142843986939) box12112_28_gram633 box12112_28_gram634
private theorem box12112_28_gram632_checked : box12112_28_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram631_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram632_run box12112_28_gram632_left_eq box12112_28_gram632_right_eq box12112_28_gram633_checked box12112_28_gram634_checked

private def box12112_28_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram631_right.bind (run row12112Orientation.signs 6 0x936292718673613260326130))).map Grid.toRows)
private def box12112_28_gram635_run0 : Option (Grid 12) := box12112_28_gram635_run0Rows.map Grid.ofRows
private theorem box12112_28_gram635_run0_eq : (box12112_28_gram631_right.bind (run row12112Orientation.signs 6 0x936292718673613260326130)) = box12112_28_gram635_run0 := by decide +kernel

private theorem box12112_28_gram635_run : box12112_28_gram631_right.bind (run row12112Orientation.signs 6 0x936292718673613260326130) = box12112_28_gram635_run0 :=
  box12112_28_gram635_run0_eq

private def box12112_28_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram635_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram635_left : Option (Grid 12) := box12112_28_gram635_leftRows.map Grid.ofRows
private theorem box12112_28_gram635_left_eq : splitChild? row12112Orientation.signs box12112_28_gram635_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram635_left := by decide +kernel

private def box12112_28_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram635_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram635_right : Option (Grid 12) := box12112_28_gram635_rightRows.map Grid.ofRows
private theorem box12112_28_gram635_right_eq : splitChild? row12112Orientation.signs box12112_28_gram635_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram635_right := by decide +kernel

private def box12112_28_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram635_left.bind (run row12112Orientation.signs 24 0x632161989183816386929382936292719286718381638690907190319183706393629271928676837283918386328132))).map Grid.toRows)
private def box12112_28_gram636_run0 : Option (Grid 12) := box12112_28_gram636_run0Rows.map Grid.ofRows
private theorem box12112_28_gram636_run0_eq : (box12112_28_gram635_left.bind (run row12112Orientation.signs 24 0x632161989183816386929382936292719286718381638690907190319183706393629271928676837283918386328132)) = box12112_28_gram636_run0 := by decide +kernel

private theorem box12112_28_gram636_run : box12112_28_gram635_left.bind (run row12112Orientation.signs 24 0x632161989183816386929382936292719286718381638690907190319183706393629271928676837283918386328132) = box12112_28_gram636_run0 :=
  box12112_28_gram636_run0_eq

def box12112_28_gram636 : Tree 12 := .close 24 0x632161989183816386929382936292719286718381638690907190319183706393629271928676837283918386328132
private theorem box12112_28_gram636_checked : box12112_28_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram635_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram636_run (by decide +kernel)

private def box12112_28_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram635_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132))).map Grid.toRows)
private def box12112_28_gram637_run0 : Option (Grid 12) := box12112_28_gram637_run0Rows.map Grid.ofRows
private theorem box12112_28_gram637_run0_eq : (box12112_28_gram635_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132)) = box12112_28_gram637_run0 := by decide +kernel

private theorem box12112_28_gram637_run : box12112_28_gram635_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132) = box12112_28_gram637_run0 :=
  box12112_28_gram637_run0_eq

def box12112_28_gram637 : Tree 12 := .close 13 0x6194648384539182863243214310867376324021428572838132
private theorem box12112_28_gram637_checked : box12112_28_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram635_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram637_run (by decide +kernel)

def box12112_28_gram635 : Tree 12 := .split 6 0x936292718673613260326130 2 8 (-85142843986939) box12112_28_gram636 box12112_28_gram637
private theorem box12112_28_gram635_checked : box12112_28_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram635_run box12112_28_gram635_left_eq box12112_28_gram635_right_eq box12112_28_gram636_checked box12112_28_gram637_checked

def box12112_28_gram631 : Tree 12 := .split 0 0x0 3 6 (-14291509386128) box12112_28_gram632 box12112_28_gram635
private theorem box12112_28_gram631_checked : box12112_28_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram631_run box12112_28_gram631_left_eq box12112_28_gram631_right_eq box12112_28_gram632_checked box12112_28_gram635_checked

def box12112_28_gram629 : Tree 12 := .split 3 0x867372636532 2 8 (-96415740332584) box12112_28_gram630 box12112_28_gram631
private theorem box12112_28_gram629_checked : box12112_28_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram629_run box12112_28_gram629_left_eq box12112_28_gram629_right_eq box12112_28_gram630_checked box12112_28_gram631_checked

private def box12112_28_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram628_right.bind (run row12112Orientation.signs 7 0x4251513251207263506365326130))).map Grid.toRows)
private def box12112_28_gram638_run0 : Option (Grid 12) := box12112_28_gram638_run0Rows.map Grid.ofRows
private theorem box12112_28_gram638_run0_eq : (box12112_28_gram628_right.bind (run row12112Orientation.signs 7 0x4251513251207263506365326130)) = box12112_28_gram638_run0 := by decide +kernel

private theorem box12112_28_gram638_run : box12112_28_gram628_right.bind (run row12112Orientation.signs 7 0x4251513251207263506365326130) = box12112_28_gram638_run0 :=
  box12112_28_gram638_run0_eq

private def box12112_28_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram638_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram638_left : Option (Grid 12) := box12112_28_gram638_leftRows.map Grid.ofRows
private theorem box12112_28_gram638_left_eq : splitChild? row12112Orientation.signs box12112_28_gram638_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram638_left := by decide +kernel

private def box12112_28_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram638_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram638_right : Option (Grid 12) := box12112_28_gram638_rightRows.map Grid.ofRows
private theorem box12112_28_gram638_right_eq : splitChild? row12112Orientation.signs box12112_28_gram638_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram638_right := by decide +kernel

private def box12112_28_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram638_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132))).map Grid.toRows)
private def box12112_28_gram639_run0 : Option (Grid 12) := box12112_28_gram639_run0Rows.map Grid.ofRows
private theorem box12112_28_gram639_run0_eq : (box12112_28_gram638_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132)) = box12112_28_gram639_run0 := by decide +kernel

private theorem box12112_28_gram639_run : box12112_28_gram638_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132) = box12112_28_gram639_run0 :=
  box12112_28_gram639_run0_eq

private def box12112_28_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram639_run0 0 0 3 6 (9206603912365) false).map Grid.toRows)
private def box12112_28_gram639_left : Option (Grid 12) := box12112_28_gram639_leftRows.map Grid.ofRows
private theorem box12112_28_gram639_left_eq : splitChild? row12112Orientation.signs box12112_28_gram639_run0 0 0 3 6 (9206603912365) false = box12112_28_gram639_left := by decide +kernel

private def box12112_28_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram639_run0 0 0 3 6 (9206603912365) true).map Grid.toRows)
private def box12112_28_gram639_right : Option (Grid 12) := box12112_28_gram639_rightRows.map Grid.ofRows
private theorem box12112_28_gram639_right_eq : splitChild? row12112Orientation.signs box12112_28_gram639_run0 0 0 3 6 (9206603912365) true = box12112_28_gram639_right := by decide +kernel

private def box12112_28_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram639_left.bind (run row12112Orientation.signs 5 0x80328296928686738632))).map Grid.toRows)
private def box12112_28_gram640_run0 : Option (Grid 12) := box12112_28_gram640_run0Rows.map Grid.ofRows
private theorem box12112_28_gram640_run0_eq : (box12112_28_gram639_left.bind (run row12112Orientation.signs 5 0x80328296928686738632)) = box12112_28_gram640_run0 := by decide +kernel

private theorem box12112_28_gram640_run : box12112_28_gram639_left.bind (run row12112Orientation.signs 5 0x80328296928686738632) = box12112_28_gram640_run0 :=
  box12112_28_gram640_run0_eq

def box12112_28_gram640 : Tree 12 := .close 5 0x80328296928686738632
private theorem box12112_28_gram640_checked : box12112_28_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram639_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram640_run (by decide +kernel)

private def box12112_28_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram639_right.bind (run row12112Orientation.signs 32 0x81966194648391838163845393829362432186908296928680634391927190719031869091839063936292869071869070639382907190317683918386737063936261326032))).map Grid.toRows)
private def box12112_28_gram641_run0 : Option (Grid 12) := box12112_28_gram641_run0Rows.map Grid.ofRows
private theorem box12112_28_gram641_run0_eq : (box12112_28_gram639_right.bind (run row12112Orientation.signs 32 0x81966194648391838163845393829362432186908296928680634391927190719031869091839063936292869071869070639382907190317683918386737063936261326032)) = box12112_28_gram641_run0 := by decide +kernel

private def box12112_28_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram641_run0.bind (run row12112Orientation.signs 3 0x819661946483))).map Grid.toRows)
private def box12112_28_gram641_run32 : Option (Grid 12) := box12112_28_gram641_run32Rows.map Grid.ofRows
private theorem box12112_28_gram641_run32_eq : (box12112_28_gram641_run0.bind (run row12112Orientation.signs 3 0x819661946483)) = box12112_28_gram641_run32 := by decide +kernel

private theorem box12112_28_gram641_run : box12112_28_gram639_right.bind (run row12112Orientation.signs 35 0x81966194648391838163845393829362432186908296928680634391927190719031869091839063936292869071869070639382907190317683918386737063936261326032) = box12112_28_gram641_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x81966194648391838163845393829362432186908296928680634391927190719031869091839063936292869071869070639382907190317683918386737063936261326032 box12112_28_gram641_run0_eq (box12112_28_gram641_run32_eq)

def box12112_28_gram641 : Tree 12 := .close 35 0x81966194648391838163845393829362432186908296928680634391927190719031869091839063936292869071869070639382907190317683918386737063936261326032
private theorem box12112_28_gram641_checked : box12112_28_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram639_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram641_run (by decide +kernel)

def box12112_28_gram639 : Tree 12 := .split 8 0x92719183936276329271728386328132 3 6 (9206603912365) box12112_28_gram640 box12112_28_gram641
private theorem box12112_28_gram639_checked : box12112_28_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram638_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram639_run box12112_28_gram639_left_eq box12112_28_gram639_right_eq box12112_28_gram640_checked box12112_28_gram641_checked

private def box12112_28_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram638_right.bind (run row12112Orientation.signs 1 0x9271))).map Grid.toRows)
private def box12112_28_gram642_run0 : Option (Grid 12) := box12112_28_gram642_run0Rows.map Grid.ofRows
private theorem box12112_28_gram642_run0_eq : (box12112_28_gram638_right.bind (run row12112Orientation.signs 1 0x9271)) = box12112_28_gram642_run0 := by decide +kernel

private theorem box12112_28_gram642_run : box12112_28_gram638_right.bind (run row12112Orientation.signs 1 0x9271) = box12112_28_gram642_run0 :=
  box12112_28_gram642_run0_eq

private def box12112_28_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram642_run0 0 0 3 6 (9206603912365) false).map Grid.toRows)
private def box12112_28_gram642_left : Option (Grid 12) := box12112_28_gram642_leftRows.map Grid.ofRows
private theorem box12112_28_gram642_left_eq : splitChild? row12112Orientation.signs box12112_28_gram642_run0 0 0 3 6 (9206603912365) false = box12112_28_gram642_left := by decide +kernel

private def box12112_28_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram642_run0 0 0 3 6 (9206603912365) true).map Grid.toRows)
private def box12112_28_gram642_right : Option (Grid 12) := box12112_28_gram642_rightRows.map Grid.ofRows
private theorem box12112_28_gram642_right_eq : splitChild? row12112Orientation.signs box12112_28_gram642_run0 0 0 3 6 (9206603912365) true = box12112_28_gram642_right := by decide +kernel

private def box12112_28_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram642_left.bind (run row12112Orientation.signs 3 0x902186736032))).map Grid.toRows)
private def box12112_28_gram643_run0 : Option (Grid 12) := box12112_28_gram643_run0Rows.map Grid.ofRows
private theorem box12112_28_gram643_run0_eq : (box12112_28_gram642_left.bind (run row12112Orientation.signs 3 0x902186736032)) = box12112_28_gram643_run0 := by decide +kernel

private theorem box12112_28_gram643_run : box12112_28_gram642_left.bind (run row12112Orientation.signs 3 0x902186736032) = box12112_28_gram643_run0 :=
  box12112_28_gram643_run0_eq

private def box12112_28_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram643_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram643_left : Option (Grid 12) := box12112_28_gram643_leftRows.map Grid.ofRows
private theorem box12112_28_gram643_left_eq : splitChild? row12112Orientation.signs box12112_28_gram643_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram643_left := by decide +kernel

private def box12112_28_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram643_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram643_right : Option (Grid 12) := box12112_28_gram643_rightRows.map Grid.ofRows
private theorem box12112_28_gram643_right_eq : splitChild? row12112Orientation.signs box12112_28_gram643_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram643_right := by decide +kernel

private def box12112_28_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram643_left.bind (run row12112Orientation.signs 13 0x9063936292719071918370639362927192867683728386328132))).map Grid.toRows)
private def box12112_28_gram644_run0 : Option (Grid 12) := box12112_28_gram644_run0Rows.map Grid.ofRows
private theorem box12112_28_gram644_run0_eq : (box12112_28_gram643_left.bind (run row12112Orientation.signs 13 0x9063936292719071918370639362927192867683728386328132)) = box12112_28_gram644_run0 := by decide +kernel

private theorem box12112_28_gram644_run : box12112_28_gram643_left.bind (run row12112Orientation.signs 13 0x9063936292719071918370639362927192867683728386328132) = box12112_28_gram644_run0 :=
  box12112_28_gram644_run0_eq

private def box12112_28_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram644_run0 0 0 2 3 (98423803158485) false).map Grid.toRows)
private def box12112_28_gram644_left : Option (Grid 12) := box12112_28_gram644_leftRows.map Grid.ofRows
private theorem box12112_28_gram644_left_eq : splitChild? row12112Orientation.signs box12112_28_gram644_run0 0 0 2 3 (98423803158485) false = box12112_28_gram644_left := by decide +kernel

private def box12112_28_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram644_run0 0 0 2 3 (98423803158485) true).map Grid.toRows)
private def box12112_28_gram644_right : Option (Grid 12) := box12112_28_gram644_rightRows.map Grid.ofRows
private theorem box12112_28_gram644_right_eq : splitChild? row12112Orientation.signs box12112_28_gram644_run0 0 0 2 3 (98423803158485) true = box12112_28_gram644_right := by decide +kernel

private def box12112_28_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram644_left.bind (run row12112Orientation.signs 17 0x61946483845386929271432143104210928672837183816386326132402186902130))).map Grid.toRows)
private def box12112_28_gram645_run0 : Option (Grid 12) := box12112_28_gram645_run0Rows.map Grid.ofRows
private theorem box12112_28_gram645_run0_eq : (box12112_28_gram644_left.bind (run row12112Orientation.signs 17 0x61946483845386929271432143104210928672837183816386326132402186902130)) = box12112_28_gram645_run0 := by decide +kernel

private theorem box12112_28_gram645_run : box12112_28_gram644_left.bind (run row12112Orientation.signs 17 0x61946483845386929271432143104210928672837183816386326132402186902130) = box12112_28_gram645_run0 :=
  box12112_28_gram645_run0_eq

def box12112_28_gram645 : Tree 12 := .close 17 0x61946483845386929271432143104210928672837183816386326132402186902130
private theorem box12112_28_gram645_checked : box12112_28_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram644_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram645_run (by decide +kernel)

private def box12112_28_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram644_right.bind (run row12112Orientation.signs 16 0x6194648384538692613292714321213043104210321092868632402186902130))).map Grid.toRows)
private def box12112_28_gram646_run0 : Option (Grid 12) := box12112_28_gram646_run0Rows.map Grid.ofRows
private theorem box12112_28_gram646_run0_eq : (box12112_28_gram644_right.bind (run row12112Orientation.signs 16 0x6194648384538692613292714321213043104210321092868632402186902130)) = box12112_28_gram646_run0 := by decide +kernel

private theorem box12112_28_gram646_run : box12112_28_gram644_right.bind (run row12112Orientation.signs 16 0x6194648384538692613292714321213043104210321092868632402186902130) = box12112_28_gram646_run0 :=
  box12112_28_gram646_run0_eq

def box12112_28_gram646 : Tree 12 := .close 16 0x6194648384538692613292714321213043104210321092868632402186902130
private theorem box12112_28_gram646_checked : box12112_28_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram644_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram646_run (by decide +kernel)

def box12112_28_gram644 : Tree 12 := .split 13 0x9063936292719071918370639362927192867683728386328132 2 3 (98423803158485) box12112_28_gram645 box12112_28_gram646
private theorem box12112_28_gram644_checked : box12112_28_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram643_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram644_run box12112_28_gram644_left_eq box12112_28_gram644_right_eq box12112_28_gram645_checked box12112_28_gram646_checked

private def box12112_28_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram643_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132))).map Grid.toRows)
private def box12112_28_gram647_run0 : Option (Grid 12) := box12112_28_gram647_run0Rows.map Grid.ofRows
private theorem box12112_28_gram647_run0_eq : (box12112_28_gram643_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132)) = box12112_28_gram647_run0 := by decide +kernel

private theorem box12112_28_gram647_run : box12112_28_gram643_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132) = box12112_28_gram647_run0 :=
  box12112_28_gram647_run0_eq

def box12112_28_gram647 : Tree 12 := .close 16 0x6194648384539182863243214310867353827632532140214285728351828132
private theorem box12112_28_gram647_checked : box12112_28_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram647_run (by decide +kernel)

def box12112_28_gram643 : Tree 12 := .split 3 0x902186736032 2 8 (-85142843986939) box12112_28_gram644 box12112_28_gram647
private theorem box12112_28_gram643_checked : box12112_28_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram642_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram643_run box12112_28_gram643_left_eq box12112_28_gram643_right_eq box12112_28_gram644_checked box12112_28_gram647_checked

private def box12112_28_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram642_right.bind (run row12112Orientation.signs 1 0x9021))).map Grid.toRows)
private def box12112_28_gram648_run0 : Option (Grid 12) := box12112_28_gram648_run0Rows.map Grid.ofRows
private theorem box12112_28_gram648_run0_eq : (box12112_28_gram642_right.bind (run row12112Orientation.signs 1 0x9021)) = box12112_28_gram648_run0 := by decide +kernel

private theorem box12112_28_gram648_run : box12112_28_gram642_right.bind (run row12112Orientation.signs 1 0x9021) = box12112_28_gram648_run0 :=
  box12112_28_gram648_run0_eq

private def box12112_28_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram648_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram648_left : Option (Grid 12) := box12112_28_gram648_leftRows.map Grid.ofRows
private theorem box12112_28_gram648_left_eq : splitChild? row12112Orientation.signs box12112_28_gram648_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram648_left := by decide +kernel

private def box12112_28_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram648_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram648_right : Option (Grid 12) := box12112_28_gram648_rightRows.map Grid.ofRows
private theorem box12112_28_gram648_right_eq : splitChild? row12112Orientation.signs box12112_28_gram648_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram648_right := by decide +kernel

private def box12112_28_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram648_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132))).map Grid.toRows)
private def box12112_28_gram649_run0 : Option (Grid 12) := box12112_28_gram649_run0Rows.map Grid.ofRows
private theorem box12112_28_gram649_run0_eq : (box12112_28_gram648_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132)) = box12112_28_gram649_run0 := by decide +kernel

private theorem box12112_28_gram649_run : box12112_28_gram648_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132) = box12112_28_gram649_run0 :=
  box12112_28_gram649_run0_eq

private def box12112_28_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram649_run0 0 0 2 3 (98423803158485) false).map Grid.toRows)
private def box12112_28_gram649_left : Option (Grid 12) := box12112_28_gram649_leftRows.map Grid.ofRows
private theorem box12112_28_gram649_left_eq : splitChild? row12112Orientation.signs box12112_28_gram649_run0 0 0 2 3 (98423803158485) false = box12112_28_gram649_left := by decide +kernel

private def box12112_28_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram649_run0 0 0 2 3 (98423803158485) true).map Grid.toRows)
private def box12112_28_gram649_right : Option (Grid 12) := box12112_28_gram649_rightRows.map Grid.ofRows
private theorem box12112_28_gram649_right_eq : splitChild? row12112Orientation.signs box12112_28_gram649_run0 0 0 2 3 (98423803158485) true = box12112_28_gram649_right := by decide +kernel

private def box12112_28_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram649_left.bind (run row12112Orientation.signs 18 0x619464838453538286324321869053204310508290628652653261328032603240212130))).map Grid.toRows)
private def box12112_28_gram650_run0 : Option (Grid 12) := box12112_28_gram650_run0Rows.map Grid.ofRows
private theorem box12112_28_gram650_run0_eq : (box12112_28_gram649_left.bind (run row12112Orientation.signs 18 0x619464838453538286324321869053204310508290628652653261328032603240212130)) = box12112_28_gram650_run0 := by decide +kernel

private theorem box12112_28_gram650_run : box12112_28_gram649_left.bind (run row12112Orientation.signs 18 0x619464838453538286324321869053204310508290628652653261328032603240212130) = box12112_28_gram650_run0 :=
  box12112_28_gram650_run0_eq

def box12112_28_gram650 : Tree 12 := .close 18 0x619464838453538286324321869053204310508290628652653261328032603240212130
private theorem box12112_28_gram650_checked : box12112_28_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram650_run (by decide +kernel)

private def box12112_28_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram649_right.bind (run row12112Orientation.signs 15 0x916491836430406393626132603240314321213043104210321040212130))).map Grid.toRows)
private def box12112_28_gram651_run0 : Option (Grid 12) := box12112_28_gram651_run0Rows.map Grid.ofRows
private theorem box12112_28_gram651_run0_eq : (box12112_28_gram649_right.bind (run row12112Orientation.signs 15 0x916491836430406393626132603240314321213043104210321040212130)) = box12112_28_gram651_run0 := by decide +kernel

private theorem box12112_28_gram651_run : box12112_28_gram649_right.bind (run row12112Orientation.signs 15 0x916491836430406393626132603240314321213043104210321040212130) = box12112_28_gram651_run0 :=
  box12112_28_gram651_run0_eq

def box12112_28_gram651 : Tree 12 := .close 15 0x916491836430406393626132603240314321213043104210321040212130
private theorem box12112_28_gram651_checked : box12112_28_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram651_run (by decide +kernel)

def box12112_28_gram649 : Tree 12 := .split 6 0x907191837063936276838132 2 3 (98423803158485) box12112_28_gram650 box12112_28_gram651
private theorem box12112_28_gram649_checked : box12112_28_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram648_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram649_run box12112_28_gram649_left_eq box12112_28_gram649_right_eq box12112_28_gram650_checked box12112_28_gram651_checked

private def box12112_28_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram648_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132))).map Grid.toRows)
private def box12112_28_gram652_run0 : Option (Grid 12) := box12112_28_gram652_run0Rows.map Grid.ofRows
private theorem box12112_28_gram652_run0_eq : (box12112_28_gram648_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132)) = box12112_28_gram652_run0 := by decide +kernel

private theorem box12112_28_gram652_run : box12112_28_gram648_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310867353827632532140214285728351828132) = box12112_28_gram652_run0 :=
  box12112_28_gram652_run0_eq

def box12112_28_gram652 : Tree 12 := .close 16 0x6194648384539182863243214310867353827632532140214285728351828132
private theorem box12112_28_gram652_checked : box12112_28_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram648_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram652_run (by decide +kernel)

def box12112_28_gram648 : Tree 12 := .split 1 0x9021 2 8 (-85142843986939) box12112_28_gram649 box12112_28_gram652
private theorem box12112_28_gram648_checked : box12112_28_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram648_run box12112_28_gram648_left_eq box12112_28_gram648_right_eq box12112_28_gram649_checked box12112_28_gram652_checked

def box12112_28_gram642 : Tree 12 := .split 1 0x9271 3 6 (9206603912365) box12112_28_gram643 box12112_28_gram648
private theorem box12112_28_gram642_checked : box12112_28_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram638_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram642_run box12112_28_gram642_left_eq box12112_28_gram642_right_eq box12112_28_gram643_checked box12112_28_gram648_checked

def box12112_28_gram638 : Tree 12 := .split 7 0x4251513251207263506365326130 2 8 (-96415740332584) box12112_28_gram639 box12112_28_gram642
private theorem box12112_28_gram638_checked : box12112_28_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram638_run box12112_28_gram638_left_eq box12112_28_gram638_right_eq box12112_28_gram639_checked box12112_28_gram642_checked

def box12112_28_gram628 : Tree 12 := .split 1 0x7283 3 6 (-2542452736881) box12112_28_gram629 box12112_28_gram638
private theorem box12112_28_gram628_checked : box12112_28_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram628_run box12112_28_gram628_left_eq box12112_28_gram628_right_eq box12112_28_gram629_checked box12112_28_gram638_checked

private def box12112_28_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram627_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_28_gram653_run0 : Option (Grid 12) := box12112_28_gram653_run0Rows.map Grid.ofRows
private theorem box12112_28_gram653_run0_eq : (box12112_28_gram627_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_28_gram653_run0 := by decide +kernel

private theorem box12112_28_gram653_run : box12112_28_gram627_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_28_gram653_run0 :=
  box12112_28_gram653_run0_eq

def box12112_28_gram653 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_28_gram653_checked : box12112_28_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram627_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram653_run (by decide +kernel)

def box12112_28_gram627 : Tree 12 := .split 1 0x6032 2 8 (-73869947641293) box12112_28_gram628 box12112_28_gram653
private theorem box12112_28_gram627_checked : box12112_28_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram627_run box12112_28_gram627_left_eq box12112_28_gram627_right_eq box12112_28_gram628_checked box12112_28_gram653_checked

def box12112_28_gram617 : Tree 12 := .split 13 0x3210213032102130421032102130321021303210213032102130 3 6 (-26040566035374) box12112_28_gram618 box12112_28_gram627
theorem box12112_28_gram617_checked : box12112_28_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram617_run box12112_28_gram617_left_eq box12112_28_gram617_right_eq box12112_28_gram618_checked box12112_28_gram627_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
