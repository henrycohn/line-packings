module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1553_right.bind (run row27686Orientation.signs 15 0x32102130321054a121303210a17575a37541213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_20_gram1699_run0 : Option (Grid 12) := box27686_20_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1699_run0_eq : (box27686_20_gram1553_right.bind (run row27686Orientation.signs 15 0x32102130321054a121303210a17575a37541213032a7a27354a1a471a351)) = box27686_20_gram1699_run0 := by decide +kernel

private theorem box27686_20_gram1699_run : box27686_20_gram1553_right.bind (run row27686Orientation.signs 15 0x32102130321054a121303210a17575a37541213032a7a27354a1a471a351) = box27686_20_gram1699_run0 :=
  box27686_20_gram1699_run0_eq

private def box27686_20_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1699_run0 0 0 3 7 (88867093120948) false).map Grid.toRows)
private def box27686_20_gram1699_left : Option (Grid 12) := box27686_20_gram1699_leftRows.map Grid.ofRows
private theorem box27686_20_gram1699_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1699_run0 0 0 3 7 (88867093120948) false = box27686_20_gram1699_left := by decide +kernel

private def box27686_20_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1699_run0 0 0 3 7 (88867093120948) true).map Grid.toRows)
private def box27686_20_gram1699_right : Option (Grid 12) := box27686_20_gram1699_rightRows.map Grid.ofRows
private theorem box27686_20_gram1699_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1699_run0 0 0 3 7 (88867093120948) true = box27686_20_gram1699_right := by decide +kernel

private def box27686_20_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1699_left.bind (run row27686Orientation.signs 2 0xa03171a5))).map Grid.toRows)
private def box27686_20_gram1700_run0 : Option (Grid 12) := box27686_20_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1700_run0_eq : (box27686_20_gram1699_left.bind (run row27686Orientation.signs 2 0xa03171a5)) = box27686_20_gram1700_run0 := by decide +kernel

private theorem box27686_20_gram1700_run : box27686_20_gram1699_left.bind (run row27686Orientation.signs 2 0xa03171a5) = box27686_20_gram1700_run0 :=
  box27686_20_gram1700_run0_eq

private def box27686_20_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1700_run0 0 0 1 7 (-49163725752457) false).map Grid.toRows)
private def box27686_20_gram1700_left : Option (Grid 12) := box27686_20_gram1700_leftRows.map Grid.ofRows
private theorem box27686_20_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1700_run0 0 0 1 7 (-49163725752457) false = box27686_20_gram1700_left := by decide +kernel

private def box27686_20_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1700_run0 0 0 1 7 (-49163725752457) true).map Grid.toRows)
private def box27686_20_gram1700_right : Option (Grid 12) := box27686_20_gram1700_rightRows.map Grid.ofRows
private theorem box27686_20_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1700_run0 0 0 1 7 (-49163725752457) true = box27686_20_gram1700_right := by decide +kernel

private theorem box27686_20_gram1701_run : box27686_20_gram1700_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1700_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1700_left

private def box27686_20_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1700_left 0 0 1 10 (176489074959192) false).map Grid.toRows)
private def box27686_20_gram1701_left : Option (Grid 12) := box27686_20_gram1701_leftRows.map Grid.ofRows
private theorem box27686_20_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1700_left 0 0 1 10 (176489074959192) false = box27686_20_gram1701_left := by decide +kernel

private def box27686_20_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1700_left 0 0 1 10 (176489074959192) true).map Grid.toRows)
private def box27686_20_gram1701_right : Option (Grid 12) := box27686_20_gram1701_rightRows.map Grid.ofRows
private theorem box27686_20_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1700_left 0 0 1 10 (176489074959192) true = box27686_20_gram1701_right := by decide +kernel

private def box27686_20_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1701_left.bind (run row27686Orientation.signs 11 0x70a2a031213032a7a351327053717051507370a275a1))).map Grid.toRows)
private def box27686_20_gram1702_run0 : Option (Grid 12) := box27686_20_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1702_run0_eq : (box27686_20_gram1701_left.bind (run row27686Orientation.signs 11 0x70a2a031213032a7a351327053717051507370a275a1)) = box27686_20_gram1702_run0 := by decide +kernel

private theorem box27686_20_gram1702_run : box27686_20_gram1701_left.bind (run row27686Orientation.signs 11 0x70a2a031213032a7a351327053717051507370a275a1) = box27686_20_gram1702_run0 :=
  box27686_20_gram1702_run0_eq

private def box27686_20_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1702_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1702_left : Option (Grid 12) := box27686_20_gram1702_leftRows.map Grid.ofRows
private theorem box27686_20_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1702_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1702_left := by decide +kernel

private def box27686_20_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1702_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1702_right : Option (Grid 12) := box27686_20_gram1702_rightRows.map Grid.ofRows
private theorem box27686_20_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1702_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1702_right := by decide +kernel

private def box27686_20_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1702_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270))).map Grid.toRows)
private def box27686_20_gram1703_run0 : Option (Grid 12) := box27686_20_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1703_run0_eq : (box27686_20_gram1702_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270)) = box27686_20_gram1703_run0 := by decide +kernel

private theorem box27686_20_gram1703_run : box27686_20_gram1702_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270) = box27686_20_gram1703_run0 :=
  box27686_20_gram1703_run0_eq

def box27686_20_gram1703 : Tree 12 := .close 26 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a02130321032a721a7a273a072a37170313270
private theorem box27686_20_gram1703_checked : box27686_20_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1702_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1703_run (by decide +kernel)

private def box27686_20_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1702_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371))).map Grid.toRows)
private def box27686_20_gram1704_run0 : Option (Grid 12) := box27686_20_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1704_run0_eq : (box27686_20_gram1702_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371)) = box27686_20_gram1704_run0 := by decide +kernel

private theorem box27686_20_gram1704_run : box27686_20_gram1702_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371) = box27686_20_gram1704_run0 :=
  box27686_20_gram1704_run0_eq

def box27686_20_gram1704 : Tree 12 := .close 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371
private theorem box27686_20_gram1704_checked : box27686_20_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1702_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1704_run (by decide +kernel)

def box27686_20_gram1702 : Tree 12 := .split 11 0x70a2a031213032a7a351327053717051507370a275a1 3 7 (76987106416912) box27686_20_gram1703 box27686_20_gram1704
private theorem box27686_20_gram1702_checked : box27686_20_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1701_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1702_run box27686_20_gram1702_left_eq box27686_20_gram1702_right_eq box27686_20_gram1703_checked box27686_20_gram1704_checked

private def box27686_20_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1701_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1705_run0 : Option (Grid 12) := box27686_20_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1705_run0_eq : (box27686_20_gram1701_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1705_run0 := by decide +kernel

private theorem box27686_20_gram1705_run : box27686_20_gram1701_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1705_run0 :=
  box27686_20_gram1705_run0_eq

def box27686_20_gram1705 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1705_checked : box27686_20_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1701_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1705_run (by decide +kernel)

def box27686_20_gram1701 : Tree 12 := .split 0 0x0 1 10 (176489074959192) box27686_20_gram1702 box27686_20_gram1705
private theorem box27686_20_gram1701_checked : box27686_20_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1700_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1701_run box27686_20_gram1701_left_eq box27686_20_gram1701_right_eq box27686_20_gram1702_checked box27686_20_gram1705_checked

private def box27686_20_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1700_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_20_gram1706_run0 : Option (Grid 12) := box27686_20_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1706_run0_eq : (box27686_20_gram1700_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_20_gram1706_run0 := by decide +kernel

private theorem box27686_20_gram1706_run : box27686_20_gram1700_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_20_gram1706_run0 :=
  box27686_20_gram1706_run0_eq

def box27686_20_gram1706 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_20_gram1706_checked : box27686_20_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1700_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1706_run (by decide +kernel)

def box27686_20_gram1700 : Tree 12 := .split 2 0xa03171a5 1 7 (-49163725752457) box27686_20_gram1701 box27686_20_gram1706
private theorem box27686_20_gram1700_checked : box27686_20_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1699_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1700_run box27686_20_gram1700_left_eq box27686_20_gram1700_right_eq box27686_20_gram1701_checked box27686_20_gram1706_checked

private def box27686_20_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1699_right.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a75273a35153412130321032a775a354a1a3515341213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_20_gram1707_run0 : Option (Grid 12) := box27686_20_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1707_run0_eq : (box27686_20_gram1699_right.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a75273a35153412130321032a775a354a1a3515341213043a732a7a17575a3a273)) = box27686_20_gram1707_run0 := by decide +kernel

private def box27686_20_gram1707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1707_run0.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130))).map Grid.toRows)
private def box27686_20_gram1707_run32 : Option (Grid 12) := box27686_20_gram1707_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1707_run32_eq : (box27686_20_gram1707_run0.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130)) = box27686_20_gram1707_run32 := by decide +kernel

private def box27686_20_gram1707_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1707_run32.bind (run row27686Orientation.signs 17 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3))).map Grid.toRows)
private def box27686_20_gram1707_run64 : Option (Grid 12) := box27686_20_gram1707_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1707_run64_eq : (box27686_20_gram1707_run32.bind (run row27686Orientation.signs 17 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3)) = box27686_20_gram1707_run64 := by decide +kernel

private theorem box27686_20_gram1707_run : box27686_20_gram1699_right.bind (run row27686Orientation.signs 81 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a75273a35153412130321032a775a354a1a3515341213043a732a7a17575a3a273) = box27686_20_gram1707_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a75273a35153412130321032a775a354a1a3515341213043a732a7a17575a3a273 box27686_20_gram1707_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130 box27686_20_gram1707_run32_eq (box27686_20_gram1707_run64_eq))

private def box27686_20_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1707_run64 0 0 1 7 (-49362595753170) false).map Grid.toRows)
private def box27686_20_gram1707_left : Option (Grid 12) := box27686_20_gram1707_leftRows.map Grid.ofRows
private theorem box27686_20_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1707_run64 0 0 1 7 (-49362595753170) false = box27686_20_gram1707_left := by decide +kernel

private def box27686_20_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1707_run64 0 0 1 7 (-49362595753170) true).map Grid.toRows)
private def box27686_20_gram1707_right : Option (Grid 12) := box27686_20_gram1707_rightRows.map Grid.ofRows
private theorem box27686_20_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1707_run64 0 0 1 7 (-49362595753170) true = box27686_20_gram1707_right := by decide +kernel

private def box27686_20_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1707_left.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a7a2735271a35153212130321032a7a2735271a351532121303210))).map Grid.toRows)
private def box27686_20_gram1708_run0 : Option (Grid 12) := box27686_20_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1708_run0_eq : (box27686_20_gram1707_left.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a7a2735271a35153212130321032a7a2735271a351532121303210)) = box27686_20_gram1708_run0 := by decide +kernel

private theorem box27686_20_gram1708_run : box27686_20_gram1707_left.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a7a2735271a35153212130321032a7a2735271a351532121303210) = box27686_20_gram1708_run0 :=
  box27686_20_gram1708_run0_eq

def box27686_20_gram1708 : Tree 12 := .close 32 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a7a2735271a35153212130321032a7a2735271a351532121303210
private theorem box27686_20_gram1708_checked : box27686_20_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1707_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1708_run (by decide +kernel)

private def box27686_20_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1707_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_20_gram1709_run0 : Option (Grid 12) := box27686_20_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1709_run0_eq : (box27686_20_gram1707_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_20_gram1709_run0 := by decide +kernel

private theorem box27686_20_gram1709_run : box27686_20_gram1707_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_20_gram1709_run0 :=
  box27686_20_gram1709_run0_eq

def box27686_20_gram1709 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_20_gram1709_checked : box27686_20_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1707_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1709_run (by decide +kernel)

def box27686_20_gram1707 : Tree 12 := .split 81 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a75273a35153412130321032a775a354a1a3515341213043a732a7a17575a3a273 1 7 (-49362595753170) box27686_20_gram1708 box27686_20_gram1709
private theorem box27686_20_gram1707_checked : box27686_20_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1699_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1707_run box27686_20_gram1707_left_eq box27686_20_gram1707_right_eq box27686_20_gram1708_checked box27686_20_gram1709_checked

def box27686_20_gram1699 : Tree 12 := .split 15 0x32102130321054a121303210a17575a37541213032a7a27354a1a471a351 3 7 (88867093120948) box27686_20_gram1700 box27686_20_gram1707
theorem box27686_20_gram1699_checked : box27686_20_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1553_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1699_run box27686_20_gram1699_left_eq box27686_20_gram1699_right_eq box27686_20_gram1700_checked box27686_20_gram1707_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
