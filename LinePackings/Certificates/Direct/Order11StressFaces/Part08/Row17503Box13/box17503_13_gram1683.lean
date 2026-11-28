module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1682_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_13_gram1683_run0 : Option (Grid 11) := box17503_13_gram1683_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1683_run0_eq : (box17503_13_gram1682_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_13_gram1683_run0 := by decide +kernel

private theorem box17503_13_gram1683_run : box17503_13_gram1682_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_13_gram1683_run0 :=
  box17503_13_gram1683_run0_eq

private def box17503_13_gram1683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1683_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram1683_left : Option (Grid 11) := box17503_13_gram1683_leftRows.map Grid.ofRows
private theorem box17503_13_gram1683_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1683_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1683_left := by decide +kernel

private def box17503_13_gram1683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1683_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram1683_right : Option (Grid 11) := box17503_13_gram1683_rightRows.map Grid.ofRows
private theorem box17503_13_gram1683_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1683_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1683_right := by decide +kernel

private theorem box17503_13_gram1684_run : box17503_13_gram1683_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1683_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1683_left

private def box17503_13_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1683_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1684_left : Option (Grid 11) := box17503_13_gram1684_leftRows.map Grid.ofRows
private theorem box17503_13_gram1684_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1683_left 0 0 1 8 (128102879811978) false = box17503_13_gram1684_left := by decide +kernel

private def box17503_13_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1683_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1684_right : Option (Grid 11) := box17503_13_gram1684_rightRows.map Grid.ofRows
private theorem box17503_13_gram1684_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1683_left 0 0 1 8 (128102879811978) true = box17503_13_gram1684_right := by decide +kernel

private theorem box17503_13_gram1685_run : box17503_13_gram1684_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1684_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1684_left

private def box17503_13_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1684_left 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1685_left : Option (Grid 11) := box17503_13_gram1685_leftRows.map Grid.ofRows
private theorem box17503_13_gram1685_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1684_left 0 0 8 10 (-39324364909653) false = box17503_13_gram1685_left := by decide +kernel

private def box17503_13_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1684_left 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1685_right : Option (Grid 11) := box17503_13_gram1685_rightRows.map Grid.ofRows
private theorem box17503_13_gram1685_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1684_left 0 0 8 10 (-39324364909653) true = box17503_13_gram1685_right := by decide +kernel

private def box17503_13_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1685_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_13_gram1686_run0 : Option (Grid 11) := box17503_13_gram1686_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1686_run0_eq : (box17503_13_gram1685_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_13_gram1686_run0 := by decide +kernel

private theorem box17503_13_gram1686_run : box17503_13_gram1685_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_13_gram1686_run0 :=
  box17503_13_gram1686_run0_eq

def box17503_13_gram1686 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_13_gram1686_checked : box17503_13_gram1686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1685_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1686_run (by decide +kernel)

private def box17503_13_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1685_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_13_gram1687_run0 : Option (Grid 11) := box17503_13_gram1687_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1687_run0_eq : (box17503_13_gram1685_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_13_gram1687_run0 := by decide +kernel

private theorem box17503_13_gram1687_run : box17503_13_gram1685_right.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_13_gram1687_run0 :=
  box17503_13_gram1687_run0_eq

def box17503_13_gram1687 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_13_gram1687_checked : box17503_13_gram1687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1685_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1687_run (by decide +kernel)

def box17503_13_gram1685 : Tree 11 := .split 0 0x0 8 10 (-39324364909653) box17503_13_gram1686 box17503_13_gram1687
private theorem box17503_13_gram1685_checked : box17503_13_gram1685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1684_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1685_run box17503_13_gram1685_left_eq box17503_13_gram1685_right_eq box17503_13_gram1686_checked box17503_13_gram1687_checked

private def box17503_13_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1684_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031))).map Grid.toRows)
private def box17503_13_gram1688_run0 : Option (Grid 11) := box17503_13_gram1688_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1688_run0_eq : (box17503_13_gram1684_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031)) = box17503_13_gram1688_run0 := by decide +kernel

private theorem box17503_13_gram1688_run : box17503_13_gram1684_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031) = box17503_13_gram1688_run0 :=
  box17503_13_gram1688_run0_eq

private def box17503_13_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1688_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1688_left : Option (Grid 11) := box17503_13_gram1688_leftRows.map Grid.ofRows
private theorem box17503_13_gram1688_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1688_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1688_left := by decide +kernel

private def box17503_13_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1688_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1688_right : Option (Grid 11) := box17503_13_gram1688_rightRows.map Grid.ofRows
private theorem box17503_13_gram1688_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1688_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1688_right := by decide +kernel

private def box17503_13_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1688_left.bind (run row17503Orientation.signs 3 0x51a887a3a381))).map Grid.toRows)
private def box17503_13_gram1689_run0 : Option (Grid 11) := box17503_13_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1689_run0_eq : (box17503_13_gram1688_left.bind (run row17503Orientation.signs 3 0x51a887a3a381)) = box17503_13_gram1689_run0 := by decide +kernel

private theorem box17503_13_gram1689_run : box17503_13_gram1688_left.bind (run row17503Orientation.signs 3 0x51a887a3a381) = box17503_13_gram1689_run0 :=
  box17503_13_gram1689_run0_eq

private def box17503_13_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1689_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1689_left : Option (Grid 11) := box17503_13_gram1689_leftRows.map Grid.ofRows
private theorem box17503_13_gram1689_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1689_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1689_left := by decide +kernel

private def box17503_13_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1689_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1689_right : Option (Grid 11) := box17503_13_gram1689_rightRows.map Grid.ofRows
private theorem box17503_13_gram1689_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1689_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1689_right := by decide +kernel

private def box17503_13_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1689_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a051a8a08791847183817387a175a184a140a1a081a251))).map Grid.toRows)
private def box17503_13_gram1690_run0 : Option (Grid 11) := box17503_13_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1690_run0_eq : (box17503_13_gram1689_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a051a8a08791847183817387a175a184a140a1a081a251)) = box17503_13_gram1690_run0 := by decide +kernel

private def box17503_13_gram1690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1690_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a051a8a0879184))).map Grid.toRows)
private def box17503_13_gram1690_run8 : Option (Grid 11) := box17503_13_gram1690_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1690_run8_eq : (box17503_13_gram1690_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381537184a082a051a8a0879184)) = box17503_13_gram1690_run8 := by decide +kernel

private def box17503_13_gram1690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1690_run8.bind (run row17503Orientation.signs 7 0x927692857285954375a154a19781))).map Grid.toRows)
private def box17503_13_gram1690_run16 : Option (Grid 11) := box17503_13_gram1690_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1690_run16_eq : (box17503_13_gram1690_run8.bind (run row17503Orientation.signs 7 0x927692857285954375a154a19781)) = box17503_13_gram1690_run16 := by decide +kernel

private theorem box17503_13_gram1690_run : box17503_13_gram1689_left.bind (run row17503Orientation.signs 23 0x927692857285954375a154a1978193814381537184a082a051a8a08791847183817387a175a184a140a1a081a251) = box17503_13_gram1690_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927692857285954375a154a1978193814381537184a082a051a8a08791847183817387a175a184a140a1a081a251 box17503_13_gram1690_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927692857285954375a154a1978193814381537184a082a051a8a0879184 box17503_13_gram1690_run8_eq (box17503_13_gram1690_run16_eq))

def box17503_13_gram1690 : Tree 11 := .close 23 0x927692857285954375a154a1978193814381537184a082a051a8a08791847183817387a175a184a140a1a081a251
private theorem box17503_13_gram1690_checked : box17503_13_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1689_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1690_run (by decide +kernel)

private def box17503_13_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1689_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a184a082a087a384a140a1a381a251a041))).map Grid.toRows)
private def box17503_13_gram1691_run0 : Option (Grid 11) := box17503_13_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1691_run0_eq : (box17503_13_gram1689_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a184a082a087a384a140a1a381a251a041)) = box17503_13_gram1691_run0 := by decide +kernel

private def box17503_13_gram1691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1691_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a1))).map Grid.toRows)
private def box17503_13_gram1691_run8 : Option (Grid 11) := box17503_13_gram1691_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1691_run8_eq : (box17503_13_gram1691_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a1)) = box17503_13_gram1691_run8 := by decide +kernel

private def box17503_13_gram1691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1691_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781))).map Grid.toRows)
private def box17503_13_gram1691_run16 : Option (Grid 11) := box17503_13_gram1691_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1691_run16_eq : (box17503_13_gram1691_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a9819781)) = box17503_13_gram1691_run16 := by decide +kernel

private def box17503_13_gram1691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1691_run16.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_13_gram1691_run24 : Option (Grid 11) := box17503_13_gram1691_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1691_run24_eq : (box17503_13_gram1691_run16.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_13_gram1691_run24 := by decide +kernel

private theorem box17503_13_gram1691_run : box17503_13_gram1689_right.bind (run row17503Orientation.signs 26 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a184a082a087a384a140a1a381a251a041) = box17503_13_gram1691_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a184a082a087a384a140a1a381a251a041 box17503_13_gram1691_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a1 box17503_13_gram1691_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321021a99276a28572859184a9819781 box17503_13_gram1691_run16_eq (box17503_13_gram1691_run24_eq)))

def box17503_13_gram1691 : Tree 11 := .close 26 0x93212130321021a99276a28572859184a9819781938184a082a075a8a087a285918487a184a082a087a384a140a1a381a251a041
private theorem box17503_13_gram1691_checked : box17503_13_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1689_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1691_run (by decide +kernel)

def box17503_13_gram1689 : Tree 11 := .split 3 0x51a887a3a381 1 10 (113591201807175) box17503_13_gram1690 box17503_13_gram1691
private theorem box17503_13_gram1689_checked : box17503_13_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1688_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1689_run box17503_13_gram1689_left_eq box17503_13_gram1689_right_eq box17503_13_gram1690_checked box17503_13_gram1691_checked

private def box17503_13_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1688_right.bind (run row17503Orientation.signs 4 0x51a887a3a381a081))).map Grid.toRows)
private def box17503_13_gram1692_run0 : Option (Grid 11) := box17503_13_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1692_run0_eq : (box17503_13_gram1688_right.bind (run row17503Orientation.signs 4 0x51a887a3a381a081)) = box17503_13_gram1692_run0 := by decide +kernel

private theorem box17503_13_gram1692_run : box17503_13_gram1688_right.bind (run row17503Orientation.signs 4 0x51a887a3a381a081) = box17503_13_gram1692_run0 :=
  box17503_13_gram1692_run0_eq

private def box17503_13_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1692_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1692_left : Option (Grid 11) := box17503_13_gram1692_leftRows.map Grid.ofRows
private theorem box17503_13_gram1692_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1692_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1692_left := by decide +kernel

private def box17503_13_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1692_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1692_right : Option (Grid 11) := box17503_13_gram1692_rightRows.map Grid.ofRows
private theorem box17503_13_gram1692_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1692_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1692_right := by decide +kernel

private def box17503_13_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1692_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_13_gram1693_run0 : Option (Grid 11) := box17503_13_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1693_run0_eq : (box17503_13_gram1692_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_13_gram1693_run0 := by decide +kernel

private theorem box17503_13_gram1693_run : box17503_13_gram1692_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_13_gram1693_run0 :=
  box17503_13_gram1693_run0_eq

def box17503_13_gram1693 : Tree 11 := .close 2 0x817387a1
private theorem box17503_13_gram1693_checked : box17503_13_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1692_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1693_run (by decide +kernel)

private def box17503_13_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1692_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a075a8a0879184718387a184a140a1a251))).map Grid.toRows)
private def box17503_13_gram1694_run0 : Option (Grid 11) := box17503_13_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1694_run0_eq : (box17503_13_gram1692_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a075a8a0879184718387a184a140a1a251)) = box17503_13_gram1694_run0 := by decide +kernel

private def box17503_13_gram1694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1694_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a0))).map Grid.toRows)
private def box17503_13_gram1694_run8 : Option (Grid 11) := box17503_13_gram1694_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1694_run8_eq : (box17503_13_gram1694_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a0)) = box17503_13_gram1694_run8 := by decide +kernel

private def box17503_13_gram1694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1694_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184))).map Grid.toRows)
private def box17503_13_gram1694_run16 : Option (Grid 11) := box17503_13_gram1694_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1694_run16_eq : (box17503_13_gram1694_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184)) = box17503_13_gram1694_run16 := by decide +kernel

private theorem box17503_13_gram1694_run : box17503_13_gram1692_right.bind (run row17503Orientation.signs 24 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a075a8a0879184718387a184a140a1a251) = box17503_13_gram1694_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a075a8a0879184718387a184a140a1a251 box17503_13_gram1694_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a0 box17503_13_gram1694_run8_eq (box17503_13_gram1694_run16_eq))

def box17503_13_gram1694 : Tree 11 := .close 24 0x93212130321021a99276a28572859184a97474a1978174819381873184a082a075a8a0879184718387a184a140a1a251
private theorem box17503_13_gram1694_checked : box17503_13_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1692_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1694_run (by decide +kernel)

def box17503_13_gram1692 : Tree 11 := .split 4 0x51a887a3a381a081 1 10 (113591201807175) box17503_13_gram1693 box17503_13_gram1694
private theorem box17503_13_gram1692_checked : box17503_13_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1688_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1692_run box17503_13_gram1692_left_eq box17503_13_gram1692_right_eq box17503_13_gram1693_checked box17503_13_gram1694_checked

def box17503_13_gram1688 : Tree 11 := .split 5 0x518353a8a381a0818031 8 10 (-39324364909653) box17503_13_gram1689 box17503_13_gram1692
private theorem box17503_13_gram1688_checked : box17503_13_gram1688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1684_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1688_run box17503_13_gram1688_left_eq box17503_13_gram1688_right_eq box17503_13_gram1689_checked box17503_13_gram1692_checked

def box17503_13_gram1684 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1685 box17503_13_gram1688
private theorem box17503_13_gram1684_checked : box17503_13_gram1684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1683_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1684_run box17503_13_gram1684_left_eq box17503_13_gram1684_right_eq box17503_13_gram1685_checked box17503_13_gram1688_checked

private def box17503_13_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1683_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_13_gram1695_run0 : Option (Grid 11) := box17503_13_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1695_run0_eq : (box17503_13_gram1683_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_13_gram1695_run0 := by decide +kernel

private theorem box17503_13_gram1695_run : box17503_13_gram1683_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_13_gram1695_run0 :=
  box17503_13_gram1695_run0_eq

private def box17503_13_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1695_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1695_left : Option (Grid 11) := box17503_13_gram1695_leftRows.map Grid.ofRows
private theorem box17503_13_gram1695_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1695_run0 0 0 1 8 (128102879811978) false = box17503_13_gram1695_left := by decide +kernel

private def box17503_13_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1695_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1695_right : Option (Grid 11) := box17503_13_gram1695_rightRows.map Grid.ofRows
private theorem box17503_13_gram1695_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1695_run0 0 0 1 8 (128102879811978) true = box17503_13_gram1695_right := by decide +kernel

private def box17503_13_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1695_left.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403151804310518343814081904184a053a850a840a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1696_run0 : Option (Grid 11) := box17503_13_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1696_run0_eq : (box17503_13_gram1695_left.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403151804310518343814081904184a053a850a840a1a381a0818031)) = box17503_13_gram1696_run0 := by decide +kernel

private def box17503_13_gram1696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1696_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403151804310518343814081))).map Grid.toRows)
private def box17503_13_gram1696_run8 : Option (Grid 11) := box17503_13_gram1696_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1696_run8_eq : (box17503_13_gram1696_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403151804310518343814081)) = box17503_13_gram1696_run8 := by decide +kernel

private def box17503_13_gram1696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1696_run8.bind (run row17503Orientation.signs 4 0x4031431043814031))).map Grid.toRows)
private def box17503_13_gram1696_run16 : Option (Grid 11) := box17503_13_gram1696_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1696_run16_eq : (box17503_13_gram1696_run8.bind (run row17503Orientation.signs 4 0x4031431043814031)) = box17503_13_gram1696_run16 := by decide +kernel

private theorem box17503_13_gram1696_run : box17503_13_gram1695_left.bind (run row17503Orientation.signs 20 0x403143104381403184a04310403151804310518343814081904184a053a850a840a1a381a0818031) = box17503_13_gram1696_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x403143104381403184a04310403151804310518343814081904184a053a850a840a1a381a0818031 box17503_13_gram1696_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x403143104381403184a04310403151804310518343814081 box17503_13_gram1696_run8_eq (box17503_13_gram1696_run16_eq))

private def box17503_13_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1696_run16 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1696_left : Option (Grid 11) := box17503_13_gram1696_leftRows.map Grid.ofRows
private theorem box17503_13_gram1696_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1696_run16 0 0 1 10 (138346814106349) false = box17503_13_gram1696_left := by decide +kernel

private def box17503_13_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1696_run16 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1696_right : Option (Grid 11) := box17503_13_gram1696_rightRows.map Grid.ofRows
private theorem box17503_13_gram1696_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1696_run16 0 0 1 10 (138346814106349) true = box17503_13_gram1696_right := by decide +kernel

private def box17503_13_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1696_left.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a021a0431051a84381a081403184a04310))).map Grid.toRows)
private def box17503_13_gram1697_run0 : Option (Grid 11) := box17503_13_gram1697_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run0_eq : (box17503_13_gram1696_left.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a021a0431051a84381a081403184a04310)) = box17503_13_gram1697_run0 := by decide +kernel

private def box17503_13_gram1697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1697_run0.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a0))).map Grid.toRows)
private def box17503_13_gram1697_run8 : Option (Grid 11) := box17503_13_gram1697_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run8_eq : (box17503_13_gram1697_run0.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a0)) = box17503_13_gram1697_run8 := by decide +kernel

private def box17503_13_gram1697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1697_run8.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341))).map Grid.toRows)
private def box17503_13_gram1697_run16 : Option (Grid 11) := box17503_13_gram1697_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run16_eq : (box17503_13_gram1697_run8.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341)) = box17503_13_gram1697_run16 := by decide +kernel

private def box17503_13_gram1697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1697_run16.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a3414031))).map Grid.toRows)
private def box17503_13_gram1697_run24 : Option (Grid 11) := box17503_13_gram1697_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run24_eq : (box17503_13_gram1697_run16.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a032a02130a285918493814381a3414031)) = box17503_13_gram1697_run24 := by decide +kernel

private def box17503_13_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1697_run24.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a0))).map Grid.toRows)
private def box17503_13_gram1697_run32 : Option (Grid 11) := box17503_13_gram1697_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run32_eq : (box17503_13_gram1697_run24.bind (run row17503Orientation.signs 8 0x8490841040989084906260329231403184a0)) = box17503_13_gram1697_run32 := by decide +kernel

private def box17503_13_gram1697_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1697_run32.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_13_gram1697_run40 : Option (Grid 11) := box17503_13_gram1697_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1697_run40_eq : (box17503_13_gram1697_run32.bind (run row17503Orientation.signs 1 0x8490)) = box17503_13_gram1697_run40 := by decide +kernel

private theorem box17503_13_gram1697_run : box17503_13_gram1696_left.bind (run row17503Orientation.signs 41 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a021a0431051a84381a081403184a04310) = box17503_13_gram1697_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a021a0431051a84381a081403184a04310 box17503_13_gram1697_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a0 box17503_13_gram1697_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341 box17503_13_gram1697_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8490841040989084906260329231403184a032a02130a285918493814381a3414031 box17503_13_gram1697_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8490841040989084906260329231403184a0 box17503_13_gram1697_run32_eq (box17503_13_gram1697_run40_eq)))))

def box17503_13_gram1697 : Tree 11 := .close 41 0x8490841040989084906260329231403184a032a02130a285918493814381a341403184a082a032a04310a28591844381a341403184a082a043104381a251403184a021a0431051a84381a081403184a04310
private theorem box17503_13_gram1697_checked : box17503_13_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1696_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1697_run (by decide +kernel)

private def box17503_13_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1696_right.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184438184a082a021a0a250a31050a8a041))).map Grid.toRows)
private def box17503_13_gram1698_run0 : Option (Grid 11) := box17503_13_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1698_run0_eq : (box17503_13_gram1696_right.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184438184a082a021a0a250a31050a8a041)) = box17503_13_gram1698_run0 := by decide +kernel

private def box17503_13_gram1698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1698_run0.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184))).map Grid.toRows)
private def box17503_13_gram1698_run8 : Option (Grid 11) := box17503_13_gram1698_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1698_run8_eq : (box17503_13_gram1698_run0.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184)) = box17503_13_gram1698_run8 := by decide +kernel

private def box17503_13_gram1698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1698_run8.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a285))).map Grid.toRows)
private def box17503_13_gram1698_run16 : Option (Grid 11) := box17503_13_gram1698_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1698_run16_eq : (box17503_13_gram1698_run8.bind (run row17503Orientation.signs 8 0x8094906260323240431042989231403184a082a042a032a021304310a285)) = box17503_13_gram1698_run16 := by decide +kernel

private def box17503_13_gram1698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1698_run16.bind (run row17503Orientation.signs 7 0x8094906260323240431042989231))).map Grid.toRows)
private def box17503_13_gram1698_run24 : Option (Grid 11) := box17503_13_gram1698_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1698_run24_eq : (box17503_13_gram1698_run16.bind (run row17503Orientation.signs 7 0x8094906260323240431042989231)) = box17503_13_gram1698_run24 := by decide +kernel

private theorem box17503_13_gram1698_run : box17503_13_gram1696_right.bind (run row17503Orientation.signs 31 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184438184a082a021a0a250a31050a8a041) = box17503_13_gram1698_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184438184a082a021a0a250a31050a8a041 box17503_13_gram1698_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184 box17503_13_gram1698_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094906260323240431042989231403184a082a042a032a021304310a285 box17503_13_gram1698_run16_eq (box17503_13_gram1698_run24_eq)))

def box17503_13_gram1698 : Tree 11 := .close 31 0x8094906260323240431042989231403184a082a042a032a021304310a2859381a341403182a032a04310a2859184438184a082a021a0a250a31050a8a041
private theorem box17503_13_gram1698_checked : box17503_13_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1696_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1698_run (by decide +kernel)

def box17503_13_gram1696 : Tree 11 := .split 20 0x403143104381403184a04310403151804310518343814081904184a053a850a840a1a381a0818031 1 10 (138346814106349) box17503_13_gram1697 box17503_13_gram1698
private theorem box17503_13_gram1696_checked : box17503_13_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1695_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1696_run box17503_13_gram1696_left_eq box17503_13_gram1696_right_eq box17503_13_gram1697_checked box17503_13_gram1698_checked

private def box17503_13_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1695_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram1699_run0 : Option (Grid 11) := box17503_13_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1699_run0_eq : (box17503_13_gram1695_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram1699_run0 := by decide +kernel

private theorem box17503_13_gram1699_run : box17503_13_gram1695_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram1699_run0 :=
  box17503_13_gram1699_run0_eq

private def box17503_13_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1699_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1699_left : Option (Grid 11) := box17503_13_gram1699_leftRows.map Grid.ofRows
private theorem box17503_13_gram1699_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1699_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1699_left := by decide +kernel

private def box17503_13_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1699_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1699_right : Option (Grid 11) := box17503_13_gram1699_rightRows.map Grid.ofRows
private theorem box17503_13_gram1699_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1699_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1699_right := by decide +kernel

private def box17503_13_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1699_left.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_13_gram1700_run0 : Option (Grid 11) := box17503_13_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1700_run0_eq : (box17503_13_gram1699_left.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_13_gram1700_run0 := by decide +kernel

private theorem box17503_13_gram1700_run : box17503_13_gram1699_left.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_13_gram1700_run0 :=
  box17503_13_gram1700_run0_eq

private def box17503_13_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1700_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1700_left : Option (Grid 11) := box17503_13_gram1700_leftRows.map Grid.ofRows
private theorem box17503_13_gram1700_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1700_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1700_left := by decide +kernel

private def box17503_13_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1700_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1700_right : Option (Grid 11) := box17503_13_gram1700_rightRows.map Grid.ofRows
private theorem box17503_13_gram1700_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1700_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1700_right := by decide +kernel

private def box17503_13_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1700_left.bind (run row17503Orientation.signs 8 0x32a84298a28592a182a042a021a0a28582a0a28582a0a28582a0a981a25151a8918484a0))).map Grid.toRows)
private def box17503_13_gram1701_run0 : Option (Grid 11) := box17503_13_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1701_run0_eq : (box17503_13_gram1700_left.bind (run row17503Orientation.signs 8 0x32a84298a28592a182a042a021a0a28582a0a28582a0a28582a0a981a25151a8918484a0)) = box17503_13_gram1701_run0 := by decide +kernel

private def box17503_13_gram1701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1701_run0.bind (run row17503Orientation.signs 8 0x32a84298a28592a182a042a021a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1701_run8 : Option (Grid 11) := box17503_13_gram1701_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1701_run8_eq : (box17503_13_gram1701_run0.bind (run row17503Orientation.signs 8 0x32a84298a28592a182a042a021a0a28582a0a285)) = box17503_13_gram1701_run8 := by decide +kernel

private def box17503_13_gram1701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1701_run8.bind (run row17503Orientation.signs 2 0x32a84298))).map Grid.toRows)
private def box17503_13_gram1701_run16 : Option (Grid 11) := box17503_13_gram1701_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1701_run16_eq : (box17503_13_gram1701_run8.bind (run row17503Orientation.signs 2 0x32a84298)) = box17503_13_gram1701_run16 := by decide +kernel

private theorem box17503_13_gram1701_run : box17503_13_gram1700_left.bind (run row17503Orientation.signs 18 0x32a84298a28592a182a042a021a0a28582a0a28582a0a28582a0a981a25151a8918484a0) = box17503_13_gram1701_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x32a84298a28592a182a042a021a0a28582a0a28582a0a28582a0a981a25151a8918484a0 box17503_13_gram1701_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x32a84298a28592a182a042a021a0a28582a0a285 box17503_13_gram1701_run8_eq (box17503_13_gram1701_run16_eq))

private def box17503_13_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1701_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1701_left : Option (Grid 11) := box17503_13_gram1701_leftRows.map Grid.ofRows
private theorem box17503_13_gram1701_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1701_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1701_left := by decide +kernel

private def box17503_13_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1701_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1701_right : Option (Grid 11) := box17503_13_gram1701_rightRows.map Grid.ofRows
private theorem box17503_13_gram1701_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1701_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1701_right := by decide +kernel

private def box17503_13_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1701_left.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a021a0918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_13_gram1702_run0 : Option (Grid 11) := box17503_13_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1702_run0_eq : (box17503_13_gram1701_left.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a021a0918487a384a1a381a08140818031)) = box17503_13_gram1702_run0 := by decide +kernel

private def box17503_13_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1702_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a0))).map Grid.toRows)
private def box17503_13_gram1702_run8 : Option (Grid 11) := box17503_13_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1702_run8_eq : (box17503_13_gram1702_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a0)) = box17503_13_gram1702_run8 := by decide +kernel

private def box17503_13_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1702_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1))).map Grid.toRows)
private def box17503_13_gram1702_run16 : Option (Grid 11) := box17503_13_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1702_run16_eq : (box17503_13_gram1702_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28572a421a44293924374a1)) = box17503_13_gram1702_run16 := by decide +kernel

private def box17503_13_gram1702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1702_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_13_gram1702_run24 : Option (Grid 11) := box17503_13_gram1702_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1702_run24_eq : (box17503_13_gram1702_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_13_gram1702_run24 := by decide +kernel

private theorem box17503_13_gram1702_run : box17503_13_gram1701_left.bind (run row17503Orientation.signs 25 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a021a0918487a384a1a381a08140818031) = box17503_13_gram1702_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a021a0918487a384a1a381a08140818031 box17503_13_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a0 box17503_13_gram1702_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28572a421a44293924374a1 box17503_13_gram1702_run16_eq (box17503_13_gram1702_run24_eq)))

def box17503_13_gram1702 : Tree 11 := .close 25 0x21a772969276a28572a421a44293924374a1978174819381438184a082a042a032a021a0918487a384a1a381a08140818031
private theorem box17503_13_gram1702_checked : box17503_13_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1701_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1702_run (by decide +kernel)

private def box17503_13_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1701_right.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1a38193814381a0814081803182a021a0))).map Grid.toRows)
private def box17503_13_gram1703_run0 : Option (Grid 11) := box17503_13_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1703_run0_eq : (box17503_13_gram1701_right.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1a38193814381a0814081803182a021a0)) = box17503_13_gram1703_run0 := by decide +kernel

private def box17503_13_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1703_run0.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1))).map Grid.toRows)
private def box17503_13_gram1703_run8 : Option (Grid 11) := box17503_13_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1703_run8_eq : (box17503_13_gram1703_run0.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1)) = box17503_13_gram1703_run8 := by decide +kernel

private def box17503_13_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1703_run8.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a0))).map Grid.toRows)
private def box17503_13_gram1703_run16 : Option (Grid 11) := box17503_13_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1703_run16_eq : (box17503_13_gram1703_run8.bind (run row17503Orientation.signs 8 0x80949052408184a092859543958254a193814381408184a082a0)) = box17503_13_gram1703_run16 := by decide +kernel

private def box17503_13_gram1703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1703_run16.bind (run row17503Orientation.signs 5 0x80949052408184a09285))).map Grid.toRows)
private def box17503_13_gram1703_run24 : Option (Grid 11) := box17503_13_gram1703_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1703_run24_eq : (box17503_13_gram1703_run16.bind (run row17503Orientation.signs 5 0x80949052408184a09285)) = box17503_13_gram1703_run24 := by decide +kernel

private theorem box17503_13_gram1703_run : box17503_13_gram1701_right.bind (run row17503Orientation.signs 29 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1a38193814381a0814081803182a021a0) = box17503_13_gram1703_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1a38193814381a0814081803182a021a0 box17503_13_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1 box17503_13_gram1703_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x80949052408184a092859543958254a193814381408184a082a0 box17503_13_gram1703_run16_eq (box17503_13_gram1703_run24_eq)))

def box17503_13_gram1703 : Tree 11 := .close 29 0x80949052408184a092859543958254a193814381408184a082a053a851a850a8a2859184924384a142a1a38193814381a0814081803182a021a0
private theorem box17503_13_gram1703_checked : box17503_13_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1701_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1703_run (by decide +kernel)

def box17503_13_gram1701 : Tree 11 := .split 18 0x32a84298a28592a182a042a021a0a28582a0a28582a0a28582a0a981a25151a8918484a0 1 8 (140125040652363) box17503_13_gram1702 box17503_13_gram1703
private theorem box17503_13_gram1701_checked : box17503_13_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1700_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1701_run box17503_13_gram1701_left_eq box17503_13_gram1701_right_eq box17503_13_gram1702_checked box17503_13_gram1703_checked

private def box17503_13_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1700_right.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381a25184a051a8918440a1a381a08184a0))).map Grid.toRows)
private def box17503_13_gram1704_run0 : Option (Grid 11) := box17503_13_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1704_run0_eq : (box17503_13_gram1700_right.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381a25184a051a8918440a1a381a08184a0)) = box17503_13_gram1704_run0 := by decide +kernel

private def box17503_13_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1704_run0.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381))).map Grid.toRows)
private def box17503_13_gram1704_run8 : Option (Grid 11) := box17503_13_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1704_run8_eq : (box17503_13_gram1704_run0.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381)) = box17503_13_gram1704_run8 := by decide +kernel

private def box17503_13_gram1704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1704_run8.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8))).map Grid.toRows)
private def box17503_13_gram1704_run16 : Option (Grid 11) := box17503_13_gram1704_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1704_run16_eq : (box17503_13_gram1704_run8.bind (run row17503Orientation.signs 8 0x4298a28582a0a285923182a0213032a8)) = box17503_13_gram1704_run16 := by decide +kernel

private theorem box17503_13_gram1704_run : box17503_13_gram1700_right.bind (run row17503Orientation.signs 24 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381a25184a051a8918440a1a381a08184a0) = box17503_13_gram1704_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381a25184a051a8918440a1a381a08184a0 box17503_13_gram1704_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381 box17503_13_gram1704_run8_eq (box17503_13_gram1704_run16_eq))

private def box17503_13_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1704_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1704_left : Option (Grid 11) := box17503_13_gram1704_leftRows.map Grid.ofRows
private theorem box17503_13_gram1704_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1704_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1704_left := by decide +kernel

private def box17503_13_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1704_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1704_right : Option (Grid 11) := box17503_13_gram1704_rightRows.map Grid.ofRows
private theorem box17503_13_gram1704_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1704_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1704_right := by decide +kernel

private def box17503_13_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1704_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0a285918484a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_13_gram1705_run0 : Option (Grid 11) := box17503_13_gram1705_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1705_run0_eq : (box17503_13_gram1704_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0a285918484a1a3819381a081803182a0)) = box17503_13_gram1705_run0 := by decide +kernel

private def box17503_13_gram1705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1705_run0.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0))).map Grid.toRows)
private def box17503_13_gram1705_run8 : Option (Grid 11) := box17503_13_gram1705_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1705_run8_eq : (box17503_13_gram1705_run0.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0)) = box17503_13_gram1705_run8 := by decide +kernel

private def box17503_13_gram1705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1705_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1705_run16 : Option (Grid 11) := box17503_13_gram1705_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1705_run16_eq : (box17503_13_gram1705_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1705_run16 := by decide +kernel

private theorem box17503_13_gram1705_run : box17503_13_gram1704_left.bind (run row17503Orientation.signs 17 0x80949062603290814081923184a032a021a0a285918484a1a3819381a081803182a0) = box17503_13_gram1705_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80949062603290814081923184a032a021a0a285918484a1a3819381a081803182a0 box17503_13_gram1705_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80949062603290814081923184a032a021a0 box17503_13_gram1705_run8_eq (box17503_13_gram1705_run16_eq))

def box17503_13_gram1705 : Tree 11 := .close 17 0x80949062603290814081923184a032a021a0a285918484a1a3819381a081803182a0
private theorem box17503_13_gram1705_checked : box17503_13_gram1705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1704_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1705_run (by decide +kernel)

private def box17503_13_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1704_right.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392439381438184a042a032404298a285924384a14381a0814081803182a042a0))).map Grid.toRows)
private def box17503_13_gram1706_run0 : Option (Grid 11) := box17503_13_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1706_run0_eq : (box17503_13_gram1704_right.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392439381438184a042a032404298a285924384a14381a0814081803182a042a0)) = box17503_13_gram1706_run0 := by decide +kernel

private def box17503_13_gram1706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1706_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392439381438184a042a032404298a285))).map Grid.toRows)
private def box17503_13_gram1706_run8 : Option (Grid 11) := box17503_13_gram1706_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1706_run8_eq : (box17503_13_gram1706_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a4429392439381438184a042a032404298a285)) = box17503_13_gram1706_run8 := by decide +kernel

private def box17503_13_gram1706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1706_run8.bind (run row17503Orientation.signs 6 0x809490626032321021a44293))).map Grid.toRows)
private def box17503_13_gram1706_run16 : Option (Grid 11) := box17503_13_gram1706_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1706_run16_eq : (box17503_13_gram1706_run8.bind (run row17503Orientation.signs 6 0x809490626032321021a44293)) = box17503_13_gram1706_run16 := by decide +kernel

private theorem box17503_13_gram1706_run : box17503_13_gram1704_right.bind (run row17503Orientation.signs 22 0x809490626032321021a4429392439381438184a042a032404298a285924384a14381a0814081803182a042a0) = box17503_13_gram1706_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490626032321021a4429392439381438184a042a032404298a285924384a14381a0814081803182a042a0 box17503_13_gram1706_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490626032321021a4429392439381438184a042a032404298a285 box17503_13_gram1706_run8_eq (box17503_13_gram1706_run16_eq))

def box17503_13_gram1706 : Tree 11 := .close 22 0x809490626032321021a4429392439381438184a042a032404298a285924384a14381a0814081803182a042a0
private theorem box17503_13_gram1706_checked : box17503_13_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1704_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1706_run (by decide +kernel)

def box17503_13_gram1704 : Tree 11 := .split 24 0x4298a28582a0a285923182a0213032a8a28582a0a28582a0a28582a091849381a25184a051a8918440a1a381a08184a0 1 8 (140125040652363) box17503_13_gram1705 box17503_13_gram1706
private theorem box17503_13_gram1704_checked : box17503_13_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1700_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1704_run box17503_13_gram1704_left_eq box17503_13_gram1704_right_eq box17503_13_gram1705_checked box17503_13_gram1706_checked

def box17503_13_gram1700 : Tree 11 := .split 2 0x40a1a081 8 10 (-39324364909653) box17503_13_gram1701 box17503_13_gram1704
private theorem box17503_13_gram1700_checked : box17503_13_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1699_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1700_run box17503_13_gram1700_left_eq box17503_13_gram1700_right_eq box17503_13_gram1701_checked box17503_13_gram1704_checked

private def box17503_13_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1699_right.bind (run row17503Orientation.signs 3 0x51a484a1a041))).map Grid.toRows)
private def box17503_13_gram1707_run0 : Option (Grid 11) := box17503_13_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1707_run0_eq : (box17503_13_gram1699_right.bind (run row17503Orientation.signs 3 0x51a484a1a041)) = box17503_13_gram1707_run0 := by decide +kernel

private theorem box17503_13_gram1707_run : box17503_13_gram1699_right.bind (run row17503Orientation.signs 3 0x51a484a1a041) = box17503_13_gram1707_run0 :=
  box17503_13_gram1707_run0_eq

private def box17503_13_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1707_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1707_left : Option (Grid 11) := box17503_13_gram1707_leftRows.map Grid.ofRows
private theorem box17503_13_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1707_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1707_left := by decide +kernel

private def box17503_13_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1707_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1707_right : Option (Grid 11) := box17503_13_gram1707_rightRows.map Grid.ofRows
private theorem box17503_13_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1707_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1707_right := by decide +kernel

private def box17503_13_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1707_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram1708_run0 : Option (Grid 11) := box17503_13_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1708_run0_eq : (box17503_13_gram1707_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram1708_run0 := by decide +kernel

private def box17503_13_gram1708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1708_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1708_run8 : Option (Grid 11) := box17503_13_gram1708_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1708_run8_eq : (box17503_13_gram1708_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram1708_run8 := by decide +kernel

private theorem box17503_13_gram1708_run : box17503_13_gram1707_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_13_gram1708_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 box17503_13_gram1708_run0_eq (box17503_13_gram1708_run8_eq)

private def box17503_13_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1708_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1708_left : Option (Grid 11) := box17503_13_gram1708_leftRows.map Grid.ofRows
private theorem box17503_13_gram1708_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1708_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1708_left := by decide +kernel

private def box17503_13_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1708_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1708_right : Option (Grid 11) := box17503_13_gram1708_rightRows.map Grid.ofRows
private theorem box17503_13_gram1708_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1708_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1708_right := by decide +kernel

private def box17503_13_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1708_left.bind (run row17503Orientation.signs 8 0x43929342923142a021a032404298a285918492a1a98193814381408184a082a042a0918484a1a08140818031))).map Grid.toRows)
private def box17503_13_gram1709_run0 : Option (Grid 11) := box17503_13_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1709_run0_eq : (box17503_13_gram1708_left.bind (run row17503Orientation.signs 8 0x43929342923142a021a032404298a285918492a1a98193814381408184a082a042a0918484a1a08140818031)) = box17503_13_gram1709_run0 := by decide +kernel

private def box17503_13_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1709_run0.bind (run row17503Orientation.signs 8 0x43929342923142a021a032404298a285918492a1a981938143814081))).map Grid.toRows)
private def box17503_13_gram1709_run8 : Option (Grid 11) := box17503_13_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1709_run8_eq : (box17503_13_gram1709_run0.bind (run row17503Orientation.signs 8 0x43929342923142a021a032404298a285918492a1a981938143814081)) = box17503_13_gram1709_run8 := by decide +kernel

private def box17503_13_gram1709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1709_run8.bind (run row17503Orientation.signs 6 0x43929342923142a021a03240))).map Grid.toRows)
private def box17503_13_gram1709_run16 : Option (Grid 11) := box17503_13_gram1709_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1709_run16_eq : (box17503_13_gram1709_run8.bind (run row17503Orientation.signs 6 0x43929342923142a021a03240)) = box17503_13_gram1709_run16 := by decide +kernel

private theorem box17503_13_gram1709_run : box17503_13_gram1708_left.bind (run row17503Orientation.signs 22 0x43929342923142a021a032404298a285918492a1a98193814381408184a082a042a0918484a1a08140818031) = box17503_13_gram1709_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43929342923142a021a032404298a285918492a1a98193814381408184a082a042a0918484a1a08140818031 box17503_13_gram1709_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43929342923142a021a032404298a285918492a1a981938143814081 box17503_13_gram1709_run8_eq (box17503_13_gram1709_run16_eq))

def box17503_13_gram1709 : Tree 11 := .close 22 0x43929342923142a021a032404298a285918492a1a98193814381408184a082a042a0918484a1a08140818031
private theorem box17503_13_gram1709_checked : box17503_13_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1708_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1709_run (by decide +kernel)

private def box17503_13_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1708_right.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1710_run0 : Option (Grid 11) := box17503_13_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1710_run0_eq : (box17503_13_gram1708_right.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_13_gram1710_run0 := by decide +kernel

private def box17503_13_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1710_run0.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_13_gram1710_run8 : Option (Grid 11) := box17503_13_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1710_run8_eq : (box17503_13_gram1710_run0.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8)) = box17503_13_gram1710_run8 := by decide +kernel

private def box17503_13_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1710_run8.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a1))).map Grid.toRows)
private def box17503_13_gram1710_run16 : Option (Grid 11) := box17503_13_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1710_run16_eq : (box17503_13_gram1710_run8.bind (run row17503Orientation.signs 8 0x4310409890524381408184a09285954354a1)) = box17503_13_gram1710_run16 := by decide +kernel

private def box17503_13_gram1710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1710_run16.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_13_gram1710_run24 : Option (Grid 11) := box17503_13_gram1710_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1710_run24_eq : (box17503_13_gram1710_run16.bind (run row17503Orientation.signs 1 0x4310)) = box17503_13_gram1710_run24 := by decide +kernel

private theorem box17503_13_gram1710_run : box17503_13_gram1708_right.bind (run row17503Orientation.signs 25 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_13_gram1710_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_13_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8 box17503_13_gram1710_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4310409890524381408184a09285954354a1 box17503_13_gram1710_run16_eq (box17503_13_gram1710_run24_eq)))

def box17503_13_gram1710 : Tree 11 := .close 25 0x4310409890524381408184a09285954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_13_gram1710_checked : box17503_13_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1708_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1710_run (by decide +kernel)

def box17503_13_gram1708 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram1709 box17503_13_gram1710
private theorem box17503_13_gram1708_checked : box17503_13_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1707_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1708_run box17503_13_gram1708_left_eq box17503_13_gram1708_right_eq box17503_13_gram1709_checked box17503_13_gram1710_checked

private def box17503_13_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1707_right.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081))).map Grid.toRows)
private def box17503_13_gram1711_run0 : Option (Grid 11) := box17503_13_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1711_run0_eq : (box17503_13_gram1707_right.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081)) = box17503_13_gram1711_run0 := by decide +kernel

private def box17503_13_gram1711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1711_run0.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_13_gram1711_run8 : Option (Grid 11) := box17503_13_gram1711_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1711_run8_eq : (box17503_13_gram1711_run0.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a2859381)) = box17503_13_gram1711_run8 := by decide +kernel

private def box17503_13_gram1711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1711_run8.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1711_run16 : Option (Grid 11) := box17503_13_gram1711_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1711_run16_eq : (box17503_13_gram1711_run8.bind (run row17503Orientation.signs 8 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0)) = box17503_13_gram1711_run16 := by decide +kernel

private def box17503_13_gram1711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1711_run16.bind (run row17503Orientation.signs 6 0x32a84298a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1711_run24 : Option (Grid 11) := box17503_13_gram1711_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1711_run24_eq : (box17503_13_gram1711_run16.bind (run row17503Orientation.signs 6 0x32a84298a28582a0a28582a0)) = box17503_13_gram1711_run24 := by decide +kernel

private theorem box17503_13_gram1711_run : box17503_13_gram1707_right.bind (run row17503Orientation.signs 30 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081) = box17503_13_gram1711_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081 box17503_13_gram1711_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a2859381 box17503_13_gram1711_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0 box17503_13_gram1711_run16_eq (box17503_13_gram1711_run24_eq)))

private def box17503_13_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1711_run24 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1711_left : Option (Grid 11) := box17503_13_gram1711_leftRows.map Grid.ofRows
private theorem box17503_13_gram1711_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1711_run24 0 0 1 8 (140125040652363) false = box17503_13_gram1711_left := by decide +kernel

private def box17503_13_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1711_run24 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1711_right : Option (Grid 11) := box17503_13_gram1711_rightRows.map Grid.ofRows
private theorem box17503_13_gram1711_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1711_run24 0 0 1 8 (140125040652363) true = box17503_13_gram1711_right := by decide +kernel

private def box17503_13_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1711_left.bind (run row17503Orientation.signs 8 0x8140841040989062603290814081923184a032a021a0918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1712_run0 : Option (Grid 11) := box17503_13_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1712_run0_eq : (box17503_13_gram1711_left.bind (run row17503Orientation.signs 8 0x8140841040989062603290814081923184a032a021a0918484a140a1a3819381a0818031)) = box17503_13_gram1712_run0 := by decide +kernel

private def box17503_13_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1712_run0.bind (run row17503Orientation.signs 8 0x8140841040989062603290814081923184a032a0))).map Grid.toRows)
private def box17503_13_gram1712_run8 : Option (Grid 11) := box17503_13_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1712_run8_eq : (box17503_13_gram1712_run0.bind (run row17503Orientation.signs 8 0x8140841040989062603290814081923184a032a0)) = box17503_13_gram1712_run8 := by decide +kernel

private def box17503_13_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1712_run8.bind (run row17503Orientation.signs 2 0x81408410))).map Grid.toRows)
private def box17503_13_gram1712_run16 : Option (Grid 11) := box17503_13_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1712_run16_eq : (box17503_13_gram1712_run8.bind (run row17503Orientation.signs 2 0x81408410)) = box17503_13_gram1712_run16 := by decide +kernel

private theorem box17503_13_gram1712_run : box17503_13_gram1711_left.bind (run row17503Orientation.signs 18 0x8140841040989062603290814081923184a032a021a0918484a140a1a3819381a0818031) = box17503_13_gram1712_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8140841040989062603290814081923184a032a021a0918484a140a1a3819381a0818031 box17503_13_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8140841040989062603290814081923184a032a0 box17503_13_gram1712_run8_eq (box17503_13_gram1712_run16_eq))

def box17503_13_gram1712 : Tree 11 := .close 18 0x8140841040989062603290814081923184a032a021a0918484a140a1a3819381a0818031
private theorem box17503_13_gram1712_checked : box17503_13_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1711_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1712_run (by decide +kernel)

private def box17503_13_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1711_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243a38193814381a0814081803182a042a0))).map Grid.toRows)
private def box17503_13_gram1713_run0 : Option (Grid 11) := box17503_13_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1713_run0_eq : (box17503_13_gram1711_right.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243a38193814381a0814081803182a042a0)) = box17503_13_gram1713_run0 := by decide +kernel

private def box17503_13_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1713_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243))).map Grid.toRows)
private def box17503_13_gram1713_run8 : Option (Grid 11) := box17503_13_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1713_run8_eq : (box17503_13_gram1713_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243)) = box17503_13_gram1713_run8 := by decide +kernel

private def box17503_13_gram1713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1713_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381))).map Grid.toRows)
private def box17503_13_gram1713_run16 : Option (Grid 11) := box17503_13_gram1713_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1713_run16_eq : (box17503_13_gram1713_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381)) = box17503_13_gram1713_run16 := by decide +kernel

private def box17503_13_gram1713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1713_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a03240))).map Grid.toRows)
private def box17503_13_gram1713_run24 : Option (Grid 11) := box17503_13_gram1713_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1713_run24_eq : (box17503_13_gram1713_run16.bind (run row17503Orientation.signs 8 0x4210409821a44293905293814381908184a042a03240)) = box17503_13_gram1713_run24 := by decide +kernel

private def box17503_13_gram1713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1713_run24.bind (run row17503Orientation.signs 3 0x4210409821a4))).map Grid.toRows)
private def box17503_13_gram1713_run32 : Option (Grid 11) := box17503_13_gram1713_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1713_run32_eq : (box17503_13_gram1713_run24.bind (run row17503Orientation.signs 3 0x4210409821a4)) = box17503_13_gram1713_run32 := by decide +kernel

private theorem box17503_13_gram1713_run : box17503_13_gram1711_right.bind (run row17503Orientation.signs 35 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243a38193814381a0814081803182a042a0) = box17503_13_gram1713_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243a38193814381a0814081803182a042a0 box17503_13_gram1713_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243 box17503_13_gram1713_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381 box17503_13_gram1713_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x4210409821a44293905293814381908184a042a03240 box17503_13_gram1713_run24_eq (box17503_13_gram1713_run32_eq))))

def box17503_13_gram1713 : Tree 11 := .close 35 0x4210409821a44293905293814381908184a042a032404298a285928591849543958254a14381408184a082a053a851a850a8a2859243a38193814381a0814081803182a042a0
private theorem box17503_13_gram1713_checked : box17503_13_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1711_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1713_run (by decide +kernel)

def box17503_13_gram1711 : Tree 11 := .split 30 0x32a84298a28582a0a28582a0a28582a0923132a8a28582a0a28582a0213032a8a28582a0a28582a0a285938182a09184a25184a051a840a1a381a081 1 8 (140125040652363) box17503_13_gram1712 box17503_13_gram1713
private theorem box17503_13_gram1711_checked : box17503_13_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1707_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1711_run box17503_13_gram1711_left_eq box17503_13_gram1711_right_eq box17503_13_gram1712_checked box17503_13_gram1713_checked

def box17503_13_gram1707 : Tree 11 := .split 3 0x51a484a1a041 8 10 (-39324364909653) box17503_13_gram1708 box17503_13_gram1711
private theorem box17503_13_gram1707_checked : box17503_13_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1699_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1707_run box17503_13_gram1707_left_eq box17503_13_gram1707_right_eq box17503_13_gram1708_checked box17503_13_gram1711_checked

def box17503_13_gram1699 : Tree 11 := .split 2 0xa0818031 1 10 (138346814106349) box17503_13_gram1700 box17503_13_gram1707
private theorem box17503_13_gram1699_checked : box17503_13_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1695_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1699_run box17503_13_gram1699_left_eq box17503_13_gram1699_right_eq box17503_13_gram1700_checked box17503_13_gram1707_checked

def box17503_13_gram1695 : Tree 11 := .split 2 0x51a4a041 1 8 (128102879811978) box17503_13_gram1696 box17503_13_gram1699
private theorem box17503_13_gram1695_checked : box17503_13_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1683_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1695_run box17503_13_gram1695_left_eq box17503_13_gram1695_right_eq box17503_13_gram1696_checked box17503_13_gram1699_checked

def box17503_13_gram1683 : Tree 11 := .split 1 0xa083 1 10 (125969007956762) box17503_13_gram1684 box17503_13_gram1695
theorem box17503_13_gram1683_checked : box17503_13_gram1683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1682_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1683_run box17503_13_gram1683_left_eq box17503_13_gram1683_right_eq box17503_13_gram1684_checked box17503_13_gram1695_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
