module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1687_left.bind (run row27686Orientation.signs 5 0x32102130321021303271))).map Grid.toRows)
private def box27686_31_gram1688_run0 : Option (Grid 12) := box27686_31_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1688_run0_eq : (box27686_31_gram1687_left.bind (run row27686Orientation.signs 5 0x32102130321021303271)) = box27686_31_gram1688_run0 := by decide +kernel

private theorem box27686_31_gram1688_run : box27686_31_gram1687_left.bind (run row27686Orientation.signs 5 0x32102130321021303271) = box27686_31_gram1688_run0 :=
  box27686_31_gram1688_run0_eq

private def box27686_31_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1688_run0 0 0 3 7 (92534961938684) false).map Grid.toRows)
private def box27686_31_gram1688_left : Option (Grid 12) := box27686_31_gram1688_leftRows.map Grid.ofRows
private theorem box27686_31_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1688_run0 0 0 3 7 (92534961938684) false = box27686_31_gram1688_left := by decide +kernel

private def box27686_31_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1688_run0 0 0 3 7 (92534961938684) true).map Grid.toRows)
private def box27686_31_gram1688_right : Option (Grid 12) := box27686_31_gram1688_rightRows.map Grid.ofRows
private theorem box27686_31_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1688_run0 0 0 3 7 (92534961938684) true = box27686_31_gram1688_right := by decide +kernel

private theorem box27686_31_gram1689_run : box27686_31_gram1688_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1688_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1688_left

private def box27686_31_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1688_left 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram1689_left : Option (Grid 12) := box27686_31_gram1689_leftRows.map Grid.ofRows
private theorem box27686_31_gram1689_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1688_left 0 0 1 10 (52835198318171) false = box27686_31_gram1689_left := by decide +kernel

private def box27686_31_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1688_left 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram1689_right : Option (Grid 12) := box27686_31_gram1689_rightRows.map Grid.ofRows
private theorem box27686_31_gram1689_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1688_left 0 0 1 10 (52835198318171) true = box27686_31_gram1689_right := by decide +kernel

private theorem box27686_31_gram1690_run : box27686_31_gram1689_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1689_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1689_left

private def box27686_31_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1689_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1690_left : Option (Grid 12) := box27686_31_gram1690_leftRows.map Grid.ofRows
private theorem box27686_31_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1689_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1690_left := by decide +kernel

private def box27686_31_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1689_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1690_right : Option (Grid 12) := box27686_31_gram1690_rightRows.map Grid.ofRows
private theorem box27686_31_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1689_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1690_right := by decide +kernel

private def box27686_31_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1690_left.bind (run row27686Orientation.signs 25 0x87a1874184a08490983084a781a78073a082873282a1a271a251a051843150212130321082732173a4714371327187317031))).map Grid.toRows)
private def box27686_31_gram1691_run0 : Option (Grid 12) := box27686_31_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1691_run0_eq : (box27686_31_gram1690_left.bind (run row27686Orientation.signs 25 0x87a1874184a08490983084a781a78073a082873282a1a271a251a051843150212130321082732173a4714371327187317031)) = box27686_31_gram1691_run0 := by decide +kernel

private theorem box27686_31_gram1691_run : box27686_31_gram1690_left.bind (run row27686Orientation.signs 25 0x87a1874184a08490983084a781a78073a082873282a1a271a251a051843150212130321082732173a4714371327187317031) = box27686_31_gram1691_run0 :=
  box27686_31_gram1691_run0_eq

def box27686_31_gram1691 : Tree 12 := .close 25 0x87a1874184a08490983084a781a78073a082873282a1a271a251a051843150212130321082732173a4714371327187317031
private theorem box27686_31_gram1691_checked : box27686_31_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1690_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1691_run (by decide +kernel)

private def box27686_31_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1690_right.bind (run row27686Orientation.signs 4 0xa341a47184714371))).map Grid.toRows)
private def box27686_31_gram1692_run0 : Option (Grid 12) := box27686_31_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1692_run0_eq : (box27686_31_gram1690_right.bind (run row27686Orientation.signs 4 0xa341a47184714371)) = box27686_31_gram1692_run0 := by decide +kernel

private theorem box27686_31_gram1692_run : box27686_31_gram1690_right.bind (run row27686Orientation.signs 4 0xa341a47184714371) = box27686_31_gram1692_run0 :=
  box27686_31_gram1692_run0_eq

private def box27686_31_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1692_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram1692_left : Option (Grid 12) := box27686_31_gram1692_leftRows.map Grid.ofRows
private theorem box27686_31_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1692_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1692_left := by decide +kernel

private def box27686_31_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1692_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram1692_right : Option (Grid 12) := box27686_31_gram1692_rightRows.map Grid.ofRows
private theorem box27686_31_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1692_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1692_right := by decide +kernel

private def box27686_31_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1692_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1693_run0 : Option (Grid 12) := box27686_31_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1693_run0_eq : (box27686_31_gram1692_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031)) = box27686_31_gram1693_run0 := by decide +kernel

private theorem box27686_31_gram1693_run : box27686_31_gram1692_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031) = box27686_31_gram1693_run0 :=
  box27686_31_gram1693_run0_eq

def box27686_31_gram1693 : Tree 12 := .close 10 0x87418490983084a78173807387a187a3a3717031
private theorem box27686_31_gram1693_checked : box27686_31_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1692_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1693_run (by decide +kernel)

private def box27686_31_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1692_right.bind (run row27686Orientation.signs 14 0x87418490983081a7807387a187a282a1a27121308273327187317031))).map Grid.toRows)
private def box27686_31_gram1694_run0 : Option (Grid 12) := box27686_31_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1694_run0_eq : (box27686_31_gram1692_right.bind (run row27686Orientation.signs 14 0x87418490983081a7807387a187a282a1a27121308273327187317031)) = box27686_31_gram1694_run0 := by decide +kernel

private theorem box27686_31_gram1694_run : box27686_31_gram1692_right.bind (run row27686Orientation.signs 14 0x87418490983081a7807387a187a282a1a27121308273327187317031) = box27686_31_gram1694_run0 :=
  box27686_31_gram1694_run0_eq

def box27686_31_gram1694 : Tree 12 := .close 14 0x87418490983081a7807387a187a282a1a27121308273327187317031
private theorem box27686_31_gram1694_checked : box27686_31_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1694_run (by decide +kernel)

def box27686_31_gram1692 : Tree 12 := .split 4 0xa341a47184714371 3 7 (80818572367608) box27686_31_gram1693 box27686_31_gram1694
private theorem box27686_31_gram1692_checked : box27686_31_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1690_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1692_run box27686_31_gram1692_left_eq box27686_31_gram1692_right_eq box27686_31_gram1693_checked box27686_31_gram1694_checked

def box27686_31_gram1690 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1691 box27686_31_gram1692
private theorem box27686_31_gram1690_checked : box27686_31_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1689_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1690_run box27686_31_gram1690_left_eq box27686_31_gram1690_right_eq box27686_31_gram1691_checked box27686_31_gram1692_checked

private theorem box27686_31_gram1695_run : box27686_31_gram1689_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1689_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1689_right

private def box27686_31_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1689_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1695_left : Option (Grid 12) := box27686_31_gram1695_leftRows.map Grid.ofRows
private theorem box27686_31_gram1695_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1689_right 0 0 1 7 (-95671894793167) false = box27686_31_gram1695_left := by decide +kernel

private def box27686_31_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1689_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1695_right : Option (Grid 12) := box27686_31_gram1695_rightRows.map Grid.ofRows
private theorem box27686_31_gram1695_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1689_right 0 0 1 7 (-95671894793167) true = box27686_31_gram1695_right := by decide +kernel

private def box27686_31_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1695_left.bind (run row27686Orientation.signs 23 0x8174817387a184a08490983084a7a083a0738073873282a1a32182737032a2712130321084312130a47143713271))).map Grid.toRows)
private def box27686_31_gram1696_run0 : Option (Grid 12) := box27686_31_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1696_run0_eq : (box27686_31_gram1695_left.bind (run row27686Orientation.signs 23 0x8174817387a184a08490983084a7a083a0738073873282a1a32182737032a2712130321084312130a47143713271)) = box27686_31_gram1696_run0 := by decide +kernel

private theorem box27686_31_gram1696_run : box27686_31_gram1695_left.bind (run row27686Orientation.signs 23 0x8174817387a184a08490983084a7a083a0738073873282a1a32182737032a2712130321084312130a47143713271) = box27686_31_gram1696_run0 :=
  box27686_31_gram1696_run0_eq

def box27686_31_gram1696 : Tree 12 := .close 23 0x8174817387a184a08490983084a7a083a0738073873282a1a32182737032a2712130321084312130a47143713271
private theorem box27686_31_gram1696_checked : box27686_31_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1695_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1696_run (by decide +kernel)

private def box27686_31_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1695_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_31_gram1697_run0 : Option (Grid 12) := box27686_31_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1697_run0_eq : (box27686_31_gram1695_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_31_gram1697_run0 := by decide +kernel

private theorem box27686_31_gram1697_run : box27686_31_gram1695_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_31_gram1697_run0 :=
  box27686_31_gram1697_run0_eq

private def box27686_31_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1697_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram1697_left : Option (Grid 12) := box27686_31_gram1697_leftRows.map Grid.ofRows
private theorem box27686_31_gram1697_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1697_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1697_left := by decide +kernel

private def box27686_31_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1697_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram1697_right : Option (Grid 12) := box27686_31_gram1697_rightRows.map Grid.ofRows
private theorem box27686_31_gram1697_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1697_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1697_right := by decide +kernel

private def box27686_31_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1697_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram1698_run0 : Option (Grid 12) := box27686_31_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1698_run0_eq : (box27686_31_gram1697_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031)) = box27686_31_gram1698_run0 := by decide +kernel

private theorem box27686_31_gram1698_run : box27686_31_gram1697_left.bind (run row27686Orientation.signs 10 0x81748490983084a78173807387a187a3a3717031) = box27686_31_gram1698_run0 :=
  box27686_31_gram1698_run0_eq

def box27686_31_gram1698 : Tree 12 := .close 10 0x81748490983084a78173807387a187a3a3717031
private theorem box27686_31_gram1698_checked : box27686_31_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1697_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1698_run (by decide +kernel)

private def box27686_31_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1697_right.bind (run row27686Orientation.signs 20 0x87418490983084a78173807387a1872182a1a271213082733210213032102130a273327187317031))).map Grid.toRows)
private def box27686_31_gram1699_run0 : Option (Grid 12) := box27686_31_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1699_run0_eq : (box27686_31_gram1697_right.bind (run row27686Orientation.signs 20 0x87418490983084a78173807387a1872182a1a271213082733210213032102130a273327187317031)) = box27686_31_gram1699_run0 := by decide +kernel

private theorem box27686_31_gram1699_run : box27686_31_gram1697_right.bind (run row27686Orientation.signs 20 0x87418490983084a78173807387a1872182a1a271213082733210213032102130a273327187317031) = box27686_31_gram1699_run0 :=
  box27686_31_gram1699_run0_eq

def box27686_31_gram1699 : Tree 12 := .close 20 0x87418490983084a78173807387a1872182a1a271213082733210213032102130a273327187317031
private theorem box27686_31_gram1699_checked : box27686_31_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1697_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1699_run (by decide +kernel)

def box27686_31_gram1697 : Tree 12 := .split 2 0xa4718471 3 7 (80818572367608) box27686_31_gram1698 box27686_31_gram1699
private theorem box27686_31_gram1697_checked : box27686_31_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1695_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1697_run box27686_31_gram1697_left_eq box27686_31_gram1697_right_eq box27686_31_gram1698_checked box27686_31_gram1699_checked

def box27686_31_gram1695 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1696 box27686_31_gram1697
private theorem box27686_31_gram1695_checked : box27686_31_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1689_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1695_run box27686_31_gram1695_left_eq box27686_31_gram1695_right_eq box27686_31_gram1696_checked box27686_31_gram1697_checked

def box27686_31_gram1689 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram1690 box27686_31_gram1695
private theorem box27686_31_gram1689_checked : box27686_31_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1688_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1689_run box27686_31_gram1689_left_eq box27686_31_gram1689_right_eq box27686_31_gram1690_checked box27686_31_gram1695_checked

private def box27686_31_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1688_right.bind (run row27686Orientation.signs 12 0x71a887a18731872182a1a271213082737132321021303271))).map Grid.toRows)
private def box27686_31_gram1700_run0 : Option (Grid 12) := box27686_31_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1700_run0_eq : (box27686_31_gram1688_right.bind (run row27686Orientation.signs 12 0x71a887a18731872182a1a271213082737132321021303271)) = box27686_31_gram1700_run0 := by decide +kernel

private theorem box27686_31_gram1700_run : box27686_31_gram1688_right.bind (run row27686Orientation.signs 12 0x71a887a18731872182a1a271213082737132321021303271) = box27686_31_gram1700_run0 :=
  box27686_31_gram1700_run0_eq

def box27686_31_gram1700 : Tree 12 := .close 12 0x71a887a18731872182a1a271213082737132321021303271
private theorem box27686_31_gram1700_checked : box27686_31_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1700_run (by decide +kernel)

def box27686_31_gram1688 : Tree 12 := .split 5 0x32102130321021303271 3 7 (92534961938684) box27686_31_gram1689 box27686_31_gram1700
theorem box27686_31_gram1688_checked : box27686_31_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1687_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1688_run box27686_31_gram1688_left_eq box27686_31_gram1688_right_eq box27686_31_gram1689_checked box27686_31_gram1700_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
