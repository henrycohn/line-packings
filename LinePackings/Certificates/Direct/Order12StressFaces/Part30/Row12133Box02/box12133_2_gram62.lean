module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_2_gram62_run : box12133_2_gram61_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram61_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram61_left

private def box12133_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram61_left 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram62_left : Option (Grid 12) := box12133_2_gram62_leftRows.map Grid.ofRows
private theorem box12133_2_gram62_left_eq : splitChild? row12133Orientation.signs box12133_2_gram61_left 0 0 4 8 (55087741612920) false = box12133_2_gram62_left := by decide +kernel

private def box12133_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram61_left 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram62_right : Option (Grid 12) := box12133_2_gram62_rightRows.map Grid.ofRows
private theorem box12133_2_gram62_right_eq : splitChild? row12133Orientation.signs box12133_2_gram61_left 0 0 4 8 (55087741612920) true = box12133_2_gram62_right := by decide +kernel

private def box12133_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram62_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_2_gram63_run0 : Option (Grid 12) := box12133_2_gram63_run0Rows.map Grid.ofRows
private theorem box12133_2_gram63_run0_eq : (box12133_2_gram62_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_2_gram63_run0 := by decide +kernel

private theorem box12133_2_gram63_run : box12133_2_gram62_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_2_gram63_run0 :=
  box12133_2_gram63_run0_eq

private def box12133_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram63_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram63_left : Option (Grid 12) := box12133_2_gram63_leftRows.map Grid.ofRows
private theorem box12133_2_gram63_left_eq : splitChild? row12133Orientation.signs box12133_2_gram63_run0 0 0 1 10 (39396362540814) false = box12133_2_gram63_left := by decide +kernel

private def box12133_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram63_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram63_right : Option (Grid 12) := box12133_2_gram63_rightRows.map Grid.ofRows
private theorem box12133_2_gram63_right_eq : splitChild? row12133Orientation.signs box12133_2_gram63_run0 0 0 1 10 (39396362540814) true = box12133_2_gram63_right := by decide +kernel

private def box12133_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram63_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_2_gram64_run0 : Option (Grid 12) := box12133_2_gram64_run0Rows.map Grid.ofRows
private theorem box12133_2_gram64_run0_eq : (box12133_2_gram63_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_2_gram64_run0 := by decide +kernel

private theorem box12133_2_gram64_run : box12133_2_gram63_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_2_gram64_run0 :=
  box12133_2_gram64_run0_eq

private def box12133_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram64_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram64_left : Option (Grid 12) := box12133_2_gram64_leftRows.map Grid.ofRows
private theorem box12133_2_gram64_left_eq : splitChild? row12133Orientation.signs box12133_2_gram64_run0 0 0 1 8 (135742263295922) false = box12133_2_gram64_left := by decide +kernel

private def box12133_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram64_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram64_right : Option (Grid 12) := box12133_2_gram64_rightRows.map Grid.ofRows
private theorem box12133_2_gram64_right_eq : splitChild? row12133Orientation.signs box12133_2_gram64_run0 0 0 1 8 (135742263295922) true = box12133_2_gram64_right := by decide +kernel

private def box12133_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram64_left.bind (run row12133Orientation.signs 18 0x324042102130324042102130324042102130324042102130324042104381408187318031))).map Grid.toRows)
private def box12133_2_gram65_run0 : Option (Grid 12) := box12133_2_gram65_run0Rows.map Grid.ofRows
private theorem box12133_2_gram65_run0_eq : (box12133_2_gram64_left.bind (run row12133Orientation.signs 18 0x324042102130324042102130324042102130324042102130324042104381408187318031)) = box12133_2_gram65_run0 := by decide +kernel

private theorem box12133_2_gram65_run : box12133_2_gram64_left.bind (run row12133Orientation.signs 18 0x324042102130324042102130324042102130324042102130324042104381408187318031) = box12133_2_gram65_run0 :=
  box12133_2_gram65_run0_eq

private def box12133_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram65_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram65_left : Option (Grid 12) := box12133_2_gram65_leftRows.map Grid.ofRows
private theorem box12133_2_gram65_left_eq : splitChild? row12133Orientation.signs box12133_2_gram65_run0 0 0 4 8 (35420635768403) false = box12133_2_gram65_left := by decide +kernel

private def box12133_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram65_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram65_right : Option (Grid 12) := box12133_2_gram65_rightRows.map Grid.ofRows
private theorem box12133_2_gram65_right_eq : splitChild? row12133Orientation.signs box12133_2_gram65_run0 0 0 4 8 (35420635768403) true = box12133_2_gram65_right := by decide +kernel

private def box12133_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram65_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021304210321072b687b1b231b7212140213072b642b3b23132402140421042b32130b398b7a1ba819381ba41b73132404210b498b1989384918443814081a8412130))).map Grid.toRows)
private def box12133_2_gram66_run0 : Option (Grid 12) := box12133_2_gram66_run0Rows.map Grid.ofRows
private theorem box12133_2_gram66_run0_eq : (box12133_2_gram65_left.bind (run row12133Orientation.signs 32 0xa285a871a271824021304210321072b687b1b231b7212140213072b642b3b23132402140421042b32130b398b7a1ba819381ba41b73132404210b498b1989384918443814081a8412130)) = box12133_2_gram66_run0 := by decide +kernel

private def box12133_2_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram66_run0.bind (run row12133Orientation.signs 5 0xa285a871a27182402130))).map Grid.toRows)
private def box12133_2_gram66_run32 : Option (Grid 12) := box12133_2_gram66_run32Rows.map Grid.ofRows
private theorem box12133_2_gram66_run32_eq : (box12133_2_gram66_run0.bind (run row12133Orientation.signs 5 0xa285a871a27182402130)) = box12133_2_gram66_run32 := by decide +kernel

private theorem box12133_2_gram66_run : box12133_2_gram65_left.bind (run row12133Orientation.signs 37 0xa285a871a271824021304210321072b687b1b231b7212140213072b642b3b23132402140421042b32130b398b7a1ba819381ba41b73132404210b498b1989384918443814081a8412130) = box12133_2_gram66_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xa285a871a271824021304210321072b687b1b231b7212140213072b642b3b23132402140421042b32130b398b7a1ba819381ba41b73132404210b498b1989384918443814081a8412130 box12133_2_gram66_run0_eq (box12133_2_gram66_run32_eq)

def box12133_2_gram66 : Tree 12 := .close 37 0xa285a871a271824021304210321072b687b1b231b7212140213072b642b3b23132402140421042b32130b398b7a1ba819381ba41b73132404210b498b1989384918443814081a8412130
private theorem box12133_2_gram66_checked : box12133_2_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram66_run (by decide +kernel)

private def box12133_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram65_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081))).map Grid.toRows)
private def box12133_2_gram67_run0 : Option (Grid 12) := box12133_2_gram67_run0Rows.map Grid.ofRows
private theorem box12133_2_gram67_run0_eq : (box12133_2_gram65_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081)) = box12133_2_gram67_run0 := by decide +kernel

private theorem box12133_2_gram67_run : box12133_2_gram65_right.bind (run row12133Orientation.signs 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081) = box12133_2_gram67_run0 :=
  box12133_2_gram67_run0_eq

def box12133_2_gram67 : Tree 12 := .close 18 0x103232b1b2313240214021304320b384b18442b332404210b498b398b198938443814081
private theorem box12133_2_gram67_checked : box12133_2_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram67_run (by decide +kernel)

def box12133_2_gram65 : Tree 12 := .split 18 0x324042102130324042102130324042102130324042102130324042104381408187318031 4 8 (35420635768403) box12133_2_gram66 box12133_2_gram67
private theorem box12133_2_gram65_checked : box12133_2_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram65_run box12133_2_gram65_left_eq box12133_2_gram65_right_eq box12133_2_gram66_checked box12133_2_gram67_checked

private def box12133_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram64_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_2_gram68_run0 : Option (Grid 12) := box12133_2_gram68_run0Rows.map Grid.ofRows
private theorem box12133_2_gram68_run0_eq : (box12133_2_gram64_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_2_gram68_run0 := by decide +kernel

private theorem box12133_2_gram68_run : box12133_2_gram64_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_2_gram68_run0 :=
  box12133_2_gram68_run0_eq

private def box12133_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram68_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram68_left : Option (Grid 12) := box12133_2_gram68_leftRows.map Grid.ofRows
private theorem box12133_2_gram68_left_eq : splitChild? row12133Orientation.signs box12133_2_gram68_run0 0 0 4 8 (35420635768403) false = box12133_2_gram68_left := by decide +kernel

private def box12133_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram68_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram68_right : Option (Grid 12) := box12133_2_gram68_rightRows.map Grid.ofRows
private theorem box12133_2_gram68_right_eq : splitChild? row12133Orientation.signs box12133_2_gram68_run0 0 0 4 8 (35420635768403) true = box12133_2_gram68_right := by decide +kernel

private def box12133_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram68_left.bind (run row12133Orientation.signs 17 0x54b8b580b031b398b7a1ba81b4819381ba41b73151b8b498b198938491844381a841))).map Grid.toRows)
private def box12133_2_gram69_run0 : Option (Grid 12) := box12133_2_gram69_run0Rows.map Grid.ofRows
private theorem box12133_2_gram69_run0_eq : (box12133_2_gram68_left.bind (run row12133Orientation.signs 17 0x54b8b580b031b398b7a1ba81b4819381ba41b73151b8b498b198938491844381a841)) = box12133_2_gram69_run0 := by decide +kernel

private theorem box12133_2_gram69_run : box12133_2_gram68_left.bind (run row12133Orientation.signs 17 0x54b8b580b031b398b7a1ba81b4819381ba41b73151b8b498b198938491844381a841) = box12133_2_gram69_run0 :=
  box12133_2_gram69_run0_eq

private def box12133_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram69_run0 0 0 1 10 (27574946232350) false).map Grid.toRows)
private def box12133_2_gram69_left : Option (Grid 12) := box12133_2_gram69_leftRows.map Grid.ofRows
private theorem box12133_2_gram69_left_eq : splitChild? row12133Orientation.signs box12133_2_gram69_run0 0 0 1 10 (27574946232350) false = box12133_2_gram69_left := by decide +kernel

private def box12133_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram69_run0 0 0 1 10 (27574946232350) true).map Grid.toRows)
private def box12133_2_gram69_right : Option (Grid 12) := box12133_2_gram69_rightRows.map Grid.ofRows
private theorem box12133_2_gram69_right_eq : splitChild? row12133Orientation.signs box12133_2_gram69_run0 0 0 1 10 (27574946232350) true = box12133_2_gram69_right := by decide +kernel

private def box12133_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram69_left.bind (run row12133Orientation.signs 20 0x21808210218772b6b7a682a5a2b1a871b23121303210a6b721b772b6b7a687b3b7a1b2a1ba71ba41))).map Grid.toRows)
private def box12133_2_gram70_run0 : Option (Grid 12) := box12133_2_gram70_run0Rows.map Grid.ofRows
private theorem box12133_2_gram70_run0_eq : (box12133_2_gram69_left.bind (run row12133Orientation.signs 20 0x21808210218772b6b7a682a5a2b1a871b23121303210a6b721b772b6b7a687b3b7a1b2a1ba71ba41)) = box12133_2_gram70_run0 := by decide +kernel

private theorem box12133_2_gram70_run : box12133_2_gram69_left.bind (run row12133Orientation.signs 20 0x21808210218772b6b7a682a5a2b1a871b23121303210a6b721b772b6b7a687b3b7a1b2a1ba71ba41) = box12133_2_gram70_run0 :=
  box12133_2_gram70_run0_eq

def box12133_2_gram70 : Tree 12 := .close 20 0x21808210218772b6b7a682a5a2b1a871b23121303210a6b721b772b6b7a687b3b7a1b2a1ba71ba41
private theorem box12133_2_gram70_checked : box12133_2_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram69_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram70_run (by decide +kernel)

private def box12133_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram69_right.bind (run row12133Orientation.signs 18 0x715272b1b7212130321021ba72b6ba85b5a175a1b2a1ba71a25151a951a4ba81a941a841))).map Grid.toRows)
private def box12133_2_gram71_run0 : Option (Grid 12) := box12133_2_gram71_run0Rows.map Grid.ofRows
private theorem box12133_2_gram71_run0_eq : (box12133_2_gram69_right.bind (run row12133Orientation.signs 18 0x715272b1b7212130321021ba72b6ba85b5a175a1b2a1ba71a25151a951a4ba81a941a841)) = box12133_2_gram71_run0 := by decide +kernel

private theorem box12133_2_gram71_run : box12133_2_gram69_right.bind (run row12133Orientation.signs 18 0x715272b1b7212130321021ba72b6ba85b5a175a1b2a1ba71a25151a951a4ba81a941a841) = box12133_2_gram71_run0 :=
  box12133_2_gram71_run0_eq

def box12133_2_gram71 : Tree 12 := .close 18 0x715272b1b7212130321021ba72b6ba85b5a175a1b2a1ba71a25151a951a4ba81a941a841
private theorem box12133_2_gram71_checked : box12133_2_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram69_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram71_run (by decide +kernel)

def box12133_2_gram69 : Tree 12 := .split 17 0x54b8b580b031b398b7a1ba81b4819381ba41b73151b8b498b198938491844381a841 1 10 (27574946232350) box12133_2_gram70 box12133_2_gram71
private theorem box12133_2_gram69_checked : box12133_2_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram68_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram69_run box12133_2_gram69_left_eq box12133_2_gram69_right_eq box12133_2_gram70_checked box12133_2_gram71_checked

private def box12133_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram68_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_2_gram72_run0 : Option (Grid 12) := box12133_2_gram72_run0Rows.map Grid.ofRows
private theorem box12133_2_gram72_run0_eq : (box12133_2_gram68_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_2_gram72_run0 := by decide +kernel

private theorem box12133_2_gram72_run : box12133_2_gram68_right.bind (run row12133Orientation.signs 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_2_gram72_run0 :=
  box12133_2_gram72_run0_eq

private def box12133_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram72_run0 0 0 1 10 (27574946232350) false).map Grid.toRows)
private def box12133_2_gram72_left : Option (Grid 12) := box12133_2_gram72_leftRows.map Grid.ofRows
private theorem box12133_2_gram72_left_eq : splitChild? row12133Orientation.signs box12133_2_gram72_run0 0 0 1 10 (27574946232350) false = box12133_2_gram72_left := by decide +kernel

private def box12133_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram72_run0 0 0 1 10 (27574946232350) true).map Grid.toRows)
private def box12133_2_gram72_right : Option (Grid 12) := box12133_2_gram72_rightRows.map Grid.ofRows
private theorem box12133_2_gram72_right_eq : splitChild? row12133Orientation.signs box12133_2_gram72_run0 0 0 1 10 (27574946232350) true = box12133_2_gram72_right := by decide +kernel

private def box12133_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram72_left.bind (run row12133Orientation.signs 30 0x7521213032105187218772b682a5b7a187a175a1a871b271a271518772b6ba8587b3b7a1b5a175a1ba71a871b27172b6ba8587b3b7a1a871ba41a841))).map Grid.toRows)
private def box12133_2_gram73_run0 : Option (Grid 12) := box12133_2_gram73_run0Rows.map Grid.ofRows
private theorem box12133_2_gram73_run0_eq : (box12133_2_gram72_left.bind (run row12133Orientation.signs 30 0x7521213032105187218772b682a5b7a187a175a1a871b271a271518772b6ba8587b3b7a1b5a175a1ba71a871b27172b6ba8587b3b7a1a871ba41a841)) = box12133_2_gram73_run0 := by decide +kernel

private theorem box12133_2_gram73_run : box12133_2_gram72_left.bind (run row12133Orientation.signs 30 0x7521213032105187218772b682a5b7a187a175a1a871b271a271518772b6ba8587b3b7a1b5a175a1ba71a871b27172b6ba8587b3b7a1a871ba41a841) = box12133_2_gram73_run0 :=
  box12133_2_gram73_run0_eq

def box12133_2_gram73 : Tree 12 := .close 30 0x7521213032105187218772b682a5b7a187a175a1a871b271a271518772b6ba8587b3b7a1b5a175a1ba71a871b27172b6ba8587b3b7a1a871ba41a841
private theorem box12133_2_gram73_checked : box12133_2_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram73_run (by decide +kernel)

private def box12133_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram72_right.bind (run row12133Orientation.signs 15 0x312021a551a4a27154b872b6b7a1b5a1b2a1ba71a251ba8551a4ba84a841))).map Grid.toRows)
private def box12133_2_gram74_run0 : Option (Grid 12) := box12133_2_gram74_run0Rows.map Grid.ofRows
private theorem box12133_2_gram74_run0_eq : (box12133_2_gram72_right.bind (run row12133Orientation.signs 15 0x312021a551a4a27154b872b6b7a1b5a1b2a1ba71a251ba8551a4ba84a841)) = box12133_2_gram74_run0 := by decide +kernel

private theorem box12133_2_gram74_run : box12133_2_gram72_right.bind (run row12133Orientation.signs 15 0x312021a551a4a27154b872b6b7a1b5a1b2a1ba71a251ba8551a4ba84a841) = box12133_2_gram74_run0 :=
  box12133_2_gram74_run0_eq

def box12133_2_gram74 : Tree 12 := .close 15 0x312021a551a4a27154b872b6b7a1b5a1b2a1ba71a251ba8551a4ba84a841
private theorem box12133_2_gram74_checked : box12133_2_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram74_run (by decide +kernel)

def box12133_2_gram72 : Tree 12 := .split 17 0x54b887b3b243b731b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (27574946232350) box12133_2_gram73 box12133_2_gram74
private theorem box12133_2_gram72_checked : box12133_2_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram68_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram72_run box12133_2_gram72_left_eq box12133_2_gram72_right_eq box12133_2_gram73_checked box12133_2_gram74_checked

def box12133_2_gram68 : Tree 12 := .split 1 0x8031 4 8 (35420635768403) box12133_2_gram69 box12133_2_gram72
private theorem box12133_2_gram68_checked : box12133_2_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram68_run box12133_2_gram68_left_eq box12133_2_gram68_right_eq box12133_2_gram69_checked box12133_2_gram72_checked

def box12133_2_gram64 : Tree 12 := .split 1 0x42a1 1 8 (135742263295922) box12133_2_gram65 box12133_2_gram68
private theorem box12133_2_gram64_checked : box12133_2_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram64_run box12133_2_gram64_left_eq box12133_2_gram64_right_eq box12133_2_gram65_checked box12133_2_gram68_checked

private theorem box12133_2_gram75_run : box12133_2_gram63_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram63_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram63_right

private def box12133_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram63_right 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram75_left : Option (Grid 12) := box12133_2_gram75_leftRows.map Grid.ofRows
private theorem box12133_2_gram75_left_eq : splitChild? row12133Orientation.signs box12133_2_gram63_right 0 0 1 8 (135742263295922) false = box12133_2_gram75_left := by decide +kernel

private def box12133_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram63_right 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram75_right : Option (Grid 12) := box12133_2_gram75_rightRows.map Grid.ofRows
private theorem box12133_2_gram75_right_eq : splitChild? row12133Orientation.signs box12133_2_gram63_right 0 0 1 8 (135742263295922) true = box12133_2_gram75_right := by decide +kernel

private def box12133_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram75_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_2_gram76_run0 : Option (Grid 12) := box12133_2_gram76_run0Rows.map Grid.ofRows
private theorem box12133_2_gram76_run0_eq : (box12133_2_gram75_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_2_gram76_run0 := by decide +kernel

private theorem box12133_2_gram76_run : box12133_2_gram75_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_2_gram76_run0 :=
  box12133_2_gram76_run0_eq

private def box12133_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram76_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram76_left : Option (Grid 12) := box12133_2_gram76_leftRows.map Grid.ofRows
private theorem box12133_2_gram76_left_eq : splitChild? row12133Orientation.signs box12133_2_gram76_run0 0 0 4 8 (35420635768403) false = box12133_2_gram76_left := by decide +kernel

private def box12133_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram76_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram76_right : Option (Grid 12) := box12133_2_gram76_rightRows.map Grid.ofRows
private theorem box12133_2_gram76_right_eq : splitChild? row12133Orientation.signs box12133_2_gram76_run0 0 0 4 8 (35420635768403) true = box12133_2_gram76_right := by decide +kernel

private def box12133_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram76_left.bind (run row12133Orientation.signs 31 0xa6b7b7a1324042a5ba8554b8b5a1ba85b5a1421051a9ba8551a454b8b5a151a454b8ba85ba71a941b731b58051b8b498b198b09891849084ba814081a841))).map Grid.toRows)
private def box12133_2_gram77_run0 : Option (Grid 12) := box12133_2_gram77_run0Rows.map Grid.ofRows
private theorem box12133_2_gram77_run0_eq : (box12133_2_gram76_left.bind (run row12133Orientation.signs 31 0xa6b7b7a1324042a5ba8554b8b5a1ba85b5a1421051a9ba8551a454b8b5a151a454b8ba85ba71a941b731b58051b8b498b198b09891849084ba814081a841)) = box12133_2_gram77_run0 := by decide +kernel

private theorem box12133_2_gram77_run : box12133_2_gram76_left.bind (run row12133Orientation.signs 31 0xa6b7b7a1324042a5ba8554b8b5a1ba85b5a1421051a9ba8551a454b8b5a151a454b8ba85ba71a941b731b58051b8b498b198b09891849084ba814081a841) = box12133_2_gram77_run0 :=
  box12133_2_gram77_run0_eq

private def box12133_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram77_run0 0 0 1 10 (51217778849278) false).map Grid.toRows)
private def box12133_2_gram77_left : Option (Grid 12) := box12133_2_gram77_leftRows.map Grid.ofRows
private theorem box12133_2_gram77_left_eq : splitChild? row12133Orientation.signs box12133_2_gram77_run0 0 0 1 10 (51217778849278) false = box12133_2_gram77_left := by decide +kernel

private def box12133_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram77_run0 0 0 1 10 (51217778849278) true).map Grid.toRows)
private def box12133_2_gram77_right : Option (Grid 12) := box12133_2_gram77_rightRows.map Grid.ofRows
private theorem box12133_2_gram77_right_eq : splitChild? row12133Orientation.signs box12133_2_gram77_run0 0 0 1 10 (51217778849278) true = box12133_2_gram77_right := by decide +kernel

private def box12133_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram77_left.bind (run row12133Orientation.signs 22 0xba71b731ba21b3212130321021baba85a285b5a1ba718240421051a9b7a6ba85b5a142a1ba71a941a8412130))).map Grid.toRows)
private def box12133_2_gram78_run0 : Option (Grid 12) := box12133_2_gram78_run0Rows.map Grid.ofRows
private theorem box12133_2_gram78_run0_eq : (box12133_2_gram77_left.bind (run row12133Orientation.signs 22 0xba71b731ba21b3212130321021baba85a285b5a1ba718240421051a9b7a6ba85b5a142a1ba71a941a8412130)) = box12133_2_gram78_run0 := by decide +kernel

private theorem box12133_2_gram78_run : box12133_2_gram77_left.bind (run row12133Orientation.signs 22 0xba71b731ba21b3212130321021baba85a285b5a1ba718240421051a9b7a6ba85b5a142a1ba71a941a8412130) = box12133_2_gram78_run0 :=
  box12133_2_gram78_run0_eq

def box12133_2_gram78 : Tree 12 := .close 22 0xba71b731ba21b3212130321021baba85a285b5a1ba718240421051a9b7a6ba85b5a142a1ba71a941a8412130
private theorem box12133_2_gram78_checked : box12133_2_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram78_run (by decide +kernel)

private def box12133_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram77_right.bind (run row12133Orientation.signs 18 0x2180821082a521a5a2712130321021b772b6b7a1b2a1a251213051a9ba85b5a1a941a841))).map Grid.toRows)
private def box12133_2_gram79_run0 : Option (Grid 12) := box12133_2_gram79_run0Rows.map Grid.ofRows
private theorem box12133_2_gram79_run0_eq : (box12133_2_gram77_right.bind (run row12133Orientation.signs 18 0x2180821082a521a5a2712130321021b772b6b7a1b2a1a251213051a9ba85b5a1a941a841)) = box12133_2_gram79_run0 := by decide +kernel

private theorem box12133_2_gram79_run : box12133_2_gram77_right.bind (run row12133Orientation.signs 18 0x2180821082a521a5a2712130321021b772b6b7a1b2a1a251213051a9ba85b5a1a941a841) = box12133_2_gram79_run0 :=
  box12133_2_gram79_run0_eq

def box12133_2_gram79 : Tree 12 := .close 18 0x2180821082a521a5a2712130321021b772b6b7a1b2a1a251213051a9ba85b5a1a941a841
private theorem box12133_2_gram79_checked : box12133_2_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram79_run (by decide +kernel)

def box12133_2_gram77 : Tree 12 := .split 31 0xa6b7b7a1324042a5ba8554b8b5a1ba85b5a1421051a9ba8551a454b8b5a151a454b8ba85ba71a941b731b58051b8b498b198b09891849084ba814081a841 1 10 (51217778849278) box12133_2_gram78 box12133_2_gram79
private theorem box12133_2_gram77_checked : box12133_2_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram77_run box12133_2_gram77_left_eq box12133_2_gram77_right_eq box12133_2_gram78_checked box12133_2_gram79_checked

private def box12133_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram76_right.bind (run row12133Orientation.signs 9 0xb06260b3b243b384b0844210b49842a14081))).map Grid.toRows)
private def box12133_2_gram80_run0 : Option (Grid 12) := box12133_2_gram80_run0Rows.map Grid.ofRows
private theorem box12133_2_gram80_run0_eq : (box12133_2_gram76_right.bind (run row12133Orientation.signs 9 0xb06260b3b243b384b0844210b49842a14081)) = box12133_2_gram80_run0 := by decide +kernel

private theorem box12133_2_gram80_run : box12133_2_gram76_right.bind (run row12133Orientation.signs 9 0xb06260b3b243b384b0844210b49842a14081) = box12133_2_gram80_run0 :=
  box12133_2_gram80_run0_eq

def box12133_2_gram80 : Tree 12 := .close 9 0xb06260b3b243b384b0844210b49842a14081
private theorem box12133_2_gram80_checked : box12133_2_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram80_run (by decide +kernel)

def box12133_2_gram76 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (35420635768403) box12133_2_gram77 box12133_2_gram80
private theorem box12133_2_gram76_checked : box12133_2_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram76_run box12133_2_gram76_left_eq box12133_2_gram76_right_eq box12133_2_gram77_checked box12133_2_gram80_checked

private def box12133_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram75_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_2_gram81_run0 : Option (Grid 12) := box12133_2_gram81_run0Rows.map Grid.ofRows
private theorem box12133_2_gram81_run0_eq : (box12133_2_gram75_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031)) = box12133_2_gram81_run0 := by decide +kernel

private theorem box12133_2_gram81_run : box12133_2_gram75_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031) = box12133_2_gram81_run0 :=
  box12133_2_gram81_run0_eq

private def box12133_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram81_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram81_left : Option (Grid 12) := box12133_2_gram81_leftRows.map Grid.ofRows
private theorem box12133_2_gram81_left_eq : splitChild? row12133Orientation.signs box12133_2_gram81_run0 0 0 4 8 (35420635768403) false = box12133_2_gram81_left := by decide +kernel

private def box12133_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram81_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram81_right : Option (Grid 12) := box12133_2_gram81_rightRows.map Grid.ofRows
private theorem box12133_2_gram81_right_eq : splitChild? row12133Orientation.signs box12133_2_gram81_run0 0 0 4 8 (35420635768403) true = box12133_2_gram81_right := by decide +kernel

private def box12133_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram81_left.bind (run row12133Orientation.signs 32 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9b098a095ba8551a451839031b58050a954b8b3985398b0985098b4939381ba71a941a041b73190314031b580b398b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_2_gram82_run0 : Option (Grid 12) := box12133_2_gram82_run0Rows.map Grid.ofRows
private theorem box12133_2_gram82_run0_eq : (box12133_2_gram81_left.bind (run row12133Orientation.signs 32 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9b098a095ba8551a451839031b58050a954b8b3985398b0985098b4939381ba71a941a041b73190314031b580b398b198b098938491849084ba8143814081a841)) = box12133_2_gram82_run0 := by decide +kernel

private def box12133_2_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram82_run0.bind (run row12133Orientation.signs 21 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9))).map Grid.toRows)
private def box12133_2_gram82_run32 : Option (Grid 12) := box12133_2_gram82_run32Rows.map Grid.ofRows
private theorem box12133_2_gram82_run32_eq : (box12133_2_gram82_run0.bind (run row12133Orientation.signs 21 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9)) = box12133_2_gram82_run32 := by decide +kernel

private theorem box12133_2_gram82_run : box12133_2_gram81_left.bind (run row12133Orientation.signs 53 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9b098a095ba8551a451839031b58050a954b8b3985398b0985098b4939381ba71a941a041b73190314031b580b398b198b098938491849084ba8143814081a841) = box12133_2_gram82_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9b098a095ba8551a451839031b58050a954b8b3985398b0985098b4939381ba71a941a041b73190314031b580b398b198b098938491849084ba8143814081a841 box12133_2_gram82_run0_eq (box12133_2_gram82_run32_eq)

def box12133_2_gram82 : Tree 12 := .close 53 0xb062b2312130321021ba6095ba8565b250b2b052b5a1b2a1a2512130321021baba85b5a1a25151a950a9b098a095ba8551a451839031b58050a954b8b3985398b0985098b4939381ba71a941a041b73190314031b580b398b198b098938491849084ba8143814081a841
private theorem box12133_2_gram82_checked : box12133_2_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram82_run (by decide +kernel)

private def box12133_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram81_right.bind (run row12133Orientation.signs 32 0x80b990b880b4908440b3b052b5a1b2a15081a251ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b384b1845183b58054b8b4985398b09850989384908443814081a841))).map Grid.toRows)
private def box12133_2_gram83_run0 : Option (Grid 12) := box12133_2_gram83_run0Rows.map Grid.ofRows
private theorem box12133_2_gram83_run0_eq : (box12133_2_gram81_right.bind (run row12133Orientation.signs 32 0x80b990b880b4908440b3b052b5a1b2a15081a251ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b384b1845183b58054b8b4985398b09850989384908443814081a841)) = box12133_2_gram83_run0 := by decide +kernel

private def box12133_2_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram83_run0.bind (run row12133Orientation.signs 2 0x80b990b8))).map Grid.toRows)
private def box12133_2_gram83_run32 : Option (Grid 12) := box12133_2_gram83_run32Rows.map Grid.ofRows
private theorem box12133_2_gram83_run32_eq : (box12133_2_gram83_run0.bind (run row12133Orientation.signs 2 0x80b990b8)) = box12133_2_gram83_run32 := by decide +kernel

private theorem box12133_2_gram83_run : box12133_2_gram81_right.bind (run row12133Orientation.signs 34 0x80b990b880b4908440b3b052b5a1b2a15081a251ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b384b1845183b58054b8b4985398b09850989384908443814081a841) = box12133_2_gram83_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x80b990b880b4908440b3b052b5a1b2a15081a251ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b384b1845183b58054b8b4985398b09850989384908443814081a841 box12133_2_gram83_run0_eq (box12133_2_gram83_run32_eq)

def box12133_2_gram83 : Tree 12 := .close 34 0x80b990b880b4908440b3b052b5a1b2a15081a251ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b384b1845183b58054b8b4985398b09850989384908443814081a841
private theorem box12133_2_gram83_checked : box12133_2_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram81_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram83_run (by decide +kernel)

def box12133_2_gram81 : Tree 12 := .split 10 0xb580b098938190819031b1989384918443818031 4 8 (35420635768403) box12133_2_gram82 box12133_2_gram83
private theorem box12133_2_gram81_checked : box12133_2_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram81_run box12133_2_gram81_left_eq box12133_2_gram81_right_eq box12133_2_gram82_checked box12133_2_gram83_checked

def box12133_2_gram75 : Tree 12 := .split 0 0x0 1 8 (135742263295922) box12133_2_gram76 box12133_2_gram81
private theorem box12133_2_gram75_checked : box12133_2_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram75_run box12133_2_gram75_left_eq box12133_2_gram75_right_eq box12133_2_gram76_checked box12133_2_gram81_checked

def box12133_2_gram63 : Tree 12 := .split 1 0x9184 1 10 (39396362540814) box12133_2_gram64 box12133_2_gram75
private theorem box12133_2_gram63_checked : box12133_2_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram63_run box12133_2_gram63_left_eq box12133_2_gram63_right_eq box12133_2_gram64_checked box12133_2_gram75_checked

private def box12133_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram62_right.bind (run row12133Orientation.signs 5 0xba84b498539893844381))).map Grid.toRows)
private def box12133_2_gram84_run0 : Option (Grid 12) := box12133_2_gram84_run0Rows.map Grid.ofRows
private theorem box12133_2_gram84_run0_eq : (box12133_2_gram62_right.bind (run row12133Orientation.signs 5 0xba84b498539893844381)) = box12133_2_gram84_run0 := by decide +kernel

private theorem box12133_2_gram84_run : box12133_2_gram62_right.bind (run row12133Orientation.signs 5 0xba84b498539893844381) = box12133_2_gram84_run0 :=
  box12133_2_gram84_run0_eq

private def box12133_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram84_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram84_left : Option (Grid 12) := box12133_2_gram84_leftRows.map Grid.ofRows
private theorem box12133_2_gram84_left_eq : splitChild? row12133Orientation.signs box12133_2_gram84_run0 0 0 1 10 (39396362540814) false = box12133_2_gram84_left := by decide +kernel

private def box12133_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram84_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram84_right : Option (Grid 12) := box12133_2_gram84_rightRows.map Grid.ofRows
private theorem box12133_2_gram84_right_eq : splitChild? row12133Orientation.signs box12133_2_gram84_run0 0 0 1 10 (39396362540814) true = box12133_2_gram84_right := by decide +kernel

private def box12133_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram84_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_2_gram85_run0 : Option (Grid 12) := box12133_2_gram85_run0Rows.map Grid.ofRows
private theorem box12133_2_gram85_run0_eq : (box12133_2_gram84_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_2_gram85_run0 := by decide +kernel

private theorem box12133_2_gram85_run : box12133_2_gram84_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_2_gram85_run0 :=
  box12133_2_gram85_run0_eq

private def box12133_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram85_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram85_left : Option (Grid 12) := box12133_2_gram85_leftRows.map Grid.ofRows
private theorem box12133_2_gram85_left_eq : splitChild? row12133Orientation.signs box12133_2_gram85_run0 0 0 1 8 (135742263295922) false = box12133_2_gram85_left := by decide +kernel

private def box12133_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram85_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram85_right : Option (Grid 12) := box12133_2_gram85_rightRows.map Grid.ofRows
private theorem box12133_2_gram85_right_eq : splitChild? row12133Orientation.signs box12133_2_gram85_run0 0 0 1 8 (135742263295922) true = box12133_2_gram85_right := by decide +kernel

private def box12133_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram85_left.bind (run row12133Orientation.signs 22 0xb32121402130b120321021b772b6b07642b370b3b243b7a1ba41b73132404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_2_gram86_run0 : Option (Grid 12) := box12133_2_gram86_run0Rows.map Grid.ofRows
private theorem box12133_2_gram86_run0_eq : (box12133_2_gram85_left.bind (run row12133Orientation.signs 22 0xb32121402130b120321021b772b6b07642b370b3b243b7a1ba41b73132404210b1989184b084438140818031)) = box12133_2_gram86_run0 := by decide +kernel

private theorem box12133_2_gram86_run : box12133_2_gram85_left.bind (run row12133Orientation.signs 22 0xb32121402130b120321021b772b6b07642b370b3b243b7a1ba41b73132404210b1989184b084438140818031) = box12133_2_gram86_run0 :=
  box12133_2_gram86_run0_eq

def box12133_2_gram86 : Tree 12 := .close 22 0xb32121402130b120321021b772b6b07642b370b3b243b7a1ba41b73132404210b1989184b084438140818031
private theorem box12133_2_gram86_checked : box12133_2_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram86_run (by decide +kernel)

private def box12133_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram85_right.bind (run row12133Orientation.signs 32 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6ba8587b4b7a1b5a17481ba71a8718795ba85ba84a871b5719751879575a197515183b24375a1b73142105398b19897b4b38493849184518343814081a8418031))).map Grid.toRows)
private def box12133_2_gram87_run0 : Option (Grid 12) := box12133_2_gram87_run0Rows.map Grid.ofRows
private theorem box12133_2_gram87_run0_eq : (box12133_2_gram85_right.bind (run row12133Orientation.signs 32 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6ba8587b4b7a1b5a17481ba71a8718795ba85ba84a871b5719751879575a197515183b24375a1b73142105398b19897b4b38493849184518343814081a8418031)) = box12133_2_gram87_run0 := by decide +kernel

private def box12133_2_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram87_run0.bind (run row12133Orientation.signs 16 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6))).map Grid.toRows)
private def box12133_2_gram87_run32 : Option (Grid 12) := box12133_2_gram87_run32Rows.map Grid.ofRows
private theorem box12133_2_gram87_run32_eq : (box12133_2_gram87_run0.bind (run row12133Orientation.signs 16 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6)) = box12133_2_gram87_run32 := by decide +kernel

private theorem box12133_2_gram87_run : box12133_2_gram85_right.bind (run row12133Orientation.signs 48 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6ba8587b4b7a1b5a17481ba71a8718795ba85ba84a871b5719751879575a197515183b24375a1b73142105398b19897b4b38493849184518343814081a8418031) = box12133_2_gram87_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6ba8587b4b7a1b5a17481ba71a8718795ba85ba84a871b5719751879575a197515183b24375a1b73142105398b19897b4b38493849184518343814081a8418031 box12133_2_gram87_run0_eq (box12133_2_gram87_run32_eq)

def box12133_2_gram87 : Tree 12 := .close 48 0x8210218772b6b7a682a587b4a2b1ba71a871b271b7212130321021b772b6b7a6ba8587b4b7a1b5a17481ba71a8718795ba85ba84a871b5719751879575a197515183b24375a1b73142105398b19897b4b38493849184518343814081a8418031
private theorem box12133_2_gram87_checked : box12133_2_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram87_run (by decide +kernel)

def box12133_2_gram85 : Tree 12 := .split 1 0x42a1 1 8 (135742263295922) box12133_2_gram86 box12133_2_gram87
private theorem box12133_2_gram85_checked : box12133_2_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram84_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram85_run box12133_2_gram85_left_eq box12133_2_gram85_right_eq box12133_2_gram86_checked box12133_2_gram87_checked

private def box12133_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram84_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_2_gram88_run0 : Option (Grid 12) := box12133_2_gram88_run0Rows.map Grid.ofRows
private theorem box12133_2_gram88_run0_eq : (box12133_2_gram84_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_2_gram88_run0 := by decide +kernel

private theorem box12133_2_gram88_run : box12133_2_gram84_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_2_gram88_run0 :=
  box12133_2_gram88_run0_eq

private def box12133_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram88_run0 0 0 1 8 (135742263295922) false).map Grid.toRows)
private def box12133_2_gram88_left : Option (Grid 12) := box12133_2_gram88_leftRows.map Grid.ofRows
private theorem box12133_2_gram88_left_eq : splitChild? row12133Orientation.signs box12133_2_gram88_run0 0 0 1 8 (135742263295922) false = box12133_2_gram88_left := by decide +kernel

private def box12133_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram88_run0 0 0 1 8 (135742263295922) true).map Grid.toRows)
private def box12133_2_gram88_right : Option (Grid 12) := box12133_2_gram88_rightRows.map Grid.ofRows
private theorem box12133_2_gram88_right_eq : splitChild? row12133Orientation.signs box12133_2_gram88_run0 0 0 1 8 (135742263295922) true = box12133_2_gram88_right := by decide +kernel

private def box12133_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram88_left.bind (run row12133Orientation.signs 24 0x21b0b120b21021b772b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_2_gram89_run0 : Option (Grid 12) := box12133_2_gram89_run0Rows.map Grid.ofRows
private theorem box12133_2_gram89_run0_eq : (box12133_2_gram88_left.bind (run row12133Orientation.signs 24 0x21b0b120b21021b772b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031)) = box12133_2_gram89_run0 := by decide +kernel

private theorem box12133_2_gram89_run : box12133_2_gram88_left.bind (run row12133Orientation.signs 24 0x21b0b120b21021b772b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031) = box12133_2_gram89_run0 :=
  box12133_2_gram89_run0_eq

def box12133_2_gram89 : Tree 12 := .close 24 0x21b0b120b21021b772b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031
private theorem box12133_2_gram89_checked : box12133_2_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram89_run (by decide +kernel)

private def box12133_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram88_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_2_gram90_run0 : Option (Grid 12) := box12133_2_gram90_run0Rows.map Grid.ofRows
private theorem box12133_2_gram90_run0_eq : (box12133_2_gram88_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_2_gram90_run0 := by decide +kernel

private theorem box12133_2_gram90_run : box12133_2_gram88_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_2_gram90_run0 :=
  box12133_2_gram90_run0_eq

private def box12133_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram90_run0 0 0 4 8 (74754847457437) false).map Grid.toRows)
private def box12133_2_gram90_left : Option (Grid 12) := box12133_2_gram90_leftRows.map Grid.ofRows
private theorem box12133_2_gram90_left_eq : splitChild? row12133Orientation.signs box12133_2_gram90_run0 0 0 4 8 (74754847457437) false = box12133_2_gram90_left := by decide +kernel

private def box12133_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram90_run0 0 0 4 8 (74754847457437) true).map Grid.toRows)
private def box12133_2_gram90_right : Option (Grid 12) := box12133_2_gram90_rightRows.map Grid.ofRows
private theorem box12133_2_gram90_right_eq : splitChild? row12133Orientation.signs box12133_2_gram90_run0 0 0 4 8 (74754847457437) true = box12133_2_gram90_right := by decide +kernel

private def box12133_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram90_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1ba71b27172b6b7a6ba85b184b243b7a1ba41b5804210b498b198ba85ba84b3849184b0844381a841))).map Grid.toRows)
private def box12133_2_gram91_run0 : Option (Grid 12) := box12133_2_gram91_run0Rows.map Grid.ofRows
private theorem box12133_2_gram91_run0_eq : (box12133_2_gram90_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1ba71b27172b6b7a6ba85b184b243b7a1ba41b5804210b498b198ba85ba84b3849184b0844381a841)) = box12133_2_gram91_run0 := by decide +kernel

private theorem box12133_2_gram91_run : box12133_2_gram90_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b7a6b7a1ba71b27172b6b7a6ba85b184b243b7a1ba41b5804210b498b198ba85ba84b3849184b0844381a841) = box12133_2_gram91_run0 :=
  box12133_2_gram91_run0_eq

def box12133_2_gram91 : Tree 12 := .close 27 0xb3212130321021b772b6b7a6b7a1ba71b27172b6b7a6ba85b184b243b7a1ba41b5804210b498b198ba85ba84b3849184b0844381a841
private theorem box12133_2_gram91_checked : box12133_2_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram90_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram91_run (by decide +kernel)

private def box12133_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram90_right.bind (run row12133Orientation.signs 18 0x218021308210321021b772b6b7a682a5a2b1b7a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_2_gram92_run0 : Option (Grid 12) := box12133_2_gram92_run0Rows.map Grid.ofRows
private theorem box12133_2_gram92_run0_eq : (box12133_2_gram90_right.bind (run row12133Orientation.signs 18 0x218021308210321021b772b6b7a682a5a2b1b7a1b2a1ba41b498b198ba85ba849184a841)) = box12133_2_gram92_run0 := by decide +kernel

private theorem box12133_2_gram92_run : box12133_2_gram90_right.bind (run row12133Orientation.signs 18 0x218021308210321021b772b6b7a682a5a2b1b7a1b2a1ba41b498b198ba85ba849184a841) = box12133_2_gram92_run0 :=
  box12133_2_gram92_run0_eq

def box12133_2_gram92 : Tree 12 := .close 18 0x218021308210321021b772b6b7a682a5a2b1b7a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_2_gram92_checked : box12133_2_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram90_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram92_run (by decide +kernel)

def box12133_2_gram90 : Tree 12 := .split 4 0xb580b08440818031 4 8 (74754847457437) box12133_2_gram91 box12133_2_gram92
private theorem box12133_2_gram90_checked : box12133_2_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram90_run box12133_2_gram90_left_eq box12133_2_gram90_right_eq box12133_2_gram91_checked box12133_2_gram92_checked

def box12133_2_gram88 : Tree 12 := .split 1 0x42a1 1 8 (135742263295922) box12133_2_gram89 box12133_2_gram90
private theorem box12133_2_gram88_checked : box12133_2_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram84_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram88_run box12133_2_gram88_left_eq box12133_2_gram88_right_eq box12133_2_gram89_checked box12133_2_gram90_checked

def box12133_2_gram84 : Tree 12 := .split 5 0xba84b498539893844381 1 10 (39396362540814) box12133_2_gram85 box12133_2_gram88
private theorem box12133_2_gram84_checked : box12133_2_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram62_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram84_run box12133_2_gram84_left_eq box12133_2_gram84_right_eq box12133_2_gram85_checked box12133_2_gram88_checked

def box12133_2_gram62 : Tree 12 := .split 0 0x0 4 8 (55087741612920) box12133_2_gram63 box12133_2_gram84
theorem box12133_2_gram62_checked : box12133_2_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram61_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram62_run box12133_2_gram62_left_eq box12133_2_gram62_right_eq box12133_2_gram63_checked box12133_2_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
