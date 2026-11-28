module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_5_gram70_run : box12133_5_gram69_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram69_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram69_left

private def box12133_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram69_left 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram70_left : Option (Grid 12) := box12133_5_gram70_leftRows.map Grid.ofRows
private theorem box12133_5_gram70_left_eq : splitChild? row12133Orientation.signs box12133_5_gram69_left 0 0 4 8 (57880218239892) false = box12133_5_gram70_left := by decide +kernel

private def box12133_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram69_left 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram70_right : Option (Grid 12) := box12133_5_gram70_rightRows.map Grid.ofRows
private theorem box12133_5_gram70_right_eq : splitChild? row12133Orientation.signs box12133_5_gram69_left 0 0 4 8 (57880218239892) true = box12133_5_gram70_right := by decide +kernel

private def box12133_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram70_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_5_gram71_run0 : Option (Grid 12) := box12133_5_gram71_run0Rows.map Grid.ofRows
private theorem box12133_5_gram71_run0_eq : (box12133_5_gram70_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_5_gram71_run0 := by decide +kernel

private theorem box12133_5_gram71_run : box12133_5_gram70_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_5_gram71_run0 :=
  box12133_5_gram71_run0_eq

private def box12133_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram71_run0 0 0 1 10 (42361172280489) false).map Grid.toRows)
private def box12133_5_gram71_left : Option (Grid 12) := box12133_5_gram71_leftRows.map Grid.ofRows
private theorem box12133_5_gram71_left_eq : splitChild? row12133Orientation.signs box12133_5_gram71_run0 0 0 1 10 (42361172280489) false = box12133_5_gram71_left := by decide +kernel

private def box12133_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram71_run0 0 0 1 10 (42361172280489) true).map Grid.toRows)
private def box12133_5_gram71_right : Option (Grid 12) := box12133_5_gram71_rightRows.map Grid.ofRows
private theorem box12133_5_gram71_right_eq : splitChild? row12133Orientation.signs box12133_5_gram71_run0 0 0 1 10 (42361172280489) true = box12133_5_gram71_right := by decide +kernel

private def box12133_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram71_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram72_run0 : Option (Grid 12) := box12133_5_gram72_run0Rows.map Grid.ofRows
private theorem box12133_5_gram72_run0_eq : (box12133_5_gram71_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram72_run0 := by decide +kernel

private theorem box12133_5_gram72_run : box12133_5_gram71_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram72_run0 :=
  box12133_5_gram72_run0_eq

private def box12133_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram72_run0 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram72_left : Option (Grid 12) := box12133_5_gram72_leftRows.map Grid.ofRows
private theorem box12133_5_gram72_left_eq : splitChild? row12133Orientation.signs box12133_5_gram72_run0 0 0 1 8 (137568341385063) false = box12133_5_gram72_left := by decide +kernel

private def box12133_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram72_run0 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram72_right : Option (Grid 12) := box12133_5_gram72_rightRows.map Grid.ofRows
private theorem box12133_5_gram72_right_eq : splitChild? row12133Orientation.signs box12133_5_gram72_run0 0 0 1 8 (137568341385063) true = box12133_5_gram72_right := by decide +kernel

private def box12133_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram72_left.bind (run row12133Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210438140818031))).map Grid.toRows)
private def box12133_5_gram73_run0 : Option (Grid 12) := box12133_5_gram73_run0Rows.map Grid.ofRows
private theorem box12133_5_gram73_run0_eq : (box12133_5_gram72_left.bind (run row12133Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210438140818031)) = box12133_5_gram73_run0 := by decide +kernel

private theorem box12133_5_gram73_run : box12133_5_gram72_left.bind (run row12133Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210438140818031) = box12133_5_gram73_run0 :=
  box12133_5_gram73_run0_eq

private def box12133_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram73_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram73_left : Option (Grid 12) := box12133_5_gram73_leftRows.map Grid.ofRows
private theorem box12133_5_gram73_left_eq : splitChild? row12133Orientation.signs box12133_5_gram73_run0 0 0 4 8 (38431886238789) false = box12133_5_gram73_left := by decide +kernel

private def box12133_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram73_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram73_right : Option (Grid 12) := box12133_5_gram73_rightRows.map Grid.ofRows
private theorem box12133_5_gram73_right_eq : splitChild? row12133Orientation.signs box12133_5_gram73_run0 0 0 4 8 (38431886238789) true = box12133_5_gram73_right := by decide +kernel

private def box12133_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram73_left.bind (run row12133Orientation.signs 20 0x42b3824032404210213042b3324042102130b3989381b7313240b498b1989384918442a143814081))).map Grid.toRows)
private def box12133_5_gram74_run0 : Option (Grid 12) := box12133_5_gram74_run0Rows.map Grid.ofRows
private theorem box12133_5_gram74_run0_eq : (box12133_5_gram73_left.bind (run row12133Orientation.signs 20 0x42b3824032404210213042b3324042102130b3989381b7313240b498b1989384918442a143814081)) = box12133_5_gram74_run0 := by decide +kernel

private theorem box12133_5_gram74_run : box12133_5_gram73_left.bind (run row12133Orientation.signs 20 0x42b3824032404210213042b3324042102130b3989381b7313240b498b1989384918442a143814081) = box12133_5_gram74_run0 :=
  box12133_5_gram74_run0_eq

private def box12133_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram74_run0 0 0 1 10 (30672363259087) false).map Grid.toRows)
private def box12133_5_gram74_left : Option (Grid 12) := box12133_5_gram74_leftRows.map Grid.ofRows
private theorem box12133_5_gram74_left_eq : splitChild? row12133Orientation.signs box12133_5_gram74_run0 0 0 1 10 (30672363259087) false = box12133_5_gram74_left := by decide +kernel

private def box12133_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram74_run0 0 0 1 10 (30672363259087) true).map Grid.toRows)
private def box12133_5_gram74_right : Option (Grid 12) := box12133_5_gram74_rightRows.map Grid.ofRows
private theorem box12133_5_gram74_right_eq : splitChild? row12133Orientation.signs box12133_5_gram74_run0 0 0 1 10 (30672363259087) true = box12133_5_gram74_right := by decide +kernel

private def box12133_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram74_left.bind (run row12133Orientation.signs 13 0x21a772b6a285b7a1ba71a87187b1b7a1ba81ba41a841b2312140))).map Grid.toRows)
private def box12133_5_gram75_run0 : Option (Grid 12) := box12133_5_gram75_run0Rows.map Grid.ofRows
private theorem box12133_5_gram75_run0_eq : (box12133_5_gram74_left.bind (run row12133Orientation.signs 13 0x21a772b6a285b7a1ba71a87187b1b7a1ba81ba41a841b2312140)) = box12133_5_gram75_run0 := by decide +kernel

private theorem box12133_5_gram75_run : box12133_5_gram74_left.bind (run row12133Orientation.signs 13 0x21a772b6a285b7a1ba71a87187b1b7a1ba81ba41a841b2312140) = box12133_5_gram75_run0 :=
  box12133_5_gram75_run0_eq

def box12133_5_gram75 : Tree 12 := .close 13 0x21a772b6a285b7a1ba71a87187b1b7a1ba81ba41a841b2312140
private theorem box12133_5_gram75_checked : box12133_5_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram75_run (by decide +kernel)

private def box12133_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram74_right.bind (run row12133Orientation.signs 17 0xb172b76272b1b2a172a1ba71a271b72172b6a285b7a1ba81ba41a841b23121402130))).map Grid.toRows)
private def box12133_5_gram76_run0 : Option (Grid 12) := box12133_5_gram76_run0Rows.map Grid.ofRows
private theorem box12133_5_gram76_run0_eq : (box12133_5_gram74_right.bind (run row12133Orientation.signs 17 0xb172b76272b1b2a172a1ba71a271b72172b6a285b7a1ba81ba41a841b23121402130)) = box12133_5_gram76_run0 := by decide +kernel

private theorem box12133_5_gram76_run : box12133_5_gram74_right.bind (run row12133Orientation.signs 17 0xb172b76272b1b2a172a1ba71a271b72172b6a285b7a1ba81ba41a841b23121402130) = box12133_5_gram76_run0 :=
  box12133_5_gram76_run0_eq

def box12133_5_gram76 : Tree 12 := .close 17 0xb172b76272b1b2a172a1ba71a271b72172b6a285b7a1ba81ba41a841b23121402130
private theorem box12133_5_gram76_checked : box12133_5_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram76_run (by decide +kernel)

def box12133_5_gram74 : Tree 12 := .split 20 0x42b3824032404210213042b3324042102130b3989381b7313240b498b1989384918442a143814081 1 10 (30672363259087) box12133_5_gram75 box12133_5_gram76
private theorem box12133_5_gram74_checked : box12133_5_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram74_run box12133_5_gram74_left_eq box12133_5_gram74_right_eq box12133_5_gram75_checked box12133_5_gram76_checked

private def box12133_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram73_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_5_gram77_run0 : Option (Grid 12) := box12133_5_gram77_run0Rows.map Grid.ofRows
private theorem box12133_5_gram77_run0_eq : (box12133_5_gram73_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130)) = box12133_5_gram77_run0 := by decide +kernel

private theorem box12133_5_gram77_run : box12133_5_gram73_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130) = box12133_5_gram77_run0 :=
  box12133_5_gram77_run0_eq

def box12133_5_gram77 : Tree 12 := .close 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_5_gram77_checked : box12133_5_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram77_run (by decide +kernel)

def box12133_5_gram73 : Tree 12 := .split 20 0x32404210213032404210213032404210213032404210213032404210213032404210438140818031 4 8 (38431886238789) box12133_5_gram74 box12133_5_gram77
private theorem box12133_5_gram73_checked : box12133_5_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram73_run box12133_5_gram73_left_eq box12133_5_gram73_right_eq box12133_5_gram74_checked box12133_5_gram77_checked

private def box12133_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram72_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_5_gram78_run0 : Option (Grid 12) := box12133_5_gram78_run0Rows.map Grid.ofRows
private theorem box12133_5_gram78_run0_eq : (box12133_5_gram72_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_5_gram78_run0 := by decide +kernel

private theorem box12133_5_gram78_run : box12133_5_gram72_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_5_gram78_run0 :=
  box12133_5_gram78_run0_eq

private def box12133_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram78_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram78_left : Option (Grid 12) := box12133_5_gram78_leftRows.map Grid.ofRows
private theorem box12133_5_gram78_left_eq : splitChild? row12133Orientation.signs box12133_5_gram78_run0 0 0 4 8 (38431886238789) false = box12133_5_gram78_left := by decide +kernel

private def box12133_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram78_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram78_right : Option (Grid 12) := box12133_5_gram78_rightRows.map Grid.ofRows
private theorem box12133_5_gram78_right_eq : splitChild? row12133Orientation.signs box12133_5_gram78_run0 0 0 4 8 (38431886238789) true = box12133_5_gram78_right := by decide +kernel

private def box12133_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram78_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381))).map Grid.toRows)
private def box12133_5_gram79_run0 : Option (Grid 12) := box12133_5_gram79_run0Rows.map Grid.ofRows
private theorem box12133_5_gram79_run0_eq : (box12133_5_gram78_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381)) = box12133_5_gram79_run0 := by decide +kernel

private theorem box12133_5_gram79_run : box12133_5_gram78_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381) = box12133_5_gram79_run0 :=
  box12133_5_gram79_run0_eq

private def box12133_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram79_run0 0 0 1 10 (30672363259087) false).map Grid.toRows)
private def box12133_5_gram79_left : Option (Grid 12) := box12133_5_gram79_leftRows.map Grid.ofRows
private theorem box12133_5_gram79_left_eq : splitChild? row12133Orientation.signs box12133_5_gram79_run0 0 0 1 10 (30672363259087) false = box12133_5_gram79_left := by decide +kernel

private def box12133_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram79_run0 0 0 1 10 (30672363259087) true).map Grid.toRows)
private def box12133_5_gram79_right : Option (Grid 12) := box12133_5_gram79_rightRows.map Grid.ofRows
private theorem box12133_5_gram79_right_eq : splitChild? row12133Orientation.signs box12133_5_gram79_run0 0 0 1 10 (30672363259087) true = box12133_5_gram79_right := by decide +kernel

private def box12133_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram79_left.bind (run row12133Orientation.signs 20 0xb062b2312130321021b7b7a6607272b6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841))).map Grid.toRows)
private def box12133_5_gram80_run0 : Option (Grid 12) := box12133_5_gram80_run0Rows.map Grid.ofRows
private theorem box12133_5_gram80_run0_eq : (box12133_5_gram79_left.bind (run row12133Orientation.signs 20 0xb062b2312130321021b7b7a6607272b6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841)) = box12133_5_gram80_run0 := by decide +kernel

private theorem box12133_5_gram80_run : box12133_5_gram79_left.bind (run row12133Orientation.signs 20 0xb062b2312130321021b7b7a6607272b6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841) = box12133_5_gram80_run0 :=
  box12133_5_gram80_run0_eq

def box12133_5_gram80 : Tree 12 := .close 20 0xb062b2312130321021b7b7a6607272b6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841
private theorem box12133_5_gram80_checked : box12133_5_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram80_run (by decide +kernel)

private def box12133_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram79_right.bind (run row12133Orientation.signs 20 0x3120217572b6b7a175a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841))).map Grid.toRows)
private def box12133_5_gram81_run0 : Option (Grid 12) := box12133_5_gram81_run0Rows.map Grid.ofRows
private theorem box12133_5_gram81_run0_eq : (box12133_5_gram79_right.bind (run row12133Orientation.signs 20 0x3120217572b6b7a175a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841)) = box12133_5_gram81_run0 := by decide +kernel

private theorem box12133_5_gram81_run : box12133_5_gram79_right.bind (run row12133Orientation.signs 20 0x3120217572b6b7a175a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841) = box12133_5_gram81_run0 :=
  box12133_5_gram81_run0_eq

def box12133_5_gram81 : Tree 12 := .close 20 0x3120217572b6b7a175a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841
private theorem box12133_5_gram81_checked : box12133_5_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram81_run (by decide +kernel)

def box12133_5_gram79 : Tree 12 := .split 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381 1 10 (30672363259087) box12133_5_gram80 box12133_5_gram81
private theorem box12133_5_gram79_checked : box12133_5_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram79_run box12133_5_gram79_left_eq box12133_5_gram79_right_eq box12133_5_gram80_checked box12133_5_gram81_checked

private def box12133_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram78_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081))).map Grid.toRows)
private def box12133_5_gram82_run0 : Option (Grid 12) := box12133_5_gram82_run0Rows.map Grid.ofRows
private theorem box12133_5_gram82_run0_eq : (box12133_5_gram78_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081)) = box12133_5_gram82_run0 := by decide +kernel

private theorem box12133_5_gram82_run : box12133_5_gram78_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081) = box12133_5_gram82_run0 :=
  box12133_5_gram82_run0_eq

private def box12133_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram82_run0 0 0 1 10 (30672363259087) false).map Grid.toRows)
private def box12133_5_gram82_left : Option (Grid 12) := box12133_5_gram82_leftRows.map Grid.ofRows
private theorem box12133_5_gram82_left_eq : splitChild? row12133Orientation.signs box12133_5_gram82_run0 0 0 1 10 (30672363259087) false = box12133_5_gram82_left := by decide +kernel

private def box12133_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram82_run0 0 0 1 10 (30672363259087) true).map Grid.toRows)
private def box12133_5_gram82_right : Option (Grid 12) := box12133_5_gram82_rightRows.map Grid.ofRows
private theorem box12133_5_gram82_right_eq : splitChild? row12133Orientation.signs box12133_5_gram82_run0 0 0 1 10 (30672363259087) true = box12133_5_gram82_right := by decide +kernel

private def box12133_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram82_left.bind (run row12133Orientation.signs 32 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a187a1a871b271a27172b6b7a6ba8587b3b7a1b5a175a1b271a6b7518772b6ba8587b3b7a1b5a1b2a1ba71a871a210ba85ba8487b3b7a175a1a871ba41a841a041))).map Grid.toRows)
private def box12133_5_gram83_run0 : Option (Grid 12) := box12133_5_gram83_run0Rows.map Grid.ofRows
private theorem box12133_5_gram83_run0_eq : (box12133_5_gram82_left.bind (run row12133Orientation.signs 32 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a187a1a871b271a27172b6b7a6ba8587b3b7a1b5a175a1b271a6b7518772b6ba8587b3b7a1b5a1b2a1ba71a871a210ba85ba8487b3b7a175a1a871ba41a841a041)) = box12133_5_gram83_run0 := by decide +kernel

private def box12133_5_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram83_run0.bind (run row12133Orientation.signs 16 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a1))).map Grid.toRows)
private def box12133_5_gram83_run32 : Option (Grid 12) := box12133_5_gram83_run32Rows.map Grid.ofRows
private theorem box12133_5_gram83_run32_eq : (box12133_5_gram83_run0.bind (run row12133Orientation.signs 16 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a1)) = box12133_5_gram83_run32 := by decide +kernel

private theorem box12133_5_gram83_run : box12133_5_gram82_left.bind (run row12133Orientation.signs 48 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a187a1a871b271a27172b6b7a6ba8587b3b7a1b5a175a1b271a6b7518772b6ba8587b3b7a1b5a1b2a1ba71a871a210ba85ba8487b3b7a175a1a871ba41a841a041) = box12133_5_gram83_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a187a1a871b271a27172b6b7a6ba8587b3b7a1b5a175a1b271a6b7518772b6ba8587b3b7a1b5a1b2a1ba71a871a210ba85ba8487b3b7a175a1a871ba41a841a041 box12133_5_gram83_run0_eq (box12133_5_gram83_run32_eq)

def box12133_5_gram83 : Tree 12 := .close 48 0x8210218772b6b27672858275b7a175a1b2a18271a251518772b682a5ba85b7a187a1a871b271a27172b6b7a6ba8587b3b7a1b5a175a1b271a6b7518772b6ba8587b3b7a1b5a1b2a1ba71a871a210ba85ba8487b3b7a175a1a871ba41a841a041
private theorem box12133_5_gram83_checked : box12133_5_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram83_run (by decide +kernel)

private def box12133_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram82_right.bind (run row12133Orientation.signs 25 0x75212130321072b621a551a475a1b2a1a271a25154b872b651a4b7a1b5a1b2a154b8ba85b5a1ba71a251ba8551a4ba84a841))).map Grid.toRows)
private def box12133_5_gram84_run0 : Option (Grid 12) := box12133_5_gram84_run0Rows.map Grid.ofRows
private theorem box12133_5_gram84_run0_eq : (box12133_5_gram82_right.bind (run row12133Orientation.signs 25 0x75212130321072b621a551a475a1b2a1a271a25154b872b651a4b7a1b5a1b2a154b8ba85b5a1ba71a251ba8551a4ba84a841)) = box12133_5_gram84_run0 := by decide +kernel

private theorem box12133_5_gram84_run : box12133_5_gram82_right.bind (run row12133Orientation.signs 25 0x75212130321072b621a551a475a1b2a1a271a25154b872b651a4b7a1b5a1b2a154b8ba85b5a1ba71a251ba8551a4ba84a841) = box12133_5_gram84_run0 :=
  box12133_5_gram84_run0_eq

def box12133_5_gram84 : Tree 12 := .close 25 0x75212130321072b621a551a475a1b2a1a271a25154b872b651a4b7a1b5a1b2a154b8ba85b5a1ba71a251ba8551a4ba84a841
private theorem box12133_5_gram84_checked : box12133_5_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram84_run (by decide +kernel)

def box12133_5_gram82 : Tree 12 := .split 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081 1 10 (30672363259087) box12133_5_gram83 box12133_5_gram84
private theorem box12133_5_gram82_checked : box12133_5_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram82_run box12133_5_gram82_left_eq box12133_5_gram82_right_eq box12133_5_gram83_checked box12133_5_gram84_checked

def box12133_5_gram78 : Tree 12 := .split 1 0x8031 4 8 (38431886238789) box12133_5_gram79 box12133_5_gram82
private theorem box12133_5_gram78_checked : box12133_5_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram72_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram78_run box12133_5_gram78_left_eq box12133_5_gram78_right_eq box12133_5_gram79_checked box12133_5_gram82_checked

def box12133_5_gram72 : Tree 12 := .split 1 0x42a1 1 8 (137568341385063) box12133_5_gram73 box12133_5_gram78
private theorem box12133_5_gram72_checked : box12133_5_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram72_run box12133_5_gram72_left_eq box12133_5_gram72_right_eq box12133_5_gram73_checked box12133_5_gram78_checked

private theorem box12133_5_gram85_run : box12133_5_gram71_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram71_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram71_right

private def box12133_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram71_right 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram85_left : Option (Grid 12) := box12133_5_gram85_leftRows.map Grid.ofRows
private theorem box12133_5_gram85_left_eq : splitChild? row12133Orientation.signs box12133_5_gram71_right 0 0 1 8 (137568341385063) false = box12133_5_gram85_left := by decide +kernel

private def box12133_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram71_right 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram85_right : Option (Grid 12) := box12133_5_gram85_rightRows.map Grid.ofRows
private theorem box12133_5_gram85_right_eq : splitChild? row12133Orientation.signs box12133_5_gram71_right 0 0 1 8 (137568341385063) true = box12133_5_gram85_right := by decide +kernel

private def box12133_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram85_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_5_gram86_run0 : Option (Grid 12) := box12133_5_gram86_run0Rows.map Grid.ofRows
private theorem box12133_5_gram86_run0_eq : (box12133_5_gram85_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_5_gram86_run0 := by decide +kernel

private theorem box12133_5_gram86_run : box12133_5_gram85_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_5_gram86_run0 :=
  box12133_5_gram86_run0_eq

private def box12133_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram86_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram86_left : Option (Grid 12) := box12133_5_gram86_leftRows.map Grid.ofRows
private theorem box12133_5_gram86_left_eq : splitChild? row12133Orientation.signs box12133_5_gram86_run0 0 0 4 8 (38431886238789) false = box12133_5_gram86_left := by decide +kernel

private def box12133_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram86_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram86_right : Option (Grid 12) := box12133_5_gram86_rightRows.map Grid.ofRows
private theorem box12133_5_gram86_right_eq : splitChild? row12133Orientation.signs box12133_5_gram86_run0 0 0 4 8 (38431886238789) true = box12133_5_gram86_right := by decide +kernel

private def box12133_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram86_left.bind (run row12133Orientation.signs 27 0x324042a12130324042a12130324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841))).map Grid.toRows)
private def box12133_5_gram87_run0 : Option (Grid 12) := box12133_5_gram87_run0Rows.map Grid.ofRows
private theorem box12133_5_gram87_run0_eq : (box12133_5_gram86_left.bind (run row12133Orientation.signs 27 0x324042a12130324042a12130324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841)) = box12133_5_gram87_run0 := by decide +kernel

private theorem box12133_5_gram87_run : box12133_5_gram86_left.bind (run row12133Orientation.signs 27 0x324042a12130324042a12130324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841) = box12133_5_gram87_run0 :=
  box12133_5_gram87_run0_eq

private def box12133_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram87_run0 0 0 1 10 (54049981301890) false).map Grid.toRows)
private def box12133_5_gram87_left : Option (Grid 12) := box12133_5_gram87_leftRows.map Grid.ofRows
private theorem box12133_5_gram87_left_eq : splitChild? row12133Orientation.signs box12133_5_gram87_run0 0 0 1 10 (54049981301890) false = box12133_5_gram87_left := by decide +kernel

private def box12133_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram87_run0 0 0 1 10 (54049981301890) true).map Grid.toRows)
private def box12133_5_gram87_right : Option (Grid 12) := box12133_5_gram87_rightRows.map Grid.ofRows
private theorem box12133_5_gram87_right_eq : splitChild? row12133Orientation.signs box12133_5_gram87_run0 0 0 1 10 (54049981301890) true = box12133_5_gram87_right := by decide +kernel

private def box12133_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram87_left.bind (run row12133Orientation.signs 32 0xba2121802130321021ba82a5ba85a285b5a1a2718240421021b772b6ba85b7a1b5a1b2a142a12130ba85a285b5a182403240421051a9ba85b5a142a1ba71a941a8412130))).map Grid.toRows)
private def box12133_5_gram88_run0 : Option (Grid 12) := box12133_5_gram88_run0Rows.map Grid.ofRows
private theorem box12133_5_gram88_run0_eq : (box12133_5_gram87_left.bind (run row12133Orientation.signs 32 0xba2121802130321021ba82a5ba85a285b5a1a2718240421021b772b6ba85b7a1b5a1b2a142a12130ba85a285b5a182403240421051a9ba85b5a142a1ba71a941a8412130)) = box12133_5_gram88_run0 := by decide +kernel

private def box12133_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram88_run0.bind (run row12133Orientation.signs 2 0xba212180))).map Grid.toRows)
private def box12133_5_gram88_run32 : Option (Grid 12) := box12133_5_gram88_run32Rows.map Grid.ofRows
private theorem box12133_5_gram88_run32_eq : (box12133_5_gram88_run0.bind (run row12133Orientation.signs 2 0xba212180)) = box12133_5_gram88_run32 := by decide +kernel

private theorem box12133_5_gram88_run : box12133_5_gram87_left.bind (run row12133Orientation.signs 34 0xba2121802130321021ba82a5ba85a285b5a1a2718240421021b772b6ba85b7a1b5a1b2a142a12130ba85a285b5a182403240421051a9ba85b5a142a1ba71a941a8412130) = box12133_5_gram88_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xba2121802130321021ba82a5ba85a285b5a1a2718240421021b772b6ba85b7a1b5a1b2a142a12130ba85a285b5a182403240421051a9ba85b5a142a1ba71a941a8412130 box12133_5_gram88_run0_eq (box12133_5_gram88_run32_eq)

def box12133_5_gram88 : Tree 12 := .close 34 0xba2121802130321021ba82a5ba85a285b5a1a2718240421021b772b6ba85b7a1b5a1b2a142a12130ba85a285b5a182403240421051a9ba85b5a142a1ba71a941a8412130
private theorem box12133_5_gram88_checked : box12133_5_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram88_run (by decide +kernel)

private def box12133_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram87_right.bind (run row12133Orientation.signs 2 0xa941a041))).map Grid.toRows)
private def box12133_5_gram89_run0 : Option (Grid 12) := box12133_5_gram89_run0Rows.map Grid.ofRows
private theorem box12133_5_gram89_run0_eq : (box12133_5_gram87_right.bind (run row12133Orientation.signs 2 0xa941a041)) = box12133_5_gram89_run0 := by decide +kernel

private theorem box12133_5_gram89_run : box12133_5_gram87_right.bind (run row12133Orientation.signs 2 0xa941a041) = box12133_5_gram89_run0 :=
  box12133_5_gram89_run0_eq

private def box12133_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram89_run0 0 0 1 8 (126162315185888) false).map Grid.toRows)
private def box12133_5_gram89_left : Option (Grid 12) := box12133_5_gram89_leftRows.map Grid.ofRows
private theorem box12133_5_gram89_left_eq : splitChild? row12133Orientation.signs box12133_5_gram89_run0 0 0 1 8 (126162315185888) false = box12133_5_gram89_left := by decide +kernel

private def box12133_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram89_run0 0 0 1 8 (126162315185888) true).map Grid.toRows)
private def box12133_5_gram89_right : Option (Grid 12) := box12133_5_gram89_rightRows.map Grid.ofRows
private theorem box12133_5_gram89_right_eq : splitChild? row12133Orientation.signs box12133_5_gram89_run0 0 0 1 8 (126162315185888) true = box12133_5_gram89_right := by decide +kernel

private def box12133_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram89_left.bind (run row12133Orientation.signs 19 0x312021baba85a285b5a1ba81a8908240421051b8b19882a5908442a1a08190814081a8418031))).map Grid.toRows)
private def box12133_5_gram90_run0 : Option (Grid 12) := box12133_5_gram90_run0Rows.map Grid.ofRows
private theorem box12133_5_gram90_run0_eq : (box12133_5_gram89_left.bind (run row12133Orientation.signs 19 0x312021baba85a285b5a1ba81a8908240421051b8b19882a5908442a1a08190814081a8418031)) = box12133_5_gram90_run0 := by decide +kernel

private theorem box12133_5_gram90_run : box12133_5_gram89_left.bind (run row12133Orientation.signs 19 0x312021baba85a285b5a1ba81a8908240421051b8b19882a5908442a1a08190814081a8418031) = box12133_5_gram90_run0 :=
  box12133_5_gram90_run0_eq

def box12133_5_gram90 : Tree 12 := .close 19 0x312021baba85a285b5a1ba81a8908240421051b8b19882a5908442a1a08190814081a8418031
private theorem box12133_5_gram90_checked : box12133_5_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram90_run (by decide +kernel)

private def box12133_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram89_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a1ba81a25151a950a951b8b198b098509891849084a08190814081a8418031))).map Grid.toRows)
private def box12133_5_gram91_run0 : Option (Grid 12) := box12133_5_gram91_run0Rows.map Grid.ofRows
private theorem box12133_5_gram91_run0_eq : (box12133_5_gram89_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a1ba81a25151a950a951b8b198b098509891849084a08190814081a8418031)) = box12133_5_gram91_run0 := by decide +kernel

private theorem box12133_5_gram91_run : box12133_5_gram89_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a1ba81a25151a950a951b8b198b098509891849084a08190814081a8418031) = box12133_5_gram91_run0 :=
  box12133_5_gram91_run0_eq

def box12133_5_gram91 : Tree 12 := .close 18 0xb052b5a1b2a1ba81a25151a950a951b8b198b098509891849084a08190814081a8418031
private theorem box12133_5_gram91_checked : box12133_5_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram91_run (by decide +kernel)

def box12133_5_gram89 : Tree 12 := .split 2 0xa941a041 1 8 (126162315185888) box12133_5_gram90 box12133_5_gram91
private theorem box12133_5_gram89_checked : box12133_5_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram89_run box12133_5_gram89_left_eq box12133_5_gram89_right_eq box12133_5_gram90_checked box12133_5_gram91_checked

def box12133_5_gram87 : Tree 12 := .split 27 0x324042a12130324042a12130324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841 1 10 (54049981301890) box12133_5_gram88 box12133_5_gram89
private theorem box12133_5_gram87_checked : box12133_5_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram87_run box12133_5_gram87_left_eq box12133_5_gram87_right_eq box12133_5_gram88_checked box12133_5_gram89_checked

private def box12133_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram86_right.bind (run row12133Orientation.signs 13 0xb08440b3b06260b3b243b384b08432404210b49842a143814081))).map Grid.toRows)
private def box12133_5_gram92_run0 : Option (Grid 12) := box12133_5_gram92_run0Rows.map Grid.ofRows
private theorem box12133_5_gram92_run0_eq : (box12133_5_gram86_right.bind (run row12133Orientation.signs 13 0xb08440b3b06260b3b243b384b08432404210b49842a143814081)) = box12133_5_gram92_run0 := by decide +kernel

private theorem box12133_5_gram92_run : box12133_5_gram86_right.bind (run row12133Orientation.signs 13 0xb08440b3b06260b3b243b384b08432404210b49842a143814081) = box12133_5_gram92_run0 :=
  box12133_5_gram92_run0_eq

def box12133_5_gram92 : Tree 12 := .close 13 0xb08440b3b06260b3b243b384b08432404210b49842a143814081
private theorem box12133_5_gram92_checked : box12133_5_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram86_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram92_run (by decide +kernel)

def box12133_5_gram86 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (38431886238789) box12133_5_gram87 box12133_5_gram92
private theorem box12133_5_gram86_checked : box12133_5_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram86_run box12133_5_gram86_left_eq box12133_5_gram86_right_eq box12133_5_gram87_checked box12133_5_gram92_checked

private def box12133_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram85_right.bind (run row12133Orientation.signs 7 0x90819031b1989384918443818031))).map Grid.toRows)
private def box12133_5_gram93_run0 : Option (Grid 12) := box12133_5_gram93_run0Rows.map Grid.ofRows
private theorem box12133_5_gram93_run0_eq : (box12133_5_gram85_right.bind (run row12133Orientation.signs 7 0x90819031b1989384918443818031)) = box12133_5_gram93_run0 := by decide +kernel

private theorem box12133_5_gram93_run : box12133_5_gram85_right.bind (run row12133Orientation.signs 7 0x90819031b1989384918443818031) = box12133_5_gram93_run0 :=
  box12133_5_gram93_run0_eq

private def box12133_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram93_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram93_left : Option (Grid 12) := box12133_5_gram93_leftRows.map Grid.ofRows
private theorem box12133_5_gram93_left_eq : splitChild? row12133Orientation.signs box12133_5_gram93_run0 0 0 4 8 (38431886238789) false = box12133_5_gram93_left := by decide +kernel

private def box12133_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram93_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram93_right : Option (Grid 12) := box12133_5_gram93_rightRows.map Grid.ofRows
private theorem box12133_5_gram93_right_eq : splitChild? row12133Orientation.signs box12133_5_gram93_run0 0 0 4 8 (38431886238789) true = box12133_5_gram93_right := by decide +kernel

private def box12133_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram93_left.bind (run row12133Orientation.signs 27 0xb5a1ba85b5a1ba85b58051a9509851a45183b03154b8b3985398b4819381ba71a941b731b580b198b098938491849084ba814081a841))).map Grid.toRows)
private def box12133_5_gram94_run0 : Option (Grid 12) := box12133_5_gram94_run0Rows.map Grid.ofRows
private theorem box12133_5_gram94_run0_eq : (box12133_5_gram93_left.bind (run row12133Orientation.signs 27 0xb5a1ba85b5a1ba85b58051a9509851a45183b03154b8b3985398b4819381ba71a941b731b580b198b098938491849084ba814081a841)) = box12133_5_gram94_run0 := by decide +kernel

private theorem box12133_5_gram94_run : box12133_5_gram93_left.bind (run row12133Orientation.signs 27 0xb5a1ba85b5a1ba85b58051a9509851a45183b03154b8b3985398b4819381ba71a941b731b580b198b098938491849084ba814081a841) = box12133_5_gram94_run0 :=
  box12133_5_gram94_run0_eq

private def box12133_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram94_run0 0 0 1 10 (54049981301890) false).map Grid.toRows)
private def box12133_5_gram94_left : Option (Grid 12) := box12133_5_gram94_leftRows.map Grid.ofRows
private theorem box12133_5_gram94_left_eq : splitChild? row12133Orientation.signs box12133_5_gram94_run0 0 0 1 10 (54049981301890) false = box12133_5_gram94_left := by decide +kernel

private def box12133_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram94_run0 0 0 1 10 (54049981301890) true).map Grid.toRows)
private def box12133_5_gram94_right : Option (Grid 12) := box12133_5_gram94_rightRows.map Grid.ofRows
private theorem box12133_5_gram94_right_eq : splitChild? row12133Orientation.signs box12133_5_gram94_run0 0 0 1 10 (54049981301890) true = box12133_5_gram94_right := by decide +kernel

private def box12133_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram94_left.bind (run row12133Orientation.signs 25 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba51a972b6ba85b7a1b5a175a1b2a1ba71ba51a251a941))).map Grid.toRows)
private def box12133_5_gram95_run0 : Option (Grid 12) := box12133_5_gram95_run0Rows.map Grid.ofRows
private theorem box12133_5_gram95_run0_eq : (box12133_5_gram94_left.bind (run row12133Orientation.signs 25 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba51a972b6ba85b7a1b5a175a1b2a1ba71ba51a251a941)) = box12133_5_gram95_run0 := by decide +kernel

private theorem box12133_5_gram95_run : box12133_5_gram94_left.bind (run row12133Orientation.signs 25 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba51a972b6ba85b7a1b5a175a1b2a1ba71ba51a251a941) = box12133_5_gram95_run0 :=
  box12133_5_gram95_run0_eq

def box12133_5_gram95 : Tree 12 := .close 25 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba51a972b6ba85b7a1b5a175a1b2a1ba71ba51a251a941
private theorem box12133_5_gram95_checked : box12133_5_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram94_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram95_run (by decide +kernel)

private def box12133_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram94_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041))).map Grid.toRows)
private def box12133_5_gram96_run0 : Option (Grid 12) := box12133_5_gram96_run0Rows.map Grid.ofRows
private theorem box12133_5_gram96_run0_eq : (box12133_5_gram94_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041)) = box12133_5_gram96_run0 := by decide +kernel

private theorem box12133_5_gram96_run : box12133_5_gram94_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041) = box12133_5_gram96_run0 :=
  box12133_5_gram96_run0_eq

def box12133_5_gram96 : Tree 12 := .close 16 0xb052b2a1b581a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041
private theorem box12133_5_gram96_checked : box12133_5_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram94_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram96_run (by decide +kernel)

def box12133_5_gram94 : Tree 12 := .split 27 0xb5a1ba85b5a1ba85b58051a9509851a45183b03154b8b3985398b4819381ba71a941b731b580b198b098938491849084ba814081a841 1 10 (54049981301890) box12133_5_gram95 box12133_5_gram96
private theorem box12133_5_gram94_checked : box12133_5_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram94_run box12133_5_gram94_left_eq box12133_5_gram94_right_eq box12133_5_gram95_checked box12133_5_gram96_checked

private def box12133_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram93_right.bind (run row12133Orientation.signs 16 0x54b8b5a151a454b8ba85b580ba84b184b0845183b4985398938443814081a841))).map Grid.toRows)
private def box12133_5_gram97_run0 : Option (Grid 12) := box12133_5_gram97_run0Rows.map Grid.ofRows
private theorem box12133_5_gram97_run0_eq : (box12133_5_gram93_right.bind (run row12133Orientation.signs 16 0x54b8b5a151a454b8ba85b580ba84b184b0845183b4985398938443814081a841)) = box12133_5_gram97_run0 := by decide +kernel

private theorem box12133_5_gram97_run : box12133_5_gram93_right.bind (run row12133Orientation.signs 16 0x54b8b5a151a454b8ba85b580ba84b184b0845183b4985398938443814081a841) = box12133_5_gram97_run0 :=
  box12133_5_gram97_run0_eq

private def box12133_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram97_run0 0 0 1 10 (54049981301890) false).map Grid.toRows)
private def box12133_5_gram97_left : Option (Grid 12) := box12133_5_gram97_leftRows.map Grid.ofRows
private theorem box12133_5_gram97_left_eq : splitChild? row12133Orientation.signs box12133_5_gram97_run0 0 0 1 10 (54049981301890) false = box12133_5_gram97_left := by decide +kernel

private def box12133_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram97_run0 0 0 1 10 (54049981301890) true).map Grid.toRows)
private def box12133_5_gram97_right : Option (Grid 12) := box12133_5_gram97_rightRows.map Grid.ofRows
private theorem box12133_5_gram97_right_eq : splitChild? row12133Orientation.signs box12133_5_gram97_run0 0 0 1 10 (54049981301890) true = box12133_5_gram97_right := by decide +kernel

private def box12133_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram97_left.bind (run row12133Orientation.signs 11 0xa152a2b12130321021baba8551a4b5a1a251ba41a841))).map Grid.toRows)
private def box12133_5_gram98_run0 : Option (Grid 12) := box12133_5_gram98_run0Rows.map Grid.ofRows
private theorem box12133_5_gram98_run0_eq : (box12133_5_gram97_left.bind (run row12133Orientation.signs 11 0xa152a2b12130321021baba8551a4b5a1a251ba41a841)) = box12133_5_gram98_run0 := by decide +kernel

private theorem box12133_5_gram98_run : box12133_5_gram97_left.bind (run row12133Orientation.signs 11 0xa152a2b12130321021baba8551a4b5a1a251ba41a841) = box12133_5_gram98_run0 :=
  box12133_5_gram98_run0_eq

def box12133_5_gram98 : Tree 12 := .close 11 0xa152a2b12130321021baba8551a4b5a1a251ba41a841
private theorem box12133_5_gram98_checked : box12133_5_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram98_run (by decide +kernel)

private def box12133_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram97_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021baba85b5a1a251ba41a841))).map Grid.toRows)
private def box12133_5_gram99_run0 : Option (Grid 12) := box12133_5_gram99_run0Rows.map Grid.ofRows
private theorem box12133_5_gram99_run0_eq : (box12133_5_gram97_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021baba85b5a1a251ba41a841)) = box12133_5_gram99_run0 := by decide +kernel

private theorem box12133_5_gram99_run : box12133_5_gram97_right.bind (run row12133Orientation.signs 10 0xa2b1a2512130321021baba85b5a1a251ba41a841) = box12133_5_gram99_run0 :=
  box12133_5_gram99_run0_eq

def box12133_5_gram99 : Tree 12 := .close 10 0xa2b1a2512130321021baba85b5a1a251ba41a841
private theorem box12133_5_gram99_checked : box12133_5_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram99_run (by decide +kernel)

def box12133_5_gram97 : Tree 12 := .split 16 0x54b8b5a151a454b8ba85b580ba84b184b0845183b4985398938443814081a841 1 10 (54049981301890) box12133_5_gram98 box12133_5_gram99
private theorem box12133_5_gram97_checked : box12133_5_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram97_run box12133_5_gram97_left_eq box12133_5_gram97_right_eq box12133_5_gram98_checked box12133_5_gram99_checked

def box12133_5_gram93 : Tree 12 := .split 7 0x90819031b1989384918443818031 4 8 (38431886238789) box12133_5_gram94 box12133_5_gram97
private theorem box12133_5_gram93_checked : box12133_5_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram93_run box12133_5_gram93_left_eq box12133_5_gram93_right_eq box12133_5_gram94_checked box12133_5_gram97_checked

def box12133_5_gram85 : Tree 12 := .split 0 0x0 1 8 (137568341385063) box12133_5_gram86 box12133_5_gram93
private theorem box12133_5_gram85_checked : box12133_5_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram85_run box12133_5_gram85_left_eq box12133_5_gram85_right_eq box12133_5_gram86_checked box12133_5_gram93_checked

def box12133_5_gram71 : Tree 12 := .split 1 0x9184 1 10 (42361172280489) box12133_5_gram72 box12133_5_gram85
private theorem box12133_5_gram71_checked : box12133_5_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram71_run box12133_5_gram71_left_eq box12133_5_gram71_right_eq box12133_5_gram72_checked box12133_5_gram85_checked

private def box12133_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram70_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_5_gram100_run0 : Option (Grid 12) := box12133_5_gram100_run0Rows.map Grid.ofRows
private theorem box12133_5_gram100_run0_eq : (box12133_5_gram70_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_5_gram100_run0 := by decide +kernel

private theorem box12133_5_gram100_run : box12133_5_gram70_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_5_gram100_run0 :=
  box12133_5_gram100_run0_eq

private def box12133_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram100_run0 0 0 1 10 (42361172280489) false).map Grid.toRows)
private def box12133_5_gram100_left : Option (Grid 12) := box12133_5_gram100_leftRows.map Grid.ofRows
private theorem box12133_5_gram100_left_eq : splitChild? row12133Orientation.signs box12133_5_gram100_run0 0 0 1 10 (42361172280489) false = box12133_5_gram100_left := by decide +kernel

private def box12133_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram100_run0 0 0 1 10 (42361172280489) true).map Grid.toRows)
private def box12133_5_gram100_right : Option (Grid 12) := box12133_5_gram100_rightRows.map Grid.ofRows
private theorem box12133_5_gram100_right_eq : splitChild? row12133Orientation.signs box12133_5_gram100_run0 0 0 1 10 (42361172280489) true = box12133_5_gram100_right := by decide +kernel

private def box12133_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram100_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram101_run0 : Option (Grid 12) := box12133_5_gram101_run0Rows.map Grid.ofRows
private theorem box12133_5_gram101_run0_eq : (box12133_5_gram100_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram101_run0 := by decide +kernel

private theorem box12133_5_gram101_run : box12133_5_gram100_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram101_run0 :=
  box12133_5_gram101_run0_eq

private def box12133_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram101_run0 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram101_left : Option (Grid 12) := box12133_5_gram101_leftRows.map Grid.ofRows
private theorem box12133_5_gram101_left_eq : splitChild? row12133Orientation.signs box12133_5_gram101_run0 0 0 1 8 (137568341385063) false = box12133_5_gram101_left := by decide +kernel

private def box12133_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram101_run0 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram101_right : Option (Grid 12) := box12133_5_gram101_rightRows.map Grid.ofRows
private theorem box12133_5_gram101_right_eq : splitChild? row12133Orientation.signs box12133_5_gram101_run0 0 0 1 8 (137568341385063) true = box12133_5_gram101_right := by decide +kernel

private def box12133_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram101_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081))).map Grid.toRows)
private def box12133_5_gram102_run0 : Option (Grid 12) := box12133_5_gram102_run0Rows.map Grid.ofRows
private theorem box12133_5_gram102_run0_eq : (box12133_5_gram101_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081)) = box12133_5_gram102_run0 := by decide +kernel

private theorem box12133_5_gram102_run : box12133_5_gram101_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081) = box12133_5_gram102_run0 :=
  box12133_5_gram102_run0_eq

def box12133_5_gram102 : Tree 12 := .close 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081
private theorem box12133_5_gram102_checked : box12133_5_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram102_run (by decide +kernel)

private def box12133_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram101_right.bind (run row12133Orientation.signs 8 0x5183539890b49384b084438140818031))).map Grid.toRows)
private def box12133_5_gram103_run0 : Option (Grid 12) := box12133_5_gram103_run0Rows.map Grid.ofRows
private theorem box12133_5_gram103_run0_eq : (box12133_5_gram101_right.bind (run row12133Orientation.signs 8 0x5183539890b49384b084438140818031)) = box12133_5_gram103_run0 := by decide +kernel

private theorem box12133_5_gram103_run : box12133_5_gram101_right.bind (run row12133Orientation.signs 8 0x5183539890b49384b084438140818031) = box12133_5_gram103_run0 :=
  box12133_5_gram103_run0_eq

private def box12133_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram103_run0 0 0 4 8 (77328550240995) false).map Grid.toRows)
private def box12133_5_gram103_left : Option (Grid 12) := box12133_5_gram103_leftRows.map Grid.ofRows
private theorem box12133_5_gram103_left_eq : splitChild? row12133Orientation.signs box12133_5_gram103_run0 0 0 4 8 (77328550240995) false = box12133_5_gram103_left := by decide +kernel

private def box12133_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram103_run0 0 0 4 8 (77328550240995) true).map Grid.toRows)
private def box12133_5_gram103_right : Option (Grid 12) := box12133_5_gram103_rightRows.map Grid.ofRows
private theorem box12133_5_gram103_right_eq : splitChild? row12133Orientation.signs box12133_5_gram103_run0 0 0 4 8 (77328550240995) true = box12133_5_gram103_right := by decide +kernel

private def box12133_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram103_left.bind (run row12133Orientation.signs 32 0xb321b1302130321021b772b6b7a6b07670b360b3b7a1ba71b271ba51ba41b73172b6b184b0845183b243b7a1ba41b580b4985398b198ba84b384938491844381))).map Grid.toRows)
private def box12133_5_gram104_run0 : Option (Grid 12) := box12133_5_gram104_run0Rows.map Grid.ofRows
private theorem box12133_5_gram104_run0_eq : (box12133_5_gram103_left.bind (run row12133Orientation.signs 32 0xb321b1302130321021b772b6b7a6b07670b360b3b7a1ba71b271ba51ba41b73172b6b184b0845183b243b7a1ba41b580b4985398b198ba84b384938491844381)) = box12133_5_gram104_run0 := by decide +kernel

private theorem box12133_5_gram104_run : box12133_5_gram103_left.bind (run row12133Orientation.signs 32 0xb321b1302130321021b772b6b7a6b07670b360b3b7a1ba71b271ba51ba41b73172b6b184b0845183b243b7a1ba41b580b4985398b198ba84b384938491844381) = box12133_5_gram104_run0 :=
  box12133_5_gram104_run0_eq

def box12133_5_gram104 : Tree 12 := .close 32 0xb321b1302130321021b772b6b7a6b07670b360b3b7a1ba71b271ba51ba41b73172b6b184b0845183b243b7a1ba41b580b4985398b198ba84b384938491844381
private theorem box12133_5_gram104_checked : box12133_5_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram104_run (by decide +kernel)

private def box12133_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram103_right.bind (run row12133Orientation.signs 26 0x21b02130b120b210321021a5b0845183b052a2b1b5a1b2a1ba71ba41b7315380b4985398b1985098ba8493849184908443814081))).map Grid.toRows)
private def box12133_5_gram105_run0 : Option (Grid 12) := box12133_5_gram105_run0Rows.map Grid.ofRows
private theorem box12133_5_gram105_run0_eq : (box12133_5_gram103_right.bind (run row12133Orientation.signs 26 0x21b02130b120b210321021a5b0845183b052a2b1b5a1b2a1ba71ba41b7315380b4985398b1985098ba8493849184908443814081)) = box12133_5_gram105_run0 := by decide +kernel

private theorem box12133_5_gram105_run : box12133_5_gram103_right.bind (run row12133Orientation.signs 26 0x21b02130b120b210321021a5b0845183b052a2b1b5a1b2a1ba71ba41b7315380b4985398b1985098ba8493849184908443814081) = box12133_5_gram105_run0 :=
  box12133_5_gram105_run0_eq

def box12133_5_gram105 : Tree 12 := .close 26 0x21b02130b120b210321021a5b0845183b052a2b1b5a1b2a1ba71ba41b7315380b4985398b1985098ba8493849184908443814081
private theorem box12133_5_gram105_checked : box12133_5_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram105_run (by decide +kernel)

def box12133_5_gram103 : Tree 12 := .split 8 0x5183539890b49384b084438140818031 4 8 (77328550240995) box12133_5_gram104 box12133_5_gram105
private theorem box12133_5_gram103_checked : box12133_5_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram103_run box12133_5_gram103_left_eq box12133_5_gram103_right_eq box12133_5_gram104_checked box12133_5_gram105_checked

def box12133_5_gram101 : Tree 12 := .split 1 0x42a1 1 8 (137568341385063) box12133_5_gram102 box12133_5_gram103
private theorem box12133_5_gram101_checked : box12133_5_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram100_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram101_run box12133_5_gram101_left_eq box12133_5_gram101_right_eq box12133_5_gram102_checked box12133_5_gram103_checked

private def box12133_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram100_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram106_run0 : Option (Grid 12) := box12133_5_gram106_run0Rows.map Grid.ofRows
private theorem box12133_5_gram106_run0_eq : (box12133_5_gram100_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram106_run0 := by decide +kernel

private theorem box12133_5_gram106_run : box12133_5_gram100_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram106_run0 :=
  box12133_5_gram106_run0_eq

private def box12133_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram106_run0 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram106_left : Option (Grid 12) := box12133_5_gram106_leftRows.map Grid.ofRows
private theorem box12133_5_gram106_left_eq : splitChild? row12133Orientation.signs box12133_5_gram106_run0 0 0 1 8 (137568341385063) false = box12133_5_gram106_left := by decide +kernel

private def box12133_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram106_run0 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram106_right : Option (Grid 12) := box12133_5_gram106_rightRows.map Grid.ofRows
private theorem box12133_5_gram106_right_eq : splitChild? row12133Orientation.signs box12133_5_gram106_run0 0 0 1 8 (137568341385063) true = box12133_5_gram106_right := by decide +kernel

private def box12133_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram106_left.bind (run row12133Orientation.signs 32 0xb0626032321021b772b6b243b7a142a12130ba85b540b062b2433240421042a1213054b85098908460b3b731b58032404210b19890b4ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_5_gram107_run0 : Option (Grid 12) := box12133_5_gram107_run0Rows.map Grid.ofRows
private theorem box12133_5_gram107_run0_eq : (box12133_5_gram106_left.bind (run row12133Orientation.signs 32 0xb0626032321021b772b6b243b7a142a12130ba85b540b062b2433240421042a1213054b85098908460b3b731b58032404210b19890b4ba84b3849184b08443814081a8418031)) = box12133_5_gram107_run0 := by decide +kernel

private def box12133_5_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram107_run0.bind (run row12133Orientation.signs 3 0xb06260323210))).map Grid.toRows)
private def box12133_5_gram107_run32 : Option (Grid 12) := box12133_5_gram107_run32Rows.map Grid.ofRows
private theorem box12133_5_gram107_run32_eq : (box12133_5_gram107_run0.bind (run row12133Orientation.signs 3 0xb06260323210)) = box12133_5_gram107_run32 := by decide +kernel

private theorem box12133_5_gram107_run : box12133_5_gram106_left.bind (run row12133Orientation.signs 35 0xb0626032321021b772b6b243b7a142a12130ba85b540b062b2433240421042a1213054b85098908460b3b731b58032404210b19890b4ba84b3849184b08443814081a8418031) = box12133_5_gram107_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb0626032321021b772b6b243b7a142a12130ba85b540b062b2433240421042a1213054b85098908460b3b731b58032404210b19890b4ba84b3849184b08443814081a8418031 box12133_5_gram107_run0_eq (box12133_5_gram107_run32_eq)

def box12133_5_gram107 : Tree 12 := .close 35 0xb0626032321021b772b6b243b7a142a12130ba85b540b062b2433240421042a1213054b85098908460b3b731b58032404210b19890b4ba84b3849184b08443814081a8418031
private theorem box12133_5_gram107_checked : box12133_5_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram106_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram107_run (by decide +kernel)

private def box12133_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram106_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031))).map Grid.toRows)
private def box12133_5_gram108_run0 : Option (Grid 12) := box12133_5_gram108_run0Rows.map Grid.ofRows
private theorem box12133_5_gram108_run0_eq : (box12133_5_gram106_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031)) = box12133_5_gram108_run0 := by decide +kernel

private theorem box12133_5_gram108_run : box12133_5_gram106_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031) = box12133_5_gram108_run0 :=
  box12133_5_gram108_run0_eq

private def box12133_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram108_run0 0 0 4 8 (77328550240995) false).map Grid.toRows)
private def box12133_5_gram108_left : Option (Grid 12) := box12133_5_gram108_leftRows.map Grid.ofRows
private theorem box12133_5_gram108_left_eq : splitChild? row12133Orientation.signs box12133_5_gram108_run0 0 0 4 8 (77328550240995) false = box12133_5_gram108_left := by decide +kernel

private def box12133_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram108_run0 0 0 4 8 (77328550240995) true).map Grid.toRows)
private def box12133_5_gram108_right : Option (Grid 12) := box12133_5_gram108_rightRows.map Grid.ofRows
private theorem box12133_5_gram108_right_eq : splitChild? row12133Orientation.signs box12133_5_gram108_run0 0 0 4 8 (77328550240995) true = box12133_5_gram108_right := by decide +kernel

private def box12133_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram108_left.bind (run row12133Orientation.signs 29 0xb1a2ba52a2b1b2a1a2512130321021b772b6b7a651a4b243b7a1ba4154b8a6b7ba85b384b184b5a1ba41b498b198ba85ba84b18491844381a841))).map Grid.toRows)
private def box12133_5_gram109_run0 : Option (Grid 12) := box12133_5_gram109_run0Rows.map Grid.ofRows
private theorem box12133_5_gram109_run0_eq : (box12133_5_gram108_left.bind (run row12133Orientation.signs 29 0xb1a2ba52a2b1b2a1a2512130321021b772b6b7a651a4b243b7a1ba4154b8a6b7ba85b384b184b5a1ba41b498b198ba85ba84b18491844381a841)) = box12133_5_gram109_run0 := by decide +kernel

private theorem box12133_5_gram109_run : box12133_5_gram108_left.bind (run row12133Orientation.signs 29 0xb1a2ba52a2b1b2a1a2512130321021b772b6b7a651a4b243b7a1ba4154b8a6b7ba85b384b184b5a1ba41b498b198ba85ba84b18491844381a841) = box12133_5_gram109_run0 :=
  box12133_5_gram109_run0_eq

def box12133_5_gram109 : Tree 12 := .close 29 0xb1a2ba52a2b1b2a1a2512130321021b772b6b7a651a4b243b7a1ba4154b8a6b7ba85b384b184b5a1ba41b498b198ba85ba84b18491844381a841
private theorem box12133_5_gram109_checked : box12133_5_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram109_run (by decide +kernel)

private def box12133_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram108_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba8491844081a841))).map Grid.toRows)
private def box12133_5_gram110_run0 : Option (Grid 12) := box12133_5_gram110_run0Rows.map Grid.ofRows
private theorem box12133_5_gram110_run0_eq : (box12133_5_gram108_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba8491844081a841)) = box12133_5_gram110_run0 := by decide +kernel

private theorem box12133_5_gram110_run : box12133_5_gram108_right.bind (run row12133Orientation.signs 18 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba8491844081a841) = box12133_5_gram110_run0 :=
  box12133_5_gram110_run0_eq

def box12133_5_gram110 : Tree 12 := .close 18 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba8491844081a841
private theorem box12133_5_gram110_checked : box12133_5_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram110_run (by decide +kernel)

def box12133_5_gram108 : Tree 12 := .split 9 0x5183b580421053989384b084438140818031 4 8 (77328550240995) box12133_5_gram109 box12133_5_gram110
private theorem box12133_5_gram108_checked : box12133_5_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram108_run box12133_5_gram108_left_eq box12133_5_gram108_right_eq box12133_5_gram109_checked box12133_5_gram110_checked

def box12133_5_gram106 : Tree 12 := .split 1 0x42a1 1 8 (137568341385063) box12133_5_gram107 box12133_5_gram108
private theorem box12133_5_gram106_checked : box12133_5_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram100_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram106_run box12133_5_gram106_left_eq box12133_5_gram106_right_eq box12133_5_gram107_checked box12133_5_gram108_checked

def box12133_5_gram100 : Tree 12 := .split 2 0xba84b498 1 10 (42361172280489) box12133_5_gram101 box12133_5_gram106
private theorem box12133_5_gram100_checked : box12133_5_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram100_run box12133_5_gram100_left_eq box12133_5_gram100_right_eq box12133_5_gram101_checked box12133_5_gram106_checked

def box12133_5_gram70 : Tree 12 := .split 0 0x0 4 8 (57880218239892) box12133_5_gram71 box12133_5_gram100
theorem box12133_5_gram70_checked : box12133_5_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram69_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram70_run box12133_5_gram70_left_eq box12133_5_gram70_right_eq box12133_5_gram71_checked box12133_5_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
