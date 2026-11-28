module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_4_gram66_run : box12133_4_gram65_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram65_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram65_left

private def box12133_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram65_left 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram66_left : Option (Grid 12) := box12133_4_gram66_leftRows.map Grid.ofRows
private theorem box12133_4_gram66_left_eq : splitChild? row12133Orientation.signs box12133_4_gram65_left 0 0 4 8 (56947844126972) false = box12133_4_gram66_left := by decide +kernel

private def box12133_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram65_left 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram66_right : Option (Grid 12) := box12133_4_gram66_rightRows.map Grid.ofRows
private theorem box12133_4_gram66_right_eq : splitChild? row12133Orientation.signs box12133_4_gram65_left 0 0 4 8 (56947844126972) true = box12133_4_gram66_right := by decide +kernel

private def box12133_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram66_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_4_gram67_run0 : Option (Grid 12) := box12133_4_gram67_run0Rows.map Grid.ofRows
private theorem box12133_4_gram67_run0_eq : (box12133_4_gram66_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_4_gram67_run0 := by decide +kernel

private theorem box12133_4_gram67_run : box12133_4_gram66_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_4_gram67_run0 :=
  box12133_4_gram67_run0_eq

private def box12133_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram67_left : Option (Grid 12) := box12133_4_gram67_leftRows.map Grid.ofRows
private theorem box12133_4_gram67_left_eq : splitChild? row12133Orientation.signs box12133_4_gram67_run0 0 0 1 10 (41371205271068) false = box12133_4_gram67_left := by decide +kernel

private def box12133_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram67_right : Option (Grid 12) := box12133_4_gram67_rightRows.map Grid.ofRows
private theorem box12133_4_gram67_right_eq : splitChild? row12133Orientation.signs box12133_4_gram67_run0 0 0 1 10 (41371205271068) true = box12133_4_gram67_right := by decide +kernel

private theorem box12133_4_gram68_run : box12133_4_gram67_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram67_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram67_left

private def box12133_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_left 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram68_left : Option (Grid 12) := box12133_4_gram68_leftRows.map Grid.ofRows
private theorem box12133_4_gram68_left_eq : splitChild? row12133Orientation.signs box12133_4_gram67_left 0 0 1 8 (136958655073413) false = box12133_4_gram68_left := by decide +kernel

private def box12133_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_left 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram68_right : Option (Grid 12) := box12133_4_gram68_rightRows.map Grid.ofRows
private theorem box12133_4_gram68_right_eq : splitChild? row12133Orientation.signs box12133_4_gram67_left 0 0 1 8 (136958655073413) true = box12133_4_gram68_right := by decide +kernel

private def box12133_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram68_left.bind (run row12133Orientation.signs 15 0x3240421021303240421021303240421021303240421042a1438140818031))).map Grid.toRows)
private def box12133_4_gram69_run0 : Option (Grid 12) := box12133_4_gram69_run0Rows.map Grid.ofRows
private theorem box12133_4_gram69_run0_eq : (box12133_4_gram68_left.bind (run row12133Orientation.signs 15 0x3240421021303240421021303240421021303240421042a1438140818031)) = box12133_4_gram69_run0 := by decide +kernel

private theorem box12133_4_gram69_run : box12133_4_gram68_left.bind (run row12133Orientation.signs 15 0x3240421021303240421021303240421021303240421042a1438140818031) = box12133_4_gram69_run0 :=
  box12133_4_gram69_run0_eq

private def box12133_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram69_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram69_left : Option (Grid 12) := box12133_4_gram69_leftRows.map Grid.ofRows
private theorem box12133_4_gram69_left_eq : splitChild? row12133Orientation.signs box12133_4_gram69_run0 0 0 4 8 (37426392027441) false = box12133_4_gram69_left := by decide +kernel

private def box12133_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram69_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram69_right : Option (Grid 12) := box12133_4_gram69_rightRows.map Grid.ofRows
private theorem box12133_4_gram69_right_eq : splitChild? row12133Orientation.signs box12133_4_gram69_run0 0 0 4 8 (37426392027441) true = box12133_4_gram69_right := by decide +kernel

private def box12133_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram69_left.bind (run row12133Orientation.signs 25 0x42b321303240421021303240421021303240421042b32130324042102130b3989381b7313240b498b1989384918443814081))).map Grid.toRows)
private def box12133_4_gram70_run0 : Option (Grid 12) := box12133_4_gram70_run0Rows.map Grid.ofRows
private theorem box12133_4_gram70_run0_eq : (box12133_4_gram69_left.bind (run row12133Orientation.signs 25 0x42b321303240421021303240421021303240421042b32130324042102130b3989381b7313240b498b1989384918443814081)) = box12133_4_gram70_run0 := by decide +kernel

private theorem box12133_4_gram70_run : box12133_4_gram69_left.bind (run row12133Orientation.signs 25 0x42b321303240421021303240421021303240421042b32130324042102130b3989381b7313240b498b1989384918443814081) = box12133_4_gram70_run0 :=
  box12133_4_gram70_run0_eq

private def box12133_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram70_run0 0 0 1 10 (29638072599489) false).map Grid.toRows)
private def box12133_4_gram70_left : Option (Grid 12) := box12133_4_gram70_leftRows.map Grid.ofRows
private theorem box12133_4_gram70_left_eq : splitChild? row12133Orientation.signs box12133_4_gram70_run0 0 0 1 10 (29638072599489) false = box12133_4_gram70_left := by decide +kernel

private def box12133_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram70_run0 0 0 1 10 (29638072599489) true).map Grid.toRows)
private def box12133_4_gram70_right : Option (Grid 12) := box12133_4_gram70_rightRows.map Grid.ofRows
private theorem box12133_4_gram70_right_eq : splitChild? row12133Orientation.signs box12133_4_gram70_run0 0 0 1 10 (29638072599489) true = box12133_4_gram70_right := by decide +kernel

private def box12133_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram70_left.bind (run row12133Orientation.signs 13 0x21a772b6a2858243b7a1ba71a87187b1b7a1ba81ba41a841b231))).map Grid.toRows)
private def box12133_4_gram71_run0 : Option (Grid 12) := box12133_4_gram71_run0Rows.map Grid.ofRows
private theorem box12133_4_gram71_run0_eq : (box12133_4_gram70_left.bind (run row12133Orientation.signs 13 0x21a772b6a2858243b7a1ba71a87187b1b7a1ba81ba41a841b231)) = box12133_4_gram71_run0 := by decide +kernel

private theorem box12133_4_gram71_run : box12133_4_gram70_left.bind (run row12133Orientation.signs 13 0x21a772b6a2858243b7a1ba71a87187b1b7a1ba81ba41a841b231) = box12133_4_gram71_run0 :=
  box12133_4_gram71_run0_eq

def box12133_4_gram71 : Tree 12 := .close 13 0x21a772b6a2858243b7a1ba71a87187b1b7a1ba81ba41a841b231
private theorem box12133_4_gram71_checked : box12133_4_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram71_run (by decide +kernel)

private def box12133_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram70_right.bind (run row12133Orientation.signs 12 0x312021a772b6a285b7a1ba81ba41a841b231824021404210))).map Grid.toRows)
private def box12133_4_gram72_run0 : Option (Grid 12) := box12133_4_gram72_run0Rows.map Grid.ofRows
private theorem box12133_4_gram72_run0_eq : (box12133_4_gram70_right.bind (run row12133Orientation.signs 12 0x312021a772b6a285b7a1ba81ba41a841b231824021404210)) = box12133_4_gram72_run0 := by decide +kernel

private theorem box12133_4_gram72_run : box12133_4_gram70_right.bind (run row12133Orientation.signs 12 0x312021a772b6a285b7a1ba81ba41a841b231824021404210) = box12133_4_gram72_run0 :=
  box12133_4_gram72_run0_eq

def box12133_4_gram72 : Tree 12 := .close 12 0x312021a772b6a285b7a1ba81ba41a841b231824021404210
private theorem box12133_4_gram72_checked : box12133_4_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram72_run (by decide +kernel)

def box12133_4_gram70 : Tree 12 := .split 25 0x42b321303240421021303240421021303240421042b32130324042102130b3989381b7313240b498b1989384918443814081 1 10 (29638072599489) box12133_4_gram71 box12133_4_gram72
private theorem box12133_4_gram70_checked : box12133_4_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram70_run box12133_4_gram70_left_eq box12133_4_gram70_right_eq box12133_4_gram71_checked box12133_4_gram72_checked

private def box12133_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram69_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_4_gram73_run0 : Option (Grid 12) := box12133_4_gram73_run0Rows.map Grid.ofRows
private theorem box12133_4_gram73_run0_eq : (box12133_4_gram69_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130)) = box12133_4_gram73_run0 := by decide +kernel

private theorem box12133_4_gram73_run : box12133_4_gram69_right.bind (run row12133Orientation.signs 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130) = box12133_4_gram73_run0 :=
  box12133_4_gram73_run0_eq

def box12133_4_gram73 : Tree 12 := .close 19 0xb13232b1b2313240214021304320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_4_gram73_checked : box12133_4_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram73_run (by decide +kernel)

def box12133_4_gram69 : Tree 12 := .split 15 0x3240421021303240421021303240421021303240421042a1438140818031 4 8 (37426392027441) box12133_4_gram70 box12133_4_gram73
private theorem box12133_4_gram69_checked : box12133_4_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram68_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram69_run box12133_4_gram69_left_eq box12133_4_gram69_right_eq box12133_4_gram70_checked box12133_4_gram73_checked

private def box12133_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram68_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_4_gram74_run0 : Option (Grid 12) := box12133_4_gram74_run0Rows.map Grid.ofRows
private theorem box12133_4_gram74_run0_eq : (box12133_4_gram68_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_4_gram74_run0 := by decide +kernel

private theorem box12133_4_gram74_run : box12133_4_gram68_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_4_gram74_run0 :=
  box12133_4_gram74_run0_eq

private def box12133_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram74_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram74_left : Option (Grid 12) := box12133_4_gram74_leftRows.map Grid.ofRows
private theorem box12133_4_gram74_left_eq : splitChild? row12133Orientation.signs box12133_4_gram74_run0 0 0 4 8 (37426392027441) false = box12133_4_gram74_left := by decide +kernel

private def box12133_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram74_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram74_right : Option (Grid 12) := box12133_4_gram74_rightRows.map Grid.ofRows
private theorem box12133_4_gram74_right_eq : splitChild? row12133Orientation.signs box12133_4_gram74_run0 0 0 4 8 (37426392027441) true = box12133_4_gram74_right := by decide +kernel

private def box12133_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram74_left.bind (run row12133Orientation.signs 18 0x54b870b3b580b0985183b2319031b3985398b4819381b7314031b498b198938491844381))).map Grid.toRows)
private def box12133_4_gram75_run0 : Option (Grid 12) := box12133_4_gram75_run0Rows.map Grid.ofRows
private theorem box12133_4_gram75_run0_eq : (box12133_4_gram74_left.bind (run row12133Orientation.signs 18 0x54b870b3b580b0985183b2319031b3985398b4819381b7314031b498b198938491844381)) = box12133_4_gram75_run0 := by decide +kernel

private theorem box12133_4_gram75_run : box12133_4_gram74_left.bind (run row12133Orientation.signs 18 0x54b870b3b580b0985183b2319031b3985398b4819381b7314031b498b198938491844381) = box12133_4_gram75_run0 :=
  box12133_4_gram75_run0_eq

private def box12133_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram75_run0 0 0 1 10 (29638072599489) false).map Grid.toRows)
private def box12133_4_gram75_left : Option (Grid 12) := box12133_4_gram75_leftRows.map Grid.ofRows
private theorem box12133_4_gram75_left_eq : splitChild? row12133Orientation.signs box12133_4_gram75_run0 0 0 1 10 (29638072599489) false = box12133_4_gram75_left := by decide +kernel

private def box12133_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram75_run0 0 0 1 10 (29638072599489) true).map Grid.toRows)
private def box12133_4_gram75_right : Option (Grid 12) := box12133_4_gram75_rightRows.map Grid.ofRows
private theorem box12133_4_gram75_right_eq : splitChild? row12133Orientation.signs box12133_4_gram75_run0 0 0 1 10 (29638072599489) true = box12133_4_gram75_right := by decide +kernel

private def box12133_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram75_left.bind (run row12133Orientation.signs 27 0xb062b2312130321021b7b7a6607270a1ba71a6b772b6b7a6a073a3b1b7a170a1ba71b27172b670b3a073a3b1b7a1ba81ba41a841a041))).map Grid.toRows)
private def box12133_4_gram76_run0 : Option (Grid 12) := box12133_4_gram76_run0Rows.map Grid.ofRows
private theorem box12133_4_gram76_run0_eq : (box12133_4_gram75_left.bind (run row12133Orientation.signs 27 0xb062b2312130321021b7b7a6607270a1ba71a6b772b6b7a6a073a3b1b7a170a1ba71b27172b670b3a073a3b1b7a1ba81ba41a841a041)) = box12133_4_gram76_run0 := by decide +kernel

private theorem box12133_4_gram76_run : box12133_4_gram75_left.bind (run row12133Orientation.signs 27 0xb062b2312130321021b7b7a6607270a1ba71a6b772b6b7a6a073a3b1b7a170a1ba71b27172b670b3a073a3b1b7a1ba81ba41a841a041) = box12133_4_gram76_run0 :=
  box12133_4_gram76_run0_eq

def box12133_4_gram76 : Tree 12 := .close 27 0xb062b2312130321021b7b7a6607270a1ba71a6b772b6b7a6a073a3b1b7a170a1ba71b27172b670b3a073a3b1b7a1ba81ba41a841a041
private theorem box12133_4_gram76_checked : box12133_4_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram76_run (by decide +kernel)

private def box12133_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram75_right.bind (run row12133Orientation.signs 18 0xb276b7a1b2a172a1a2512130321021baba85b5a1ba71a25151a951a4ba81ba41a941a841))).map Grid.toRows)
private def box12133_4_gram77_run0 : Option (Grid 12) := box12133_4_gram77_run0Rows.map Grid.ofRows
private theorem box12133_4_gram77_run0_eq : (box12133_4_gram75_right.bind (run row12133Orientation.signs 18 0xb276b7a1b2a172a1a2512130321021baba85b5a1ba71a25151a951a4ba81ba41a941a841)) = box12133_4_gram77_run0 := by decide +kernel

private theorem box12133_4_gram77_run : box12133_4_gram75_right.bind (run row12133Orientation.signs 18 0xb276b7a1b2a172a1a2512130321021baba85b5a1ba71a25151a951a4ba81ba41a941a841) = box12133_4_gram77_run0 :=
  box12133_4_gram77_run0_eq

def box12133_4_gram77 : Tree 12 := .close 18 0xb276b7a1b2a172a1a2512130321021baba85b5a1ba71a25151a951a4ba81ba41a941a841
private theorem box12133_4_gram77_checked : box12133_4_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram77_run (by decide +kernel)

def box12133_4_gram75 : Tree 12 := .split 18 0x54b870b3b580b0985183b2319031b3985398b4819381b7314031b498b198938491844381 1 10 (29638072599489) box12133_4_gram76 box12133_4_gram77
private theorem box12133_4_gram75_checked : box12133_4_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram75_run box12133_4_gram75_left_eq box12133_4_gram75_right_eq box12133_4_gram76_checked box12133_4_gram77_checked

private def box12133_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram74_right.bind (run row12133Orientation.signs 16 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_4_gram78_run0 : Option (Grid 12) := box12133_4_gram78_run0Rows.map Grid.ofRows
private theorem box12133_4_gram78_run0_eq : (box12133_4_gram74_right.bind (run row12133Orientation.signs 16 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_4_gram78_run0 := by decide +kernel

private theorem box12133_4_gram78_run : box12133_4_gram74_right.bind (run row12133Orientation.signs 16 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_4_gram78_run0 :=
  box12133_4_gram78_run0_eq

private def box12133_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram78_run0 0 0 1 10 (29638072599489) false).map Grid.toRows)
private def box12133_4_gram78_left : Option (Grid 12) := box12133_4_gram78_leftRows.map Grid.ofRows
private theorem box12133_4_gram78_left_eq : splitChild? row12133Orientation.signs box12133_4_gram78_run0 0 0 1 10 (29638072599489) false = box12133_4_gram78_left := by decide +kernel

private def box12133_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram78_run0 0 0 1 10 (29638072599489) true).map Grid.toRows)
private def box12133_4_gram78_right : Option (Grid 12) := box12133_4_gram78_rightRows.map Grid.ofRows
private theorem box12133_4_gram78_right_eq : splitChild? row12133Orientation.signs box12133_4_gram78_run0 0 0 1 10 (29638072599489) true = box12133_4_gram78_right := by decide +kernel

private def box12133_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram78_left.bind (run row12133Orientation.signs 31 0x80212180213082103210218772b682a587a1a871b271a27172b687b3b7a1b27172b6ba85b7a1b5a1b2a1ba71a871a210ba8587b3b7a1a871ba41a841a041))).map Grid.toRows)
private def box12133_4_gram79_run0 : Option (Grid 12) := box12133_4_gram79_run0Rows.map Grid.ofRows
private theorem box12133_4_gram79_run0_eq : (box12133_4_gram78_left.bind (run row12133Orientation.signs 31 0x80212180213082103210218772b682a587a1a871b271a27172b687b3b7a1b27172b6ba85b7a1b5a1b2a1ba71a871a210ba8587b3b7a1a871ba41a841a041)) = box12133_4_gram79_run0 := by decide +kernel

private theorem box12133_4_gram79_run : box12133_4_gram78_left.bind (run row12133Orientation.signs 31 0x80212180213082103210218772b682a587a1a871b271a27172b687b3b7a1b27172b6ba85b7a1b5a1b2a1ba71a871a210ba8587b3b7a1a871ba41a841a041) = box12133_4_gram79_run0 :=
  box12133_4_gram79_run0_eq

def box12133_4_gram79 : Tree 12 := .close 31 0x80212180213082103210218772b682a587a1a871b271a27172b687b3b7a1b27172b6ba85b7a1b5a1b2a1ba71a871a210ba8587b3b7a1a871ba41a841a041
private theorem box12133_4_gram79_checked : box12133_4_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram79_run (by decide +kernel)

private def box12133_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram78_right.bind (run row12133Orientation.signs 21 0x715275a12130321072b621a551a4b7a1a27154b872b6ba85b7a1b5a1b2a1ba71a251ba8551a4ba84a841))).map Grid.toRows)
private def box12133_4_gram80_run0 : Option (Grid 12) := box12133_4_gram80_run0Rows.map Grid.ofRows
private theorem box12133_4_gram80_run0_eq : (box12133_4_gram78_right.bind (run row12133Orientation.signs 21 0x715275a12130321072b621a551a4b7a1a27154b872b6ba85b7a1b5a1b2a1ba71a251ba8551a4ba84a841)) = box12133_4_gram80_run0 := by decide +kernel

private theorem box12133_4_gram80_run : box12133_4_gram78_right.bind (run row12133Orientation.signs 21 0x715275a12130321072b621a551a4b7a1a27154b872b6ba85b7a1b5a1b2a1ba71a251ba8551a4ba84a841) = box12133_4_gram80_run0 :=
  box12133_4_gram80_run0_eq

def box12133_4_gram80 : Tree 12 := .close 21 0x715275a12130321072b621a551a4b7a1a27154b872b6ba85b7a1b5a1b2a1ba71a251ba8551a4ba84a841
private theorem box12133_4_gram80_checked : box12133_4_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram78_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram80_run (by decide +kernel)

def box12133_4_gram78 : Tree 12 := .split 16 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (29638072599489) box12133_4_gram79 box12133_4_gram80
private theorem box12133_4_gram78_checked : box12133_4_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram78_run box12133_4_gram78_left_eq box12133_4_gram78_right_eq box12133_4_gram79_checked box12133_4_gram80_checked

def box12133_4_gram74 : Tree 12 := .split 1 0x8031 4 8 (37426392027441) box12133_4_gram75 box12133_4_gram78
private theorem box12133_4_gram74_checked : box12133_4_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram74_run box12133_4_gram74_left_eq box12133_4_gram74_right_eq box12133_4_gram75_checked box12133_4_gram78_checked

def box12133_4_gram68 : Tree 12 := .split 0 0x0 1 8 (136958655073413) box12133_4_gram69 box12133_4_gram74
private theorem box12133_4_gram68_checked : box12133_4_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram68_run box12133_4_gram68_left_eq box12133_4_gram68_right_eq box12133_4_gram69_checked box12133_4_gram74_checked

private theorem box12133_4_gram81_run : box12133_4_gram67_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram67_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram67_right

private def box12133_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_right 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram81_left : Option (Grid 12) := box12133_4_gram81_leftRows.map Grid.ofRows
private theorem box12133_4_gram81_left_eq : splitChild? row12133Orientation.signs box12133_4_gram67_right 0 0 1 8 (136958655073413) false = box12133_4_gram81_left := by decide +kernel

private def box12133_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram67_right 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram81_right : Option (Grid 12) := box12133_4_gram81_rightRows.map Grid.ofRows
private theorem box12133_4_gram81_right_eq : splitChild? row12133Orientation.signs box12133_4_gram67_right 0 0 1 8 (136958655073413) true = box12133_4_gram81_right := by decide +kernel

private def box12133_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram81_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_4_gram82_run0 : Option (Grid 12) := box12133_4_gram82_run0Rows.map Grid.ofRows
private theorem box12133_4_gram82_run0_eq : (box12133_4_gram81_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_4_gram82_run0 := by decide +kernel

private theorem box12133_4_gram82_run : box12133_4_gram81_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_4_gram82_run0 :=
  box12133_4_gram82_run0_eq

private def box12133_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram82_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram82_left : Option (Grid 12) := box12133_4_gram82_leftRows.map Grid.ofRows
private theorem box12133_4_gram82_left_eq : splitChild? row12133Orientation.signs box12133_4_gram82_run0 0 0 4 8 (37426392027441) false = box12133_4_gram82_left := by decide +kernel

private def box12133_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram82_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram82_right : Option (Grid 12) := box12133_4_gram82_rightRows.map Grid.ofRows
private theorem box12133_4_gram82_right_eq : splitChild? row12133Orientation.signs box12133_4_gram82_run0 0 0 4 8 (37426392027441) true = box12133_4_gram82_right := by decide +kernel

private def box12133_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram82_left.bind (run row12133Orientation.signs 21 0x324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841))).map Grid.toRows)
private def box12133_4_gram83_run0 : Option (Grid 12) := box12133_4_gram83_run0Rows.map Grid.ofRows
private theorem box12133_4_gram83_run0_eq : (box12133_4_gram82_left.bind (run row12133Orientation.signs 21 0x324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841)) = box12133_4_gram83_run0 := by decide +kernel

private theorem box12133_4_gram83_run : box12133_4_gram82_left.bind (run row12133Orientation.signs 21 0x324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841) = box12133_4_gram83_run0 :=
  box12133_4_gram83_run0_eq

private def box12133_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram83_run0 0 0 1 10 (53104337942647) false).map Grid.toRows)
private def box12133_4_gram83_left : Option (Grid 12) := box12133_4_gram83_leftRows.map Grid.ofRows
private theorem box12133_4_gram83_left_eq : splitChild? row12133Orientation.signs box12133_4_gram83_run0 0 0 1 10 (53104337942647) false = box12133_4_gram83_left := by decide +kernel

private def box12133_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram83_run0 0 0 1 10 (53104337942647) true).map Grid.toRows)
private def box12133_4_gram83_right : Option (Grid 12) := box12133_4_gram83_rightRows.map Grid.ofRows
private theorem box12133_4_gram83_right_eq : splitChild? row12133Orientation.signs box12133_4_gram83_run0 0 0 1 10 (53104337942647) true = box12133_4_gram83_right := by decide +kernel

private def box12133_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram83_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021baa295ba85b1a2b5a192a12130321021ba92b8ba85a285b5a1b2a1a25192808240421051a982a5ba85b5a142a1ba71a941a8412130))).map Grid.toRows)
private def box12133_4_gram84_run0 : Option (Grid 12) := box12133_4_gram84_run0Rows.map Grid.ofRows
private theorem box12133_4_gram84_run0_eq : (box12133_4_gram83_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021baa295ba85b1a2b5a192a12130321021ba92b8ba85a285b5a1b2a1a25192808240421051a982a5ba85b5a142a1ba71a941a8412130)) = box12133_4_gram84_run0 := by decide +kernel

private def box12133_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram84_run0.bind (run row12133Orientation.signs 1 0xb132))).map Grid.toRows)
private def box12133_4_gram84_run32 : Option (Grid 12) := box12133_4_gram84_run32Rows.map Grid.ofRows
private theorem box12133_4_gram84_run32_eq : (box12133_4_gram84_run0.bind (run row12133Orientation.signs 1 0xb132)) = box12133_4_gram84_run32 := by decide +kernel

private theorem box12133_4_gram84_run : box12133_4_gram83_left.bind (run row12133Orientation.signs 33 0xb13232b1b231b3212130321021baa295ba85b1a2b5a192a12130321021ba92b8ba85a285b5a1b2a1a25192808240421051a982a5ba85b5a142a1ba71a941a8412130) = box12133_4_gram84_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb13232b1b231b3212130321021baa295ba85b1a2b5a192a12130321021ba92b8ba85a285b5a1b2a1a25192808240421051a982a5ba85b5a142a1ba71a941a8412130 box12133_4_gram84_run0_eq (box12133_4_gram84_run32_eq)

def box12133_4_gram84 : Tree 12 := .close 33 0xb13232b1b231b3212130321021baa295ba85b1a2b5a192a12130321021ba92b8ba85a285b5a1b2a1a25192808240421051a982a5ba85b5a142a1ba71a941a8412130
private theorem box12133_4_gram84_checked : box12133_4_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram83_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram84_run (by decide +kernel)

private def box12133_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram83_right.bind (run row12133Orientation.signs 2 0xa941a041))).map Grid.toRows)
private def box12133_4_gram85_run0 : Option (Grid 12) := box12133_4_gram85_run0Rows.map Grid.ofRows
private theorem box12133_4_gram85_run0_eq : (box12133_4_gram83_right.bind (run row12133Orientation.signs 2 0xa941a041)) = box12133_4_gram85_run0 := by decide +kernel

private theorem box12133_4_gram85_run : box12133_4_gram83_right.bind (run row12133Orientation.signs 2 0xa941a041) = box12133_4_gram85_run0 :=
  box12133_4_gram85_run0_eq

private def box12133_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram85_run0 0 0 1 8 (125512587140119) false).map Grid.toRows)
private def box12133_4_gram85_left : Option (Grid 12) := box12133_4_gram85_leftRows.map Grid.ofRows
private theorem box12133_4_gram85_left_eq : splitChild? row12133Orientation.signs box12133_4_gram85_run0 0 0 1 8 (125512587140119) false = box12133_4_gram85_left := by decide +kernel

private def box12133_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram85_run0 0 0 1 8 (125512587140119) true).map Grid.toRows)
private def box12133_4_gram85_right : Option (Grid 12) := box12133_4_gram85_rightRows.map Grid.ofRows
private theorem box12133_4_gram85_right_eq : splitChild? row12133Orientation.signs box12133_4_gram85_run0 0 0 1 8 (125512587140119) true = box12133_4_gram85_right := by decide +kernel

private def box12133_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram85_left.bind (run row12133Orientation.signs 16 0x312021baba85a285b5a1ba71b73182404210b19882a5ba8542a14081a8418031))).map Grid.toRows)
private def box12133_4_gram86_run0 : Option (Grid 12) := box12133_4_gram86_run0Rows.map Grid.ofRows
private theorem box12133_4_gram86_run0_eq : (box12133_4_gram85_left.bind (run row12133Orientation.signs 16 0x312021baba85a285b5a1ba71b73182404210b19882a5ba8542a14081a8418031)) = box12133_4_gram86_run0 := by decide +kernel

private theorem box12133_4_gram86_run : box12133_4_gram85_left.bind (run row12133Orientation.signs 16 0x312021baba85a285b5a1ba71b73182404210b19882a5ba8542a14081a8418031) = box12133_4_gram86_run0 :=
  box12133_4_gram86_run0_eq

def box12133_4_gram86 : Tree 12 := .close 16 0x312021baba85a285b5a1ba71b73182404210b19882a5ba8542a14081a8418031
private theorem box12133_4_gram86_checked : box12133_4_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram86_run (by decide +kernel)

private def box12133_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram85_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1ba81a25151a950a951b8b198b09850989184a0819081a8418031))).map Grid.toRows)
private def box12133_4_gram87_run0 : Option (Grid 12) := box12133_4_gram87_run0Rows.map Grid.ofRows
private theorem box12133_4_gram87_run0_eq : (box12133_4_gram85_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1ba81a25151a950a951b8b198b09850989184a0819081a8418031)) = box12133_4_gram87_run0 := by decide +kernel

private theorem box12133_4_gram87_run : box12133_4_gram85_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1ba81a25151a950a951b8b198b09850989184a0819081a8418031) = box12133_4_gram87_run0 :=
  box12133_4_gram87_run0_eq

def box12133_4_gram87 : Tree 12 := .close 16 0xb052b5a1b2a1ba81a25151a950a951b8b198b09850989184a0819081a8418031
private theorem box12133_4_gram87_checked : box12133_4_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram87_run (by decide +kernel)

def box12133_4_gram85 : Tree 12 := .split 2 0xa941a041 1 8 (125512587140119) box12133_4_gram86 box12133_4_gram87
private theorem box12133_4_gram85_checked : box12133_4_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram85_run box12133_4_gram85_left_eq box12133_4_gram85_right_eq box12133_4_gram86_checked box12133_4_gram87_checked

def box12133_4_gram83 : Tree 12 := .split 21 0x324051a442a1213054b8ba85b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841 1 10 (53104337942647) box12133_4_gram84 box12133_4_gram85
private theorem box12133_4_gram83_checked : box12133_4_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram82_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram83_run box12133_4_gram83_left_eq box12133_4_gram83_right_eq box12133_4_gram84_checked box12133_4_gram85_checked

private def box12133_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram82_right.bind (run row12133Orientation.signs 11 0xb06260b3b243b384b08432404210b49842a143814081))).map Grid.toRows)
private def box12133_4_gram88_run0 : Option (Grid 12) := box12133_4_gram88_run0Rows.map Grid.ofRows
private theorem box12133_4_gram88_run0_eq : (box12133_4_gram82_right.bind (run row12133Orientation.signs 11 0xb06260b3b243b384b08432404210b49842a143814081)) = box12133_4_gram88_run0 := by decide +kernel

private theorem box12133_4_gram88_run : box12133_4_gram82_right.bind (run row12133Orientation.signs 11 0xb06260b3b243b384b08432404210b49842a143814081) = box12133_4_gram88_run0 :=
  box12133_4_gram88_run0_eq

def box12133_4_gram88 : Tree 12 := .close 11 0xb06260b3b243b384b08432404210b49842a143814081
private theorem box12133_4_gram88_checked : box12133_4_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram88_run (by decide +kernel)

def box12133_4_gram82 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (37426392027441) box12133_4_gram83 box12133_4_gram88
private theorem box12133_4_gram82_checked : box12133_4_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram82_run box12133_4_gram82_left_eq box12133_4_gram82_right_eq box12133_4_gram83_checked box12133_4_gram88_checked

private def box12133_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram81_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_4_gram89_run0 : Option (Grid 12) := box12133_4_gram89_run0Rows.map Grid.ofRows
private theorem box12133_4_gram89_run0_eq : (box12133_4_gram81_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_4_gram89_run0 := by decide +kernel

private theorem box12133_4_gram89_run : box12133_4_gram81_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_4_gram89_run0 :=
  box12133_4_gram89_run0_eq

private def box12133_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram89_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram89_left : Option (Grid 12) := box12133_4_gram89_leftRows.map Grid.ofRows
private theorem box12133_4_gram89_left_eq : splitChild? row12133Orientation.signs box12133_4_gram89_run0 0 0 4 8 (37426392027441) false = box12133_4_gram89_left := by decide +kernel

private def box12133_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram89_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram89_right : Option (Grid 12) := box12133_4_gram89_rightRows.map Grid.ofRows
private theorem box12133_4_gram89_right_eq : splitChild? row12133Orientation.signs box12133_4_gram89_run0 0 0 4 8 (37426392027441) true = box12133_4_gram89_right := by decide +kernel

private def box12133_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram89_left.bind (run row12133Orientation.signs 22 0xba85b5a151a9ba8551a4518354b85398b4819381ba71a941b7314031b580b198b09891849084ba814081a841))).map Grid.toRows)
private def box12133_4_gram90_run0 : Option (Grid 12) := box12133_4_gram90_run0Rows.map Grid.ofRows
private theorem box12133_4_gram90_run0_eq : (box12133_4_gram89_left.bind (run row12133Orientation.signs 22 0xba85b5a151a9ba8551a4518354b85398b4819381ba71a941b7314031b580b198b09891849084ba814081a841)) = box12133_4_gram90_run0 := by decide +kernel

private theorem box12133_4_gram90_run : box12133_4_gram89_left.bind (run row12133Orientation.signs 22 0xba85b5a151a9ba8551a4518354b85398b4819381ba71a941b7314031b580b198b09891849084ba814081a841) = box12133_4_gram90_run0 :=
  box12133_4_gram90_run0_eq

private def box12133_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram90_run0 0 0 1 10 (53104337942647) false).map Grid.toRows)
private def box12133_4_gram90_left : Option (Grid 12) := box12133_4_gram90_leftRows.map Grid.ofRows
private theorem box12133_4_gram90_left_eq : splitChild? row12133Orientation.signs box12133_4_gram90_run0 0 0 1 10 (53104337942647) false = box12133_4_gram90_left := by decide +kernel

private def box12133_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram90_run0 0 0 1 10 (53104337942647) true).map Grid.toRows)
private def box12133_4_gram90_right : Option (Grid 12) := box12133_4_gram90_rightRows.map Grid.ofRows
private theorem box12133_4_gram90_right_eq : splitChild? row12133Orientation.signs box12133_4_gram90_run0 0 0 1 10 (53104337942647) true = box12133_4_gram90_right := by decide +kernel

private def box12133_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram90_left.bind (run row12133Orientation.signs 19 0xb172b762b2a172a1a271a2512130321021ba51a972b6ba85b7a1b5a1b2a1ba71ba51a251a941))).map Grid.toRows)
private def box12133_4_gram91_run0 : Option (Grid 12) := box12133_4_gram91_run0Rows.map Grid.ofRows
private theorem box12133_4_gram91_run0_eq : (box12133_4_gram90_left.bind (run row12133Orientation.signs 19 0xb172b762b2a172a1a271a2512130321021ba51a972b6ba85b7a1b5a1b2a1ba71ba51a251a941)) = box12133_4_gram91_run0 := by decide +kernel

private theorem box12133_4_gram91_run : box12133_4_gram90_left.bind (run row12133Orientation.signs 19 0xb172b762b2a172a1a271a2512130321021ba51a972b6ba85b7a1b5a1b2a1ba71ba51a251a941) = box12133_4_gram91_run0 :=
  box12133_4_gram91_run0_eq

def box12133_4_gram91 : Tree 12 := .close 19 0xb172b762b2a172a1a271a2512130321021ba51a972b6ba85b7a1b5a1b2a1ba71ba51a251a941
private theorem box12133_4_gram91_checked : box12133_4_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram90_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram91_run (by decide +kernel)

private def box12133_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram90_right.bind (run row12133Orientation.signs 15 0xb052b2a1a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041))).map Grid.toRows)
private def box12133_4_gram92_run0 : Option (Grid 12) := box12133_4_gram92_run0Rows.map Grid.ofRows
private theorem box12133_4_gram92_run0_eq : (box12133_4_gram90_right.bind (run row12133Orientation.signs 15 0xb052b2a1a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041)) = box12133_4_gram92_run0 := by decide +kernel

private theorem box12133_4_gram92_run : box12133_4_gram90_right.bind (run row12133Orientation.signs 15 0xb052b2a1a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041) = box12133_4_gram92_run0 :=
  box12133_4_gram92_run0_eq

def box12133_4_gram92 : Tree 12 := .close 15 0xb052b2a1a2512130321021ba51a950a9ba85b5a1ba81a251a941a841a041
private theorem box12133_4_gram92_checked : box12133_4_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram90_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram92_run (by decide +kernel)

def box12133_4_gram90 : Tree 12 := .split 22 0xba85b5a151a9ba8551a4518354b85398b4819381ba71a941b7314031b580b198b09891849084ba814081a841 1 10 (53104337942647) box12133_4_gram91 box12133_4_gram92
private theorem box12133_4_gram90_checked : box12133_4_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram90_run box12133_4_gram90_left_eq box12133_4_gram90_right_eq box12133_4_gram91_checked box12133_4_gram92_checked

private def box12133_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram89_right.bind (run row12133Orientation.signs 28 0xa2b1a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b184518354b8b498539893844381a841))).map Grid.toRows)
private def box12133_4_gram93_run0 : Option (Grid 12) := box12133_4_gram93_run0Rows.map Grid.ofRows
private theorem box12133_4_gram93_run0_eq : (box12133_4_gram89_right.bind (run row12133Orientation.signs 28 0xa2b1a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b184518354b8b498539893844381a841)) = box12133_4_gram93_run0 := by decide +kernel

private theorem box12133_4_gram93_run : box12133_4_gram89_right.bind (run row12133Orientation.signs 28 0xa2b1a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b184518354b8b498539893844381a841) = box12133_4_gram93_run0 :=
  box12133_4_gram93_run0_eq

def box12133_4_gram93 : Tree 12 := .close 28 0xa2b1a2512130321021baba8551a4b5a1a25154b8ba8551a4b5a154b8ba85b5a1ba41ba8551a4ba84b184518354b8b498539893844381a841
private theorem box12133_4_gram93_checked : box12133_4_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram89_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram93_run (by decide +kernel)

def box12133_4_gram89 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (37426392027441) box12133_4_gram90 box12133_4_gram93
private theorem box12133_4_gram89_checked : box12133_4_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram89_run box12133_4_gram89_left_eq box12133_4_gram89_right_eq box12133_4_gram90_checked box12133_4_gram93_checked

def box12133_4_gram81 : Tree 12 := .split 0 0x0 1 8 (136958655073413) box12133_4_gram82 box12133_4_gram89
private theorem box12133_4_gram81_checked : box12133_4_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram81_run box12133_4_gram81_left_eq box12133_4_gram81_right_eq box12133_4_gram82_checked box12133_4_gram89_checked

def box12133_4_gram67 : Tree 12 := .split 1 0x9184 1 10 (41371205271068) box12133_4_gram68 box12133_4_gram81
private theorem box12133_4_gram67_checked : box12133_4_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram67_run box12133_4_gram67_left_eq box12133_4_gram67_right_eq box12133_4_gram68_checked box12133_4_gram81_checked

private def box12133_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram66_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_4_gram94_run0 : Option (Grid 12) := box12133_4_gram94_run0Rows.map Grid.ofRows
private theorem box12133_4_gram94_run0_eq : (box12133_4_gram66_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_4_gram94_run0 := by decide +kernel

private theorem box12133_4_gram94_run : box12133_4_gram66_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_4_gram94_run0 :=
  box12133_4_gram94_run0_eq

private def box12133_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram94_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram94_left : Option (Grid 12) := box12133_4_gram94_leftRows.map Grid.ofRows
private theorem box12133_4_gram94_left_eq : splitChild? row12133Orientation.signs box12133_4_gram94_run0 0 0 1 10 (41371205271068) false = box12133_4_gram94_left := by decide +kernel

private def box12133_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram94_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram94_right : Option (Grid 12) := box12133_4_gram94_rightRows.map Grid.ofRows
private theorem box12133_4_gram94_right_eq : splitChild? row12133Orientation.signs box12133_4_gram94_run0 0 0 1 10 (41371205271068) true = box12133_4_gram94_right := by decide +kernel

private def box12133_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram94_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_4_gram95_run0 : Option (Grid 12) := box12133_4_gram95_run0Rows.map Grid.ofRows
private theorem box12133_4_gram95_run0_eq : (box12133_4_gram94_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_4_gram95_run0 := by decide +kernel

private theorem box12133_4_gram95_run : box12133_4_gram94_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_4_gram95_run0 :=
  box12133_4_gram95_run0_eq

private def box12133_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram95_run0 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram95_left : Option (Grid 12) := box12133_4_gram95_leftRows.map Grid.ofRows
private theorem box12133_4_gram95_left_eq : splitChild? row12133Orientation.signs box12133_4_gram95_run0 0 0 1 8 (136958655073413) false = box12133_4_gram95_left := by decide +kernel

private def box12133_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram95_run0 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram95_right : Option (Grid 12) := box12133_4_gram95_rightRows.map Grid.ofRows
private theorem box12133_4_gram95_right_eq : splitChild? row12133Orientation.signs box12133_4_gram95_run0 0 0 1 8 (136958655073413) true = box12133_4_gram95_right := by decide +kernel

private def box12133_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram95_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081))).map Grid.toRows)
private def box12133_4_gram96_run0 : Option (Grid 12) := box12133_4_gram96_run0Rows.map Grid.ofRows
private theorem box12133_4_gram96_run0_eq : (box12133_4_gram95_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081)) = box12133_4_gram96_run0 := by decide +kernel

private theorem box12133_4_gram96_run : box12133_4_gram95_left.bind (run row12133Orientation.signs 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081) = box12133_4_gram96_run0 :=
  box12133_4_gram96_run0_eq

def box12133_4_gram96 : Tree 12 := .close 17 0xb731b721b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081
private theorem box12133_4_gram96_checked : box12133_4_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram96_run (by decide +kernel)

private def box12133_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram95_right.bind (run row12133Orientation.signs 10 0x75a1518390314210539893849184438140818031))).map Grid.toRows)
private def box12133_4_gram97_run0 : Option (Grid 12) := box12133_4_gram97_run0Rows.map Grid.ofRows
private theorem box12133_4_gram97_run0_eq : (box12133_4_gram95_right.bind (run row12133Orientation.signs 10 0x75a1518390314210539893849184438140818031)) = box12133_4_gram97_run0 := by decide +kernel

private theorem box12133_4_gram97_run : box12133_4_gram95_right.bind (run row12133Orientation.signs 10 0x75a1518390314210539893849184438140818031) = box12133_4_gram97_run0 :=
  box12133_4_gram97_run0_eq

private def box12133_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram97_run0 0 0 4 8 (76469296226503) false).map Grid.toRows)
private def box12133_4_gram97_left : Option (Grid 12) := box12133_4_gram97_leftRows.map Grid.ofRows
private theorem box12133_4_gram97_left_eq : splitChild? row12133Orientation.signs box12133_4_gram97_run0 0 0 4 8 (76469296226503) false = box12133_4_gram97_left := by decide +kernel

private def box12133_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram97_run0 0 0 4 8 (76469296226503) true).map Grid.toRows)
private def box12133_4_gram97_right : Option (Grid 12) := box12133_4_gram97_rightRows.map Grid.ofRows
private theorem box12133_4_gram97_right_eq : splitChild? row12133Orientation.signs box12133_4_gram97_run0 0 0 4 8 (76469296226503) true = box12133_4_gram97_right := by decide +kernel

private def box12133_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram97_left.bind (run row12133Orientation.signs 32 0x9065908460b340b365b263b260b250b2b052b5a1b2a1ba71ba51a2512130321021b772b6b7a6b184b0845183b243b7a1b5a1ba71b751ba41b7315380b4985398b1985098ba84b3849384918490844381))).map Grid.toRows)
private def box12133_4_gram98_run0 : Option (Grid 12) := box12133_4_gram98_run0Rows.map Grid.ofRows
private theorem box12133_4_gram98_run0_eq : (box12133_4_gram97_left.bind (run row12133Orientation.signs 32 0x9065908460b340b365b263b260b250b2b052b5a1b2a1ba71ba51a2512130321021b772b6b7a6b184b0845183b243b7a1b5a1ba71b751ba41b7315380b4985398b1985098ba84b3849384918490844381)) = box12133_4_gram98_run0 := by decide +kernel

private def box12133_4_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram98_run0.bind (run row12133Orientation.signs 8 0x9065908460b340b365b263b260b250b2))).map Grid.toRows)
private def box12133_4_gram98_run32 : Option (Grid 12) := box12133_4_gram98_run32Rows.map Grid.ofRows
private theorem box12133_4_gram98_run32_eq : (box12133_4_gram98_run0.bind (run row12133Orientation.signs 8 0x9065908460b340b365b263b260b250b2)) = box12133_4_gram98_run32 := by decide +kernel

private theorem box12133_4_gram98_run : box12133_4_gram97_left.bind (run row12133Orientation.signs 40 0x9065908460b340b365b263b260b250b2b052b5a1b2a1ba71ba51a2512130321021b772b6b7a6b184b0845183b243b7a1b5a1ba71b751ba41b7315380b4985398b1985098ba84b3849384918490844381) = box12133_4_gram98_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x9065908460b340b365b263b260b250b2b052b5a1b2a1ba71ba51a2512130321021b772b6b7a6b184b0845183b243b7a1b5a1ba71b751ba41b7315380b4985398b1985098ba84b3849384918490844381 box12133_4_gram98_run0_eq (box12133_4_gram98_run32_eq)

def box12133_4_gram98 : Tree 12 := .close 40 0x9065908460b340b365b263b260b250b2b052b5a1b2a1ba71ba51a2512130321021b772b6b7a6b184b0845183b243b7a1b5a1ba71b751ba41b7315380b4985398b1985098ba84b3849384918490844381
private theorem box12133_4_gram98_checked : box12133_4_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram98_run (by decide +kernel)

private def box12133_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram97_right.bind (run row12133Orientation.signs 18 0x312021a55183a2b1b2a1ba71b751ba41b73153805398b198519850989384918490844381))).map Grid.toRows)
private def box12133_4_gram99_run0 : Option (Grid 12) := box12133_4_gram99_run0Rows.map Grid.ofRows
private theorem box12133_4_gram99_run0_eq : (box12133_4_gram97_right.bind (run row12133Orientation.signs 18 0x312021a55183a2b1b2a1ba71b751ba41b73153805398b198519850989384918490844381)) = box12133_4_gram99_run0 := by decide +kernel

private theorem box12133_4_gram99_run : box12133_4_gram97_right.bind (run row12133Orientation.signs 18 0x312021a55183a2b1b2a1ba71b751ba41b73153805398b198519850989384918490844381) = box12133_4_gram99_run0 :=
  box12133_4_gram99_run0_eq

def box12133_4_gram99 : Tree 12 := .close 18 0x312021a55183a2b1b2a1ba71b751ba41b73153805398b198519850989384918490844381
private theorem box12133_4_gram99_checked : box12133_4_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram99_run (by decide +kernel)

def box12133_4_gram97 : Tree 12 := .split 10 0x75a1518390314210539893849184438140818031 4 8 (76469296226503) box12133_4_gram98 box12133_4_gram99
private theorem box12133_4_gram97_checked : box12133_4_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram97_run box12133_4_gram97_left_eq box12133_4_gram97_right_eq box12133_4_gram98_checked box12133_4_gram99_checked

def box12133_4_gram95 : Tree 12 := .split 1 0x42a1 1 8 (136958655073413) box12133_4_gram96 box12133_4_gram97
private theorem box12133_4_gram95_checked : box12133_4_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram95_run box12133_4_gram95_left_eq box12133_4_gram95_right_eq box12133_4_gram96_checked box12133_4_gram97_checked

private def box12133_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram94_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_4_gram100_run0 : Option (Grid 12) := box12133_4_gram100_run0Rows.map Grid.ofRows
private theorem box12133_4_gram100_run0_eq : (box12133_4_gram94_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_4_gram100_run0 := by decide +kernel

private theorem box12133_4_gram100_run : box12133_4_gram94_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_4_gram100_run0 :=
  box12133_4_gram100_run0_eq

private def box12133_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram100_run0 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram100_left : Option (Grid 12) := box12133_4_gram100_leftRows.map Grid.ofRows
private theorem box12133_4_gram100_left_eq : splitChild? row12133Orientation.signs box12133_4_gram100_run0 0 0 1 8 (136958655073413) false = box12133_4_gram100_left := by decide +kernel

private def box12133_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram100_run0 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram100_right : Option (Grid 12) := box12133_4_gram100_rightRows.map Grid.ofRows
private theorem box12133_4_gram100_right_eq : splitChild? row12133Orientation.signs box12133_4_gram100_run0 0 0 1 8 (136958655073413) true = box12133_4_gram100_right := by decide +kernel

private def box12133_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram100_left.bind (run row12133Orientation.signs 28 0xb32121b02130b120321021b772b6b27172b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram101_run0 : Option (Grid 12) := box12133_4_gram101_run0Rows.map Grid.ofRows
private theorem box12133_4_gram101_run0_eq : (box12133_4_gram100_left.bind (run row12133Orientation.signs 28 0xb32121b02130b120321021b772b6b27172b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031)) = box12133_4_gram101_run0 := by decide +kernel

private theorem box12133_4_gram101_run : box12133_4_gram100_left.bind (run row12133Orientation.signs 28 0xb32121b02130b120321021b772b6b27172b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031) = box12133_4_gram101_run0 :=
  box12133_4_gram101_run0_eq

def box12133_4_gram101 : Tree 12 := .close 28 0xb32121b02130b120321021b772b6b27172b6b062b7a12130ba8560b3b243b731b58032404210b198ba84b3849184b08443814081a8418031
private theorem box12133_4_gram101_checked : box12133_4_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram101_run (by decide +kernel)

private def box12133_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram100_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031))).map Grid.toRows)
private def box12133_4_gram102_run0 : Option (Grid 12) := box12133_4_gram102_run0Rows.map Grid.ofRows
private theorem box12133_4_gram102_run0_eq : (box12133_4_gram100_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031)) = box12133_4_gram102_run0 := by decide +kernel

private theorem box12133_4_gram102_run : box12133_4_gram100_right.bind (run row12133Orientation.signs 9 0x5183b580421053989384b084438140818031) = box12133_4_gram102_run0 :=
  box12133_4_gram102_run0_eq

private def box12133_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram102_run0 0 0 4 8 (76469296226503) false).map Grid.toRows)
private def box12133_4_gram102_left : Option (Grid 12) := box12133_4_gram102_leftRows.map Grid.ofRows
private theorem box12133_4_gram102_left_eq : splitChild? row12133Orientation.signs box12133_4_gram102_run0 0 0 4 8 (76469296226503) false = box12133_4_gram102_left := by decide +kernel

private def box12133_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram102_run0 0 0 4 8 (76469296226503) true).map Grid.toRows)
private def box12133_4_gram102_right : Option (Grid 12) := box12133_4_gram102_rightRows.map Grid.ofRows
private theorem box12133_4_gram102_right_eq : splitChild? row12133Orientation.signs box12133_4_gram102_run0 0 0 4 8 (76469296226503) true = box12133_4_gram102_right := by decide +kernel

private def box12133_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram102_left.bind (run row12133Orientation.signs 32 0xb2a1ba71ba51a251b731b3212130321021b772b6b7a651a4b7a1b271ba4154b8a6b772b6b7a6ba85b1845183b243b7a1b5a1ba41b4985398b198ba85ba84b384938491844381a841))).map Grid.toRows)
private def box12133_4_gram103_run0 : Option (Grid 12) := box12133_4_gram103_run0Rows.map Grid.ofRows
private theorem box12133_4_gram103_run0_eq : (box12133_4_gram102_left.bind (run row12133Orientation.signs 32 0xb2a1ba71ba51a251b731b3212130321021b772b6b7a651a4b7a1b271ba4154b8a6b772b6b7a6ba85b1845183b243b7a1b5a1ba41b4985398b198ba85ba84b384938491844381a841)) = box12133_4_gram103_run0 := by decide +kernel

private def box12133_4_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram103_run0.bind (run row12133Orientation.signs 4 0xb2a1ba71ba51a251))).map Grid.toRows)
private def box12133_4_gram103_run32 : Option (Grid 12) := box12133_4_gram103_run32Rows.map Grid.ofRows
private theorem box12133_4_gram103_run32_eq : (box12133_4_gram103_run0.bind (run row12133Orientation.signs 4 0xb2a1ba71ba51a251)) = box12133_4_gram103_run32 := by decide +kernel

private theorem box12133_4_gram103_run : box12133_4_gram102_left.bind (run row12133Orientation.signs 36 0xb2a1ba71ba51a251b731b3212130321021b772b6b7a651a4b7a1b271ba4154b8a6b772b6b7a6ba85b1845183b243b7a1b5a1ba41b4985398b198ba85ba84b384938491844381a841) = box12133_4_gram103_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb2a1ba71ba51a251b731b3212130321021b772b6b7a651a4b7a1b271ba4154b8a6b772b6b7a6ba85b1845183b243b7a1b5a1ba41b4985398b198ba85ba84b384938491844381a841 box12133_4_gram103_run0_eq (box12133_4_gram103_run32_eq)

def box12133_4_gram103 : Tree 12 := .close 36 0xb2a1ba71ba51a251b731b3212130321021b772b6b7a651a4b7a1b271ba4154b8a6b772b6b7a6ba85b1845183b243b7a1b5a1ba41b4985398b198ba85ba84b384938491844381a841
private theorem box12133_4_gram103_checked : box12133_4_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram103_run (by decide +kernel)

private def box12133_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram102_right.bind (run row12133Orientation.signs 17 0x218021308210321021b772b682a5a2b1b7a1b2a1ba71b731b198ba85ba849184a841))).map Grid.toRows)
private def box12133_4_gram104_run0 : Option (Grid 12) := box12133_4_gram104_run0Rows.map Grid.ofRows
private theorem box12133_4_gram104_run0_eq : (box12133_4_gram102_right.bind (run row12133Orientation.signs 17 0x218021308210321021b772b682a5a2b1b7a1b2a1ba71b731b198ba85ba849184a841)) = box12133_4_gram104_run0 := by decide +kernel

private theorem box12133_4_gram104_run : box12133_4_gram102_right.bind (run row12133Orientation.signs 17 0x218021308210321021b772b682a5a2b1b7a1b2a1ba71b731b198ba85ba849184a841) = box12133_4_gram104_run0 :=
  box12133_4_gram104_run0_eq

def box12133_4_gram104 : Tree 12 := .close 17 0x218021308210321021b772b682a5a2b1b7a1b2a1ba71b731b198ba85ba849184a841
private theorem box12133_4_gram104_checked : box12133_4_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram104_run (by decide +kernel)

def box12133_4_gram102 : Tree 12 := .split 9 0x5183b580421053989384b084438140818031 4 8 (76469296226503) box12133_4_gram103 box12133_4_gram104
private theorem box12133_4_gram102_checked : box12133_4_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram102_run box12133_4_gram102_left_eq box12133_4_gram102_right_eq box12133_4_gram103_checked box12133_4_gram104_checked

def box12133_4_gram100 : Tree 12 := .split 1 0x42a1 1 8 (136958655073413) box12133_4_gram101 box12133_4_gram102
private theorem box12133_4_gram100_checked : box12133_4_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram100_run box12133_4_gram100_left_eq box12133_4_gram100_right_eq box12133_4_gram101_checked box12133_4_gram102_checked

def box12133_4_gram94 : Tree 12 := .split 2 0xba84b498 1 10 (41371205271068) box12133_4_gram95 box12133_4_gram100
private theorem box12133_4_gram94_checked : box12133_4_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram66_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram94_run box12133_4_gram94_left_eq box12133_4_gram94_right_eq box12133_4_gram95_checked box12133_4_gram100_checked

def box12133_4_gram66 : Tree 12 := .split 0 0x0 4 8 (56947844126972) box12133_4_gram67 box12133_4_gram94
theorem box12133_4_gram66_checked : box12133_4_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram66_run box12133_4_gram66_left_eq box12133_4_gram66_right_eq box12133_4_gram67_checked box12133_4_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
