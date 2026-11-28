module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_6_gram72_run : box12133_6_gram71_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram71_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram71_left

private def box12133_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram71_left 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram72_left : Option (Grid 12) := box12133_6_gram72_leftRows.map Grid.ofRows
private theorem box12133_6_gram72_left_eq : splitChild? row12133Orientation.signs box12133_6_gram71_left 0 0 4 8 (58814140639893) false = box12133_6_gram72_left := by decide +kernel

private def box12133_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram71_left 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram72_right : Option (Grid 12) := box12133_6_gram72_rightRows.map Grid.ofRows
private theorem box12133_6_gram72_right_eq : splitChild? row12133Orientation.signs box12133_6_gram71_left 0 0 4 8 (58814140639893) true = box12133_6_gram72_right := by decide +kernel

private def box12133_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram72_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_6_gram73_run0 : Option (Grid 12) := box12133_6_gram73_run0Rows.map Grid.ofRows
private theorem box12133_6_gram73_run0_eq : (box12133_6_gram72_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_6_gram73_run0 := by decide +kernel

private theorem box12133_6_gram73_run : box12133_6_gram72_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_6_gram73_run0 :=
  box12133_6_gram73_run0_eq

private def box12133_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram73_left : Option (Grid 12) := box12133_6_gram73_leftRows.map Grid.ofRows
private theorem box12133_6_gram73_left_eq : splitChild? row12133Orientation.signs box12133_6_gram73_run0 0 0 1 10 (43352836386111) false = box12133_6_gram73_left := by decide +kernel

private def box12133_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram73_right : Option (Grid 12) := box12133_6_gram73_rightRows.map Grid.ofRows
private theorem box12133_6_gram73_right_eq : splitChild? row12133Orientation.signs box12133_6_gram73_run0 0 0 1 10 (43352836386111) true = box12133_6_gram73_right := by decide +kernel

private theorem box12133_6_gram74_run : box12133_6_gram73_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram73_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram73_left

private def box12133_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_left 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram74_left : Option (Grid 12) := box12133_6_gram74_leftRows.map Grid.ofRows
private theorem box12133_6_gram74_left_eq : splitChild? row12133Orientation.signs box12133_6_gram73_left 0 0 1 8 (138179019285479) false = box12133_6_gram74_left := by decide +kernel

private def box12133_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_left 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram74_right : Option (Grid 12) := box12133_6_gram74_rightRows.map Grid.ofRows
private theorem box12133_6_gram74_right_eq : splitChild? row12133Orientation.signs box12133_6_gram73_left 0 0 1 8 (138179019285479) true = box12133_6_gram74_right := by decide +kernel

private def box12133_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram74_left.bind (run row12133Orientation.signs 18 0x3240421021303240421021303240421021303240421021303240421042a1438140818031))).map Grid.toRows)
private def box12133_6_gram75_run0 : Option (Grid 12) := box12133_6_gram75_run0Rows.map Grid.ofRows
private theorem box12133_6_gram75_run0_eq : (box12133_6_gram74_left.bind (run row12133Orientation.signs 18 0x3240421021303240421021303240421021303240421021303240421042a1438140818031)) = box12133_6_gram75_run0 := by decide +kernel

private theorem box12133_6_gram75_run : box12133_6_gram74_left.bind (run row12133Orientation.signs 18 0x3240421021303240421021303240421021303240421021303240421042a1438140818031) = box12133_6_gram75_run0 :=
  box12133_6_gram75_run0_eq

private def box12133_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram75_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram75_left : Option (Grid 12) := box12133_6_gram75_leftRows.map Grid.ofRows
private theorem box12133_6_gram75_left_eq : splitChild? row12133Orientation.signs box12133_6_gram75_run0 0 0 4 8 (39439124362935) false = box12133_6_gram75_left := by decide +kernel

private def box12133_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram75_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram75_right : Option (Grid 12) := box12133_6_gram75_rightRows.map Grid.ofRows
private theorem box12133_6_gram75_right_eq : splitChild? row12133Orientation.signs box12133_6_gram75_run0 0 0 4 8 (39439124362935) true = box12133_6_gram75_right := by decide +kernel

private def box12133_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram75_left.bind (run row12133Orientation.signs 23 0x824032404210213032404210213042b3324042102130324042102130b7313240b498b398b1989384918443814081))).map Grid.toRows)
private def box12133_6_gram76_run0 : Option (Grid 12) := box12133_6_gram76_run0Rows.map Grid.ofRows
private theorem box12133_6_gram76_run0_eq : (box12133_6_gram75_left.bind (run row12133Orientation.signs 23 0x824032404210213032404210213042b3324042102130324042102130b7313240b498b398b1989384918443814081)) = box12133_6_gram76_run0 := by decide +kernel

private theorem box12133_6_gram76_run : box12133_6_gram75_left.bind (run row12133Orientation.signs 23 0x824032404210213032404210213042b3324042102130324042102130b7313240b498b398b1989384918443814081) = box12133_6_gram76_run0 :=
  box12133_6_gram76_run0_eq

private def box12133_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram76_run0 0 0 1 10 (31708472236044) false).map Grid.toRows)
private def box12133_6_gram76_left : Option (Grid 12) := box12133_6_gram76_leftRows.map Grid.ofRows
private theorem box12133_6_gram76_left_eq : splitChild? row12133Orientation.signs box12133_6_gram76_run0 0 0 1 10 (31708472236044) false = box12133_6_gram76_left := by decide +kernel

private def box12133_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram76_run0 0 0 1 10 (31708472236044) true).map Grid.toRows)
private def box12133_6_gram76_right : Option (Grid 12) := box12133_6_gram76_rightRows.map Grid.ofRows
private theorem box12133_6_gram76_right_eq : splitChild? row12133Orientation.signs box12133_6_gram76_run0 0 0 1 10 (31708472236044) true = box12133_6_gram76_right := by decide +kernel

private def box12133_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram76_left.bind (run row12133Orientation.signs 17 0x21a772b6b7a6a285b7a1b2a1ba71a871b72172b6a28587b1b7a1ba81ba41a841b231))).map Grid.toRows)
private def box12133_6_gram77_run0 : Option (Grid 12) := box12133_6_gram77_run0Rows.map Grid.ofRows
private theorem box12133_6_gram77_run0_eq : (box12133_6_gram76_left.bind (run row12133Orientation.signs 17 0x21a772b6b7a6a285b7a1b2a1ba71a871b72172b6a28587b1b7a1ba81ba41a841b231)) = box12133_6_gram77_run0 := by decide +kernel

private theorem box12133_6_gram77_run : box12133_6_gram76_left.bind (run row12133Orientation.signs 17 0x21a772b6b7a6a285b7a1b2a1ba71a871b72172b6a28587b1b7a1ba81ba41a841b231) = box12133_6_gram77_run0 :=
  box12133_6_gram77_run0_eq

def box12133_6_gram77 : Tree 12 := .close 17 0x21a772b6b7a6a285b7a1b2a1ba71a871b72172b6a28587b1b7a1ba81ba41a841b231
private theorem box12133_6_gram77_checked : box12133_6_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram77_run (by decide +kernel)

private def box12133_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram76_right.bind (run row12133Orientation.signs 13 0xb276b2a172a1ba71b72172b6a285b7a1ba81ba41a841b2312130))).map Grid.toRows)
private def box12133_6_gram78_run0 : Option (Grid 12) := box12133_6_gram78_run0Rows.map Grid.ofRows
private theorem box12133_6_gram78_run0_eq : (box12133_6_gram76_right.bind (run row12133Orientation.signs 13 0xb276b2a172a1ba71b72172b6a285b7a1ba81ba41a841b2312130)) = box12133_6_gram78_run0 := by decide +kernel

private theorem box12133_6_gram78_run : box12133_6_gram76_right.bind (run row12133Orientation.signs 13 0xb276b2a172a1ba71b72172b6a285b7a1ba81ba41a841b2312130) = box12133_6_gram78_run0 :=
  box12133_6_gram78_run0_eq

def box12133_6_gram78 : Tree 12 := .close 13 0xb276b2a172a1ba71b72172b6a285b7a1ba81ba41a841b2312130
private theorem box12133_6_gram78_checked : box12133_6_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram76_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram78_run (by decide +kernel)

def box12133_6_gram76 : Tree 12 := .split 23 0x824032404210213032404210213042b3324042102130324042102130b7313240b498b398b1989384918443814081 1 10 (31708472236044) box12133_6_gram77 box12133_6_gram78
private theorem box12133_6_gram76_checked : box12133_6_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram75_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram76_run box12133_6_gram76_left_eq box12133_6_gram76_right_eq box12133_6_gram77_checked box12133_6_gram78_checked

private def box12133_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram75_right.bind (run row12133Orientation.signs 17 0x312021b3324021404320b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_6_gram79_run0 : Option (Grid 12) := box12133_6_gram79_run0Rows.map Grid.ofRows
private theorem box12133_6_gram79_run0_eq : (box12133_6_gram75_right.bind (run row12133Orientation.signs 17 0x312021b3324021404320b384b18442b332404210b498b398b1989384438140812130)) = box12133_6_gram79_run0 := by decide +kernel

private theorem box12133_6_gram79_run : box12133_6_gram75_right.bind (run row12133Orientation.signs 17 0x312021b3324021404320b384b18442b332404210b498b398b1989384438140812130) = box12133_6_gram79_run0 :=
  box12133_6_gram79_run0_eq

def box12133_6_gram79 : Tree 12 := .close 17 0x312021b3324021404320b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_6_gram79_checked : box12133_6_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram79_run (by decide +kernel)

def box12133_6_gram75 : Tree 12 := .split 18 0x3240421021303240421021303240421021303240421021303240421042a1438140818031 4 8 (39439124362935) box12133_6_gram76 box12133_6_gram79
private theorem box12133_6_gram75_checked : box12133_6_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram75_run box12133_6_gram75_left_eq box12133_6_gram75_right_eq box12133_6_gram76_checked box12133_6_gram79_checked

private def box12133_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram74_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_6_gram80_run0 : Option (Grid 12) := box12133_6_gram80_run0Rows.map Grid.ofRows
private theorem box12133_6_gram80_run0_eq : (box12133_6_gram74_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_6_gram80_run0 := by decide +kernel

private theorem box12133_6_gram80_run : box12133_6_gram74_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_6_gram80_run0 :=
  box12133_6_gram80_run0_eq

private def box12133_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram80_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram80_left : Option (Grid 12) := box12133_6_gram80_leftRows.map Grid.ofRows
private theorem box12133_6_gram80_left_eq : splitChild? row12133Orientation.signs box12133_6_gram80_run0 0 0 4 8 (39439124362935) false = box12133_6_gram80_left := by decide +kernel

private def box12133_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram80_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram80_right : Option (Grid 12) := box12133_6_gram80_rightRows.map Grid.ofRows
private theorem box12133_6_gram80_right_eq : splitChild? row12133Orientation.signs box12133_6_gram80_run0 0 0 4 8 (39439124362935) true = box12133_6_gram80_right := by decide +kernel

private def box12133_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram80_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381))).map Grid.toRows)
private def box12133_6_gram81_run0 : Option (Grid 12) := box12133_6_gram81_run0Rows.map Grid.ofRows
private theorem box12133_6_gram81_run0_eq : (box12133_6_gram80_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381)) = box12133_6_gram81_run0 := by decide +kernel

private theorem box12133_6_gram81_run : box12133_6_gram80_left.bind (run row12133Orientation.signs 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381) = box12133_6_gram81_run0 :=
  box12133_6_gram81_run0_eq

private def box12133_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram81_run0 0 0 1 10 (31708472236044) false).map Grid.toRows)
private def box12133_6_gram81_left : Option (Grid 12) := box12133_6_gram81_leftRows.map Grid.ofRows
private theorem box12133_6_gram81_left_eq : splitChild? row12133Orientation.signs box12133_6_gram81_run0 0 0 1 10 (31708472236044) false = box12133_6_gram81_left := by decide +kernel

private def box12133_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram81_run0 0 0 1 10 (31708472236044) true).map Grid.toRows)
private def box12133_6_gram81_right : Option (Grid 12) := box12133_6_gram81_rightRows.map Grid.ofRows
private theorem box12133_6_gram81_right_eq : splitChild? row12133Orientation.signs box12133_6_gram81_run0 0 0 1 10 (31708472236044) true = box12133_6_gram81_right := by decide +kernel

private def box12133_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram81_left.bind (run row12133Orientation.signs 23 0x10b3b062b2312130321021b7b7a66072ba7172b6b7a6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841))).map Grid.toRows)
private def box12133_6_gram82_run0 : Option (Grid 12) := box12133_6_gram82_run0Rows.map Grid.ofRows
private theorem box12133_6_gram82_run0_eq : (box12133_6_gram81_left.bind (run row12133Orientation.signs 23 0x10b3b062b2312130321021b7b7a66072ba7172b6b7a6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841)) = box12133_6_gram82_run0 := by decide +kernel

private theorem box12133_6_gram82_run : box12133_6_gram81_left.bind (run row12133Orientation.signs 23 0x10b3b062b2312130321021b7b7a66072ba7172b6b7a6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841) = box12133_6_gram82_run0 :=
  box12133_6_gram82_run0_eq

def box12133_6_gram82 : Tree 12 := .close 23 0x10b3b062b2312130321021b7b7a66072ba7172b6b7a6b271a6b772b670b3b7a1ba71b27172b6b7a1ba81ba41a841
private theorem box12133_6_gram82_checked : box12133_6_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram82_run (by decide +kernel)

private def box12133_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram81_right.bind (run row12133Orientation.signs 32 0x21a772b6b276a2959285b76292a172a1a251b231b7212130321092b882a521a5a27172b6b7a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841))).map Grid.toRows)
private def box12133_6_gram83_run0 : Option (Grid 12) := box12133_6_gram83_run0Rows.map Grid.ofRows
private theorem box12133_6_gram83_run0_eq : (box12133_6_gram81_right.bind (run row12133Orientation.signs 32 0x21a772b6b276a2959285b76292a172a1a251b231b7212130321092b882a521a5a27172b6b7a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841)) = box12133_6_gram83_run0 := by decide +kernel

private def box12133_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram83_run0.bind (run row12133Orientation.signs 2 0x21a772b6))).map Grid.toRows)
private def box12133_6_gram83_run32 : Option (Grid 12) := box12133_6_gram83_run32Rows.map Grid.ofRows
private theorem box12133_6_gram83_run32_eq : (box12133_6_gram83_run0.bind (run row12133Orientation.signs 2 0x21a772b6)) = box12133_6_gram83_run32 := by decide +kernel

private theorem box12133_6_gram83_run : box12133_6_gram81_right.bind (run row12133Orientation.signs 34 0x21a772b6b276a2959285b76292a172a1a251b231b7212130321092b882a521a5a27172b6b7a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841) = box12133_6_gram83_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x21a772b6b276a2959285b76292a172a1a251b231b7212130321092b882a521a5a27172b6b7a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841 box12133_6_gram83_run0_eq (box12133_6_gram83_run32_eq)

def box12133_6_gram83 : Tree 12 := .close 34 0x21a772b6b276a2959285b76292a172a1a251b231b7212130321092b882a521a5a27172b6b7a1b2a1a25151a9ba8551a4b5a154b8ba85b5a1ba7151a4ba81ba41a941a841
private theorem box12133_6_gram83_checked : box12133_6_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram83_run (by decide +kernel)

def box12133_6_gram81 : Tree 12 := .split 16 0x54b8b580b0985183b2319031b3985398b4819381b731b498b198938491844381 1 10 (31708472236044) box12133_6_gram82 box12133_6_gram83
private theorem box12133_6_gram81_checked : box12133_6_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram81_run box12133_6_gram81_left_eq box12133_6_gram81_right_eq box12133_6_gram82_checked box12133_6_gram83_checked

private def box12133_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram80_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081))).map Grid.toRows)
private def box12133_6_gram84_run0 : Option (Grid 12) := box12133_6_gram84_run0Rows.map Grid.ofRows
private theorem box12133_6_gram84_run0_eq : (box12133_6_gram80_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081)) = box12133_6_gram84_run0 := by decide +kernel

private theorem box12133_6_gram84_run : box12133_6_gram80_right.bind (run row12133Orientation.signs 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081) = box12133_6_gram84_run0 :=
  box12133_6_gram84_run0_eq

private def box12133_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram84_run0 0 0 1 10 (31708472236044) false).map Grid.toRows)
private def box12133_6_gram84_left : Option (Grid 12) := box12133_6_gram84_leftRows.map Grid.ofRows
private theorem box12133_6_gram84_left_eq : splitChild? row12133Orientation.signs box12133_6_gram84_run0 0 0 1 10 (31708472236044) false = box12133_6_gram84_left := by decide +kernel

private def box12133_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram84_run0 0 0 1 10 (31708472236044) true).map Grid.toRows)
private def box12133_6_gram84_right : Option (Grid 12) := box12133_6_gram84_rightRows.map Grid.ofRows
private theorem box12133_6_gram84_right_eq : splitChild? row12133Orientation.signs box12133_6_gram84_run0 0 0 1 10 (31708472236044) true = box12133_6_gram84_right := by decide +kernel

private def box12133_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram84_left.bind (run row12133Orientation.signs 32 0x715221303210518772b621a575a1b2a1a271a251518772b6b7a187a175a1b271518772b6ba8587b3b7a1b5a1b2a1a871a2105187ba8587b3b7a1b5a1ba71a871ba85ba8487b3b7a175a1a871ba41a841a041))).map Grid.toRows)
private def box12133_6_gram85_run0 : Option (Grid 12) := box12133_6_gram85_run0Rows.map Grid.ofRows
private theorem box12133_6_gram85_run0_eq : (box12133_6_gram84_left.bind (run row12133Orientation.signs 32 0x715221303210518772b621a575a1b2a1a271a251518772b6b7a187a175a1b271518772b6ba8587b3b7a1b5a1b2a1a871a2105187ba8587b3b7a1b5a1ba71a871ba85ba8487b3b7a175a1a871ba41a841a041)) = box12133_6_gram85_run0 := by decide +kernel

private def box12133_6_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram85_run0.bind (run row12133Orientation.signs 9 0x715221303210518772b621a575a1b2a1a271))).map Grid.toRows)
private def box12133_6_gram85_run32 : Option (Grid 12) := box12133_6_gram85_run32Rows.map Grid.ofRows
private theorem box12133_6_gram85_run32_eq : (box12133_6_gram85_run0.bind (run row12133Orientation.signs 9 0x715221303210518772b621a575a1b2a1a271)) = box12133_6_gram85_run32 := by decide +kernel

private theorem box12133_6_gram85_run : box12133_6_gram84_left.bind (run row12133Orientation.signs 41 0x715221303210518772b621a575a1b2a1a271a251518772b6b7a187a175a1b271518772b6ba8587b3b7a1b5a1b2a1a871a2105187ba8587b3b7a1b5a1ba71a871ba85ba8487b3b7a175a1a871ba41a841a041) = box12133_6_gram85_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x715221303210518772b621a575a1b2a1a271a251518772b6b7a187a175a1b271518772b6ba8587b3b7a1b5a1b2a1a871a2105187ba8587b3b7a1b5a1ba71a871ba85ba8487b3b7a175a1a871ba41a841a041 box12133_6_gram85_run0_eq (box12133_6_gram85_run32_eq)

def box12133_6_gram85 : Tree 12 := .close 41 0x715221303210518772b621a575a1b2a1a271a251518772b6b7a187a175a1b271518772b6ba8587b3b7a1b5a1b2a1a871a2105187ba8587b3b7a1b5a1ba71a871ba85ba8487b3b7a175a1a871ba41a841a041
private theorem box12133_6_gram85_checked : box12133_6_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram84_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram85_run (by decide +kernel)

private def box12133_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram84_right.bind (run row12133Orientation.signs 16 0x3120217575a172b6b7a1b2a1a251ba8551a454b8b5a1ba71ba8551a4ba84a841))).map Grid.toRows)
private def box12133_6_gram86_run0 : Option (Grid 12) := box12133_6_gram86_run0Rows.map Grid.ofRows
private theorem box12133_6_gram86_run0_eq : (box12133_6_gram84_right.bind (run row12133Orientation.signs 16 0x3120217575a172b6b7a1b2a1a251ba8551a454b8b5a1ba71ba8551a4ba84a841)) = box12133_6_gram86_run0 := by decide +kernel

private theorem box12133_6_gram86_run : box12133_6_gram84_right.bind (run row12133Orientation.signs 16 0x3120217575a172b6b7a1b2a1a251ba8551a454b8b5a1ba71ba8551a4ba84a841) = box12133_6_gram86_run0 :=
  box12133_6_gram86_run0_eq

def box12133_6_gram86 : Tree 12 := .close 16 0x3120217575a172b6b7a1b2a1a251ba8551a454b8b5a1ba71ba8551a4ba84a841
private theorem box12133_6_gram86_checked : box12133_6_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram86_run (by decide +kernel)

def box12133_6_gram84 : Tree 12 := .split 15 0x54b887b3b731b580ba84b384b184b0845183b4985398b198938443814081 1 10 (31708472236044) box12133_6_gram85 box12133_6_gram86
private theorem box12133_6_gram84_checked : box12133_6_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram84_run box12133_6_gram84_left_eq box12133_6_gram84_right_eq box12133_6_gram85_checked box12133_6_gram86_checked

def box12133_6_gram80 : Tree 12 := .split 1 0x8031 4 8 (39439124362935) box12133_6_gram81 box12133_6_gram84
private theorem box12133_6_gram80_checked : box12133_6_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram80_run box12133_6_gram80_left_eq box12133_6_gram80_right_eq box12133_6_gram81_checked box12133_6_gram84_checked

def box12133_6_gram74 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram75 box12133_6_gram80
private theorem box12133_6_gram74_checked : box12133_6_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram74_run box12133_6_gram74_left_eq box12133_6_gram74_right_eq box12133_6_gram75_checked box12133_6_gram80_checked

private theorem box12133_6_gram87_run : box12133_6_gram73_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram73_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram73_right

private def box12133_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_right 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram87_left : Option (Grid 12) := box12133_6_gram87_leftRows.map Grid.ofRows
private theorem box12133_6_gram87_left_eq : splitChild? row12133Orientation.signs box12133_6_gram73_right 0 0 1 8 (138179019285479) false = box12133_6_gram87_left := by decide +kernel

private def box12133_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram73_right 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram87_right : Option (Grid 12) := box12133_6_gram87_rightRows.map Grid.ofRows
private theorem box12133_6_gram87_right_eq : splitChild? row12133Orientation.signs box12133_6_gram73_right 0 0 1 8 (138179019285479) true = box12133_6_gram87_right := by decide +kernel

private def box12133_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram87_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_6_gram88_run0 : Option (Grid 12) := box12133_6_gram88_run0Rows.map Grid.ofRows
private theorem box12133_6_gram88_run0_eq : (box12133_6_gram87_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_6_gram88_run0 := by decide +kernel

private theorem box12133_6_gram88_run : box12133_6_gram87_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_6_gram88_run0 :=
  box12133_6_gram88_run0_eq

private def box12133_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram88_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram88_left : Option (Grid 12) := box12133_6_gram88_leftRows.map Grid.ofRows
private theorem box12133_6_gram88_left_eq : splitChild? row12133Orientation.signs box12133_6_gram88_run0 0 0 4 8 (39439124362935) false = box12133_6_gram88_left := by decide +kernel

private def box12133_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram88_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram88_right : Option (Grid 12) := box12133_6_gram88_rightRows.map Grid.ofRows
private theorem box12133_6_gram88_right_eq : splitChild? row12133Orientation.signs box12133_6_gram88_run0 0 0 4 8 (39439124362935) true = box12133_6_gram88_right := by decide +kernel

private def box12133_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram88_left.bind (run row12133Orientation.signs 20 0x324051a442a1213054b8b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841))).map Grid.toRows)
private def box12133_6_gram89_run0 : Option (Grid 12) := box12133_6_gram89_run0Rows.map Grid.ofRows
private theorem box12133_6_gram89_run0_eq : (box12133_6_gram88_left.bind (run row12133Orientation.signs 20 0x324051a442a1213054b8b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841)) = box12133_6_gram89_run0 := by decide +kernel

private theorem box12133_6_gram89_run : box12133_6_gram88_left.bind (run row12133Orientation.signs 20 0x324051a442a1213054b8b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841) = box12133_6_gram89_run0 :=
  box12133_6_gram89_run0_eq

private def box12133_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram89_run0 0 0 1 10 (54997200536177) false).map Grid.toRows)
private def box12133_6_gram89_left : Option (Grid 12) := box12133_6_gram89_leftRows.map Grid.ofRows
private theorem box12133_6_gram89_left_eq : splitChild? row12133Orientation.signs box12133_6_gram89_run0 0 0 1 10 (54997200536177) false = box12133_6_gram89_left := by decide +kernel

private def box12133_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram89_run0 0 0 1 10 (54997200536177) true).map Grid.toRows)
private def box12133_6_gram89_right : Option (Grid 12) := box12133_6_gram89_rightRows.map Grid.ofRows
private theorem box12133_6_gram89_right_eq : splitChild? row12133Orientation.signs box12133_6_gram89_run0 0 0 1 10 (54997200536177) true = box12133_6_gram89_right := by decide +kernel

private def box12133_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram89_left.bind (run row12133Orientation.signs 29 0xb3212130321021b3b1a2b2a12130321021baba85a285b5a182404210ba85b5a142a12130ba85b5a13240421051a9ba8542a1ba71a941a8412130))).map Grid.toRows)
private def box12133_6_gram90_run0 : Option (Grid 12) := box12133_6_gram90_run0Rows.map Grid.ofRows
private theorem box12133_6_gram90_run0_eq : (box12133_6_gram89_left.bind (run row12133Orientation.signs 29 0xb3212130321021b3b1a2b2a12130321021baba85a285b5a182404210ba85b5a142a12130ba85b5a13240421051a9ba8542a1ba71a941a8412130)) = box12133_6_gram90_run0 := by decide +kernel

private theorem box12133_6_gram90_run : box12133_6_gram89_left.bind (run row12133Orientation.signs 29 0xb3212130321021b3b1a2b2a12130321021baba85a285b5a182404210ba85b5a142a12130ba85b5a13240421051a9ba8542a1ba71a941a8412130) = box12133_6_gram90_run0 :=
  box12133_6_gram90_run0_eq

def box12133_6_gram90 : Tree 12 := .close 29 0xb3212130321021b3b1a2b2a12130321021baba85a285b5a182404210ba85b5a142a12130ba85b5a13240421051a9ba8542a1ba71a941a8412130
private theorem box12133_6_gram90_checked : box12133_6_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram89_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram90_run (by decide +kernel)

private def box12133_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram89_right.bind (run row12133Orientation.signs 4 0xba8551a4a941a041))).map Grid.toRows)
private def box12133_6_gram91_run0 : Option (Grid 12) := box12133_6_gram91_run0Rows.map Grid.ofRows
private theorem box12133_6_gram91_run0_eq : (box12133_6_gram89_right.bind (run row12133Orientation.signs 4 0xba8551a4a941a041)) = box12133_6_gram91_run0 := by decide +kernel

private theorem box12133_6_gram91_run : box12133_6_gram89_right.bind (run row12133Orientation.signs 4 0xba8551a4a941a041) = box12133_6_gram91_run0 :=
  box12133_6_gram91_run0_eq

private def box12133_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram91_run0 0 0 1 8 (126813200085218) false).map Grid.toRows)
private def box12133_6_gram91_left : Option (Grid 12) := box12133_6_gram91_leftRows.map Grid.ofRows
private theorem box12133_6_gram91_left_eq : splitChild? row12133Orientation.signs box12133_6_gram91_run0 0 0 1 8 (126813200085218) false = box12133_6_gram91_left := by decide +kernel

private def box12133_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram91_run0 0 0 1 8 (126813200085218) true).map Grid.toRows)
private def box12133_6_gram91_right : Option (Grid 12) := box12133_6_gram91_rightRows.map Grid.ofRows
private theorem box12133_6_gram91_right_eq : splitChild? row12133Orientation.signs box12133_6_gram91_run0 0 0 1 8 (126813200085218) true = box12133_6_gram91_right := by decide +kernel

private def box12133_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram91_left.bind (run row12133Orientation.signs 17 0xb3212130321021baba85a28582404210b398b198b5a142a1ba8193814081a8418031))).map Grid.toRows)
private def box12133_6_gram92_run0 : Option (Grid 12) := box12133_6_gram92_run0Rows.map Grid.ofRows
private theorem box12133_6_gram92_run0_eq : (box12133_6_gram91_left.bind (run row12133Orientation.signs 17 0xb3212130321021baba85a28582404210b398b198b5a142a1ba8193814081a8418031)) = box12133_6_gram92_run0 := by decide +kernel

private theorem box12133_6_gram92_run : box12133_6_gram91_left.bind (run row12133Orientation.signs 17 0xb3212130321021baba85a28582404210b398b198b5a142a1ba8193814081a8418031) = box12133_6_gram92_run0 :=
  box12133_6_gram92_run0_eq

def box12133_6_gram92 : Tree 12 := .close 17 0xb3212130321021baba85a28582404210b398b198b5a142a1ba8193814081a8418031
private theorem box12133_6_gram92_checked : box12133_6_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram91_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram92_run (by decide +kernel)

private def box12133_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram91_right.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1ba81a25151a950a951b8b198b0985098ba8591849084b5a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_6_gram93_run0 : Option (Grid 12) := box12133_6_gram93_run0Rows.map Grid.ofRows
private theorem box12133_6_gram93_run0_eq : (box12133_6_gram91_right.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1ba81a25151a950a951b8b198b0985098ba8591849084b5a1ba81a08190814081a8418031)) = box12133_6_gram93_run0 := by decide +kernel

private theorem box12133_6_gram93_run : box12133_6_gram91_right.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1ba81a25151a950a951b8b198b0985098ba8591849084b5a1ba81a08190814081a8418031) = box12133_6_gram93_run0 :=
  box12133_6_gram93_run0_eq

def box12133_6_gram93 : Tree 12 := .close 21 0xb052b5a1b2a1ba81a25151a950a951b8b198b0985098ba8591849084b5a1ba81a08190814081a8418031
private theorem box12133_6_gram93_checked : box12133_6_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram91_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram93_run (by decide +kernel)

def box12133_6_gram91 : Tree 12 := .split 4 0xba8551a4a941a041 1 8 (126813200085218) box12133_6_gram92 box12133_6_gram93
private theorem box12133_6_gram91_checked : box12133_6_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram91_run box12133_6_gram91_left_eq box12133_6_gram91_right_eq box12133_6_gram92_checked box12133_6_gram93_checked

def box12133_6_gram89 : Tree 12 := .split 20 0x324051a442a1213054b8b731b5803240421051b8b498b198b0989184908442a1ba8143814081a841 1 10 (54997200536177) box12133_6_gram90 box12133_6_gram91
private theorem box12133_6_gram89_checked : box12133_6_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram89_run box12133_6_gram89_left_eq box12133_6_gram89_right_eq box12133_6_gram90_checked box12133_6_gram91_checked

private def box12133_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram88_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b243b384b08432404210b49842a14081))).map Grid.toRows)
private def box12133_6_gram94_run0 : Option (Grid 12) := box12133_6_gram94_run0Rows.map Grid.ofRows
private theorem box12133_6_gram94_run0_eq : (box12133_6_gram88_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b243b384b08432404210b49842a14081)) = box12133_6_gram94_run0 := by decide +kernel

private theorem box12133_6_gram94_run : box12133_6_gram88_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b243b384b08432404210b49842a14081) = box12133_6_gram94_run0 :=
  box12133_6_gram94_run0_eq

def box12133_6_gram94 : Tree 12 := .close 11 0x40b8b06260b3b243b384b08432404210b49842a14081
private theorem box12133_6_gram94_checked : box12133_6_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram88_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram94_run (by decide +kernel)

def box12133_6_gram88 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (39439124362935) box12133_6_gram89 box12133_6_gram94
private theorem box12133_6_gram88_checked : box12133_6_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram88_run box12133_6_gram88_left_eq box12133_6_gram88_right_eq box12133_6_gram89_checked box12133_6_gram94_checked

private def box12133_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram87_right.bind (run row12133Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box12133_6_gram95_run0 : Option (Grid 12) := box12133_6_gram95_run0Rows.map Grid.ofRows
private theorem box12133_6_gram95_run0_eq : (box12133_6_gram87_right.bind (run row12133Orientation.signs 2 0x93818031)) = box12133_6_gram95_run0 := by decide +kernel

private theorem box12133_6_gram95_run : box12133_6_gram87_right.bind (run row12133Orientation.signs 2 0x93818031) = box12133_6_gram95_run0 :=
  box12133_6_gram95_run0_eq

private def box12133_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram95_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram95_left : Option (Grid 12) := box12133_6_gram95_leftRows.map Grid.ofRows
private theorem box12133_6_gram95_left_eq : splitChild? row12133Orientation.signs box12133_6_gram95_run0 0 0 4 8 (39439124362935) false = box12133_6_gram95_left := by decide +kernel

private def box12133_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram95_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram95_right : Option (Grid 12) := box12133_6_gram95_rightRows.map Grid.ofRows
private theorem box12133_6_gram95_right_eq : splitChild? row12133Orientation.signs box12133_6_gram95_run0 0 0 4 8 (39439124362935) true = box12133_6_gram95_right := by decide +kernel

private def box12133_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram95_left.bind (run row12133Orientation.signs 24 0x51a9ba8551a4b58054b8b09851839031b580b3985398b09850989381a94190314031b498b1989384918443814081a841))).map Grid.toRows)
private def box12133_6_gram96_run0 : Option (Grid 12) := box12133_6_gram96_run0Rows.map Grid.ofRows
private theorem box12133_6_gram96_run0_eq : (box12133_6_gram95_left.bind (run row12133Orientation.signs 24 0x51a9ba8551a4b58054b8b09851839031b580b3985398b09850989381a94190314031b498b1989384918443814081a841)) = box12133_6_gram96_run0 := by decide +kernel

private theorem box12133_6_gram96_run : box12133_6_gram95_left.bind (run row12133Orientation.signs 24 0x51a9ba8551a4b58054b8b09851839031b580b3985398b09850989381a94190314031b498b1989384918443814081a841) = box12133_6_gram96_run0 :=
  box12133_6_gram96_run0_eq

private def box12133_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram96_run0 0 0 1 10 (54997200536177) false).map Grid.toRows)
private def box12133_6_gram96_left : Option (Grid 12) := box12133_6_gram96_leftRows.map Grid.ofRows
private theorem box12133_6_gram96_left_eq : splitChild? row12133Orientation.signs box12133_6_gram96_run0 0 0 1 10 (54997200536177) false = box12133_6_gram96_left := by decide +kernel

private def box12133_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram96_run0 0 0 1 10 (54997200536177) true).map Grid.toRows)
private def box12133_6_gram96_right : Option (Grid 12) := box12133_6_gram96_rightRows.map Grid.ofRows
private theorem box12133_6_gram96_right_eq : splitChild? row12133Orientation.signs box12133_6_gram96_run0 0 0 1 10 (54997200536177) true = box12133_6_gram96_right := by decide +kernel

private def box12133_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram96_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba72b6ba85b7a1b5a175a1b2a1a25151a9ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_6_gram97_run0 : Option (Grid 12) := box12133_6_gram97_run0Rows.map Grid.ofRows
private theorem box12133_6_gram97_run0_eq : (box12133_6_gram96_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba72b6ba85b7a1b5a175a1b2a1a25151a9ba85b5a1ba81a941a841)) = box12133_6_gram97_run0 := by decide +kernel

private theorem box12133_6_gram97_run : box12133_6_gram96_left.bind (run row12133Orientation.signs 27 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba72b6ba85b7a1b5a175a1b2a1a25151a9ba85b5a1ba81a941a841) = box12133_6_gram97_run0 :=
  box12133_6_gram97_run0_eq

def box12133_6_gram97 : Tree 12 := .close 27 0xb3212130321021b772b6b276b762b7a1b2a1a25172512130321021ba72b6ba85b7a1b5a175a1b2a1a25151a9ba85b5a1ba81a941a841
private theorem box12133_6_gram97_checked : box12133_6_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram97_run (by decide +kernel)

private def box12133_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram96_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a1b581a25151a950a9ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_6_gram98_run0 : Option (Grid 12) := box12133_6_gram98_run0Rows.map Grid.ofRows
private theorem box12133_6_gram98_run0_eq : (box12133_6_gram96_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a1b581a25151a950a9ba85b5a1ba81a941a841a041)) = box12133_6_gram98_run0 := by decide +kernel

private theorem box12133_6_gram98_run : box12133_6_gram96_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a1b581a25151a950a9ba85b5a1ba81a941a841a041) = box12133_6_gram98_run0 :=
  box12133_6_gram98_run0_eq

def box12133_6_gram98 : Tree 12 := .close 13 0x10b3b052b2a1b581a25151a950a9ba85b5a1ba81a941a841a041
private theorem box12133_6_gram98_checked : box12133_6_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram96_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram98_run (by decide +kernel)

def box12133_6_gram96 : Tree 12 := .split 24 0x51a9ba8551a4b58054b8b09851839031b580b3985398b09850989381a94190314031b498b1989384918443814081a841 1 10 (54997200536177) box12133_6_gram97 box12133_6_gram98
private theorem box12133_6_gram96_checked : box12133_6_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram96_run box12133_6_gram96_left_eq box12133_6_gram96_right_eq box12133_6_gram97_checked box12133_6_gram98_checked

private def box12133_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram95_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_6_gram99_run0 : Option (Grid 12) := box12133_6_gram99_run0Rows.map Grid.ofRows
private theorem box12133_6_gram99_run0_eq : (box12133_6_gram95_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841)) = box12133_6_gram99_run0 := by decide +kernel

private theorem box12133_6_gram99_run : box12133_6_gram95_right.bind (run row12133Orientation.signs 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841) = box12133_6_gram99_run0 :=
  box12133_6_gram99_run0_eq

private def box12133_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram99_run0 0 0 1 10 (54997200536177) false).map Grid.toRows)
private def box12133_6_gram99_left : Option (Grid 12) := box12133_6_gram99_leftRows.map Grid.ofRows
private theorem box12133_6_gram99_left_eq : splitChild? row12133Orientation.signs box12133_6_gram99_run0 0 0 1 10 (54997200536177) false = box12133_6_gram99_left := by decide +kernel

private def box12133_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram99_run0 0 0 1 10 (54997200536177) true).map Grid.toRows)
private def box12133_6_gram99_right : Option (Grid 12) := box12133_6_gram99_rightRows.map Grid.ofRows
private theorem box12133_6_gram99_right_eq : splitChild? row12133Orientation.signs box12133_6_gram99_run0 0 0 1 10 (54997200536177) true = box12133_6_gram99_right := by decide +kernel

private def box12133_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram99_left.bind (run row12133Orientation.signs 12 0x21a551a4a2b12130321021ba54b8ba85b5a1a251ba41a841))).map Grid.toRows)
private def box12133_6_gram100_run0 : Option (Grid 12) := box12133_6_gram100_run0Rows.map Grid.ofRows
private theorem box12133_6_gram100_run0_eq : (box12133_6_gram99_left.bind (run row12133Orientation.signs 12 0x21a551a4a2b12130321021ba54b8ba85b5a1a251ba41a841)) = box12133_6_gram100_run0 := by decide +kernel

private theorem box12133_6_gram100_run : box12133_6_gram99_left.bind (run row12133Orientation.signs 12 0x21a551a4a2b12130321021ba54b8ba85b5a1a251ba41a841) = box12133_6_gram100_run0 :=
  box12133_6_gram100_run0_eq

def box12133_6_gram100 : Tree 12 := .close 12 0x21a551a4a2b12130321021ba54b8ba85b5a1a251ba41a841
private theorem box12133_6_gram100_checked : box12133_6_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram100_run (by decide +kernel)

private def box12133_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram99_right.bind (run row12133Orientation.signs 11 0xa2b1a2512130321021baba8551a4b5a1a251ba41a841))).map Grid.toRows)
private def box12133_6_gram101_run0 : Option (Grid 12) := box12133_6_gram101_run0Rows.map Grid.ofRows
private theorem box12133_6_gram101_run0_eq : (box12133_6_gram99_right.bind (run row12133Orientation.signs 11 0xa2b1a2512130321021baba8551a4b5a1a251ba41a841)) = box12133_6_gram101_run0 := by decide +kernel

private theorem box12133_6_gram101_run : box12133_6_gram99_right.bind (run row12133Orientation.signs 11 0xa2b1a2512130321021baba8551a4b5a1a251ba41a841) = box12133_6_gram101_run0 :=
  box12133_6_gram101_run0_eq

def box12133_6_gram101 : Tree 12 := .close 11 0xa2b1a2512130321021baba8551a4b5a1a251ba41a841
private theorem box12133_6_gram101_checked : box12133_6_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram99_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram101_run (by decide +kernel)

def box12133_6_gram99 : Tree 12 := .split 15 0x51a454b8ba85b580ba84b184b0845183b4985398b198938443814081a841 1 10 (54997200536177) box12133_6_gram100 box12133_6_gram101
private theorem box12133_6_gram99_checked : box12133_6_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram99_run box12133_6_gram99_left_eq box12133_6_gram99_right_eq box12133_6_gram100_checked box12133_6_gram101_checked

def box12133_6_gram95 : Tree 12 := .split 2 0x93818031 4 8 (39439124362935) box12133_6_gram96 box12133_6_gram99
private theorem box12133_6_gram95_checked : box12133_6_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram95_run box12133_6_gram95_left_eq box12133_6_gram95_right_eq box12133_6_gram96_checked box12133_6_gram99_checked

def box12133_6_gram87 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram88 box12133_6_gram95
private theorem box12133_6_gram87_checked : box12133_6_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram87_run box12133_6_gram87_left_eq box12133_6_gram87_right_eq box12133_6_gram88_checked box12133_6_gram95_checked

def box12133_6_gram73 : Tree 12 := .split 1 0x9184 1 10 (43352836386111) box12133_6_gram74 box12133_6_gram87
private theorem box12133_6_gram73_checked : box12133_6_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram73_run box12133_6_gram73_left_eq box12133_6_gram73_right_eq box12133_6_gram74_checked box12133_6_gram87_checked

private def box12133_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram72_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_6_gram102_run0 : Option (Grid 12) := box12133_6_gram102_run0Rows.map Grid.ofRows
private theorem box12133_6_gram102_run0_eq : (box12133_6_gram72_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_6_gram102_run0 := by decide +kernel

private theorem box12133_6_gram102_run : box12133_6_gram72_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_6_gram102_run0 :=
  box12133_6_gram102_run0_eq

private def box12133_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram102_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram102_left : Option (Grid 12) := box12133_6_gram102_leftRows.map Grid.ofRows
private theorem box12133_6_gram102_left_eq : splitChild? row12133Orientation.signs box12133_6_gram102_run0 0 0 1 10 (43352836386111) false = box12133_6_gram102_left := by decide +kernel

private def box12133_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram102_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram102_right : Option (Grid 12) := box12133_6_gram102_rightRows.map Grid.ofRows
private theorem box12133_6_gram102_right_eq : splitChild? row12133Orientation.signs box12133_6_gram102_run0 0 0 1 10 (43352836386111) true = box12133_6_gram102_right := by decide +kernel

private def box12133_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram102_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_6_gram103_run0 : Option (Grid 12) := box12133_6_gram103_run0Rows.map Grid.ofRows
private theorem box12133_6_gram103_run0_eq : (box12133_6_gram102_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_6_gram103_run0 := by decide +kernel

private theorem box12133_6_gram103_run : box12133_6_gram102_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_6_gram103_run0 :=
  box12133_6_gram103_run0_eq

private def box12133_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram103_run0 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram103_left : Option (Grid 12) := box12133_6_gram103_leftRows.map Grid.ofRows
private theorem box12133_6_gram103_left_eq : splitChild? row12133Orientation.signs box12133_6_gram103_run0 0 0 1 8 (138179019285479) false = box12133_6_gram103_left := by decide +kernel

private def box12133_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram103_run0 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram103_right : Option (Grid 12) := box12133_6_gram103_rightRows.map Grid.ofRows
private theorem box12133_6_gram103_right_eq : splitChild? row12133Orientation.signs box12133_6_gram103_run0 0 0 1 8 (138179019285479) true = box12133_6_gram103_right := by decide +kernel

private def box12133_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram103_left.bind (run row12133Orientation.signs 17 0x72b1b731b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081))).map Grid.toRows)
private def box12133_6_gram104_run0 : Option (Grid 12) := box12133_6_gram104_run0Rows.map Grid.ofRows
private theorem box12133_6_gram104_run0_eq : (box12133_6_gram103_left.bind (run row12133Orientation.signs 17 0x72b1b731b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081)) = box12133_6_gram104_run0 := by decide +kernel

private theorem box12133_6_gram104_run : box12133_6_gram103_left.bind (run row12133Orientation.signs 17 0x72b1b731b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081) = box12133_6_gram104_run0 :=
  box12133_6_gram104_run0_eq

def box12133_6_gram104 : Tree 12 := .close 17 0x72b1b731b3212130321021b772b6b243b7a1ba41b73132404210b198918443814081
private theorem box12133_6_gram104_checked : box12133_6_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram104_run (by decide +kernel)

private def box12133_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram103_right.bind (run row12133Orientation.signs 3 0x421040818031))).map Grid.toRows)
private def box12133_6_gram105_run0 : Option (Grid 12) := box12133_6_gram105_run0Rows.map Grid.ofRows
private theorem box12133_6_gram105_run0_eq : (box12133_6_gram103_right.bind (run row12133Orientation.signs 3 0x421040818031)) = box12133_6_gram105_run0 := by decide +kernel

private theorem box12133_6_gram105_run : box12133_6_gram103_right.bind (run row12133Orientation.signs 3 0x421040818031) = box12133_6_gram105_run0 :=
  box12133_6_gram105_run0_eq

private def box12133_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram105_run0 0 0 4 8 (78189156916851) false).map Grid.toRows)
private def box12133_6_gram105_left : Option (Grid 12) := box12133_6_gram105_leftRows.map Grid.ofRows
private theorem box12133_6_gram105_left_eq : splitChild? row12133Orientation.signs box12133_6_gram105_run0 0 0 4 8 (78189156916851) false = box12133_6_gram105_left := by decide +kernel

private def box12133_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram105_run0 0 0 4 8 (78189156916851) true).map Grid.toRows)
private def box12133_6_gram105_right : Option (Grid 12) := box12133_6_gram105_rightRows.map Grid.ofRows
private theorem box12133_6_gram105_right_eq : splitChild? row12133Orientation.signs box12133_6_gram105_run0 0 0 4 8 (78189156916851) true = box12133_6_gram105_right := by decide +kernel

private def box12133_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram105_left.bind (run row12133Orientation.signs 26 0x32b12130321021b772b6b7a6b7a1ba71b271ba5172b6b1845183b243b7a1ba41b731b580b4985398b198b38493849184b0844381))).map Grid.toRows)
private def box12133_6_gram106_run0 : Option (Grid 12) := box12133_6_gram106_run0Rows.map Grid.ofRows
private theorem box12133_6_gram106_run0_eq : (box12133_6_gram105_left.bind (run row12133Orientation.signs 26 0x32b12130321021b772b6b7a6b7a1ba71b271ba5172b6b1845183b243b7a1ba41b731b580b4985398b198b38493849184b0844381)) = box12133_6_gram106_run0 := by decide +kernel

private theorem box12133_6_gram106_run : box12133_6_gram105_left.bind (run row12133Orientation.signs 26 0x32b12130321021b772b6b7a6b7a1ba71b271ba5172b6b1845183b243b7a1ba41b731b580b4985398b198b38493849184b0844381) = box12133_6_gram106_run0 :=
  box12133_6_gram106_run0_eq

def box12133_6_gram106 : Tree 12 := .close 26 0x32b12130321021b772b6b7a6b7a1ba71b271ba5172b6b1845183b243b7a1ba41b731b580b4985398b198b38493849184b0844381
private theorem box12133_6_gram106_checked : box12133_6_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram105_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram106_run (by decide +kernel)

private def box12133_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram105_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b38491844381))).map Grid.toRows)
private def box12133_6_gram107_run0 : Option (Grid 12) := box12133_6_gram107_run0Rows.map Grid.ofRows
private theorem box12133_6_gram107_run0_eq : (box12133_6_gram105_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b38491844381)) = box12133_6_gram107_run0 := by decide +kernel

private theorem box12133_6_gram107_run : box12133_6_gram105_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b38491844381) = box12133_6_gram107_run0 :=
  box12133_6_gram107_run0_eq

def box12133_6_gram107 : Tree 12 := .close 15 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b38491844381
private theorem box12133_6_gram107_checked : box12133_6_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram105_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram107_run (by decide +kernel)

def box12133_6_gram105 : Tree 12 := .split 3 0x421040818031 4 8 (78189156916851) box12133_6_gram106 box12133_6_gram107
private theorem box12133_6_gram105_checked : box12133_6_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram105_run box12133_6_gram105_left_eq box12133_6_gram105_right_eq box12133_6_gram106_checked box12133_6_gram107_checked

def box12133_6_gram103 : Tree 12 := .split 1 0x42a1 1 8 (138179019285479) box12133_6_gram104 box12133_6_gram105
private theorem box12133_6_gram103_checked : box12133_6_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram103_run box12133_6_gram103_left_eq box12133_6_gram103_right_eq box12133_6_gram104_checked box12133_6_gram105_checked

private def box12133_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram102_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_6_gram108_run0 : Option (Grid 12) := box12133_6_gram108_run0Rows.map Grid.ofRows
private theorem box12133_6_gram108_run0_eq : (box12133_6_gram102_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_6_gram108_run0 := by decide +kernel

private theorem box12133_6_gram108_run : box12133_6_gram102_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_6_gram108_run0 :=
  box12133_6_gram108_run0_eq

private def box12133_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram108_run0 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram108_left : Option (Grid 12) := box12133_6_gram108_leftRows.map Grid.ofRows
private theorem box12133_6_gram108_left_eq : splitChild? row12133Orientation.signs box12133_6_gram108_run0 0 0 1 8 (138179019285479) false = box12133_6_gram108_left := by decide +kernel

private def box12133_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram108_run0 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram108_right : Option (Grid 12) := box12133_6_gram108_rightRows.map Grid.ofRows
private theorem box12133_6_gram108_right_eq : splitChild? row12133Orientation.signs box12133_6_gram108_run0 0 0 1 8 (138179019285479) true = box12133_6_gram108_right := by decide +kernel

private def box12133_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram108_left.bind (run row12133Orientation.signs 24 0x32404210b24342a1213032404210518342a1213060b3b7319031324042105398b198b38493849184b084438140818031))).map Grid.toRows)
private def box12133_6_gram109_run0 : Option (Grid 12) := box12133_6_gram109_run0Rows.map Grid.ofRows
private theorem box12133_6_gram109_run0_eq : (box12133_6_gram108_left.bind (run row12133Orientation.signs 24 0x32404210b24342a1213032404210518342a1213060b3b7319031324042105398b198b38493849184b084438140818031)) = box12133_6_gram109_run0 := by decide +kernel

private theorem box12133_6_gram109_run : box12133_6_gram108_left.bind (run row12133Orientation.signs 24 0x32404210b24342a1213032404210518342a1213060b3b7319031324042105398b198b38493849184b084438140818031) = box12133_6_gram109_run0 :=
  box12133_6_gram109_run0_eq

private def box12133_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram109_run0 0 0 4 8 (78189156916851) false).map Grid.toRows)
private def box12133_6_gram109_left : Option (Grid 12) := box12133_6_gram109_leftRows.map Grid.ofRows
private theorem box12133_6_gram109_left_eq : splitChild? row12133Orientation.signs box12133_6_gram109_run0 0 0 4 8 (78189156916851) false = box12133_6_gram109_left := by decide +kernel

private def box12133_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram109_run0 0 0 4 8 (78189156916851) true).map Grid.toRows)
private def box12133_6_gram109_right : Option (Grid 12) := box12133_6_gram109_rightRows.map Grid.ofRows
private theorem box12133_6_gram109_right_eq : splitChild? row12133Orientation.signs box12133_6_gram109_run0 0 0 4 8 (78189156916851) true = box12133_6_gram109_right := by decide +kernel

private def box12133_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram109_left.bind (run row12133Orientation.signs 10 0x72b1b271b72121b0b19872b69184b084b0622130))).map Grid.toRows)
private def box12133_6_gram110_run0 : Option (Grid 12) := box12133_6_gram110_run0Rows.map Grid.ofRows
private theorem box12133_6_gram110_run0_eq : (box12133_6_gram109_left.bind (run row12133Orientation.signs 10 0x72b1b271b72121b0b19872b69184b084b0622130)) = box12133_6_gram110_run0 := by decide +kernel

private theorem box12133_6_gram110_run : box12133_6_gram109_left.bind (run row12133Orientation.signs 10 0x72b1b271b72121b0b19872b69184b084b0622130) = box12133_6_gram110_run0 :=
  box12133_6_gram110_run0_eq

def box12133_6_gram110 : Tree 12 := .close 10 0x72b1b271b72121b0b19872b69184b084b0622130
private theorem box12133_6_gram110_checked : box12133_6_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram110_run (by decide +kernel)

private def box12133_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram109_right.bind (run row12133Orientation.signs 20 0xb2a1ba71a251b731b72121b05180b2404210b498b1985198509872b69184b0849084b243b0624081))).map Grid.toRows)
private def box12133_6_gram111_run0 : Option (Grid 12) := box12133_6_gram111_run0Rows.map Grid.ofRows
private theorem box12133_6_gram111_run0_eq : (box12133_6_gram109_right.bind (run row12133Orientation.signs 20 0xb2a1ba71a251b731b72121b05180b2404210b498b1985198509872b69184b0849084b243b0624081)) = box12133_6_gram111_run0 := by decide +kernel

private theorem box12133_6_gram111_run : box12133_6_gram109_right.bind (run row12133Orientation.signs 20 0xb2a1ba71a251b731b72121b05180b2404210b498b1985198509872b69184b0849084b243b0624081) = box12133_6_gram111_run0 :=
  box12133_6_gram111_run0_eq

def box12133_6_gram111 : Tree 12 := .close 20 0xb2a1ba71a251b731b72121b05180b2404210b498b1985198509872b69184b0849084b243b0624081
private theorem box12133_6_gram111_checked : box12133_6_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram111_run (by decide +kernel)

def box12133_6_gram109 : Tree 12 := .split 24 0x32404210b24342a1213032404210518342a1213060b3b7319031324042105398b198b38493849184b084438140818031 4 8 (78189156916851) box12133_6_gram110 box12133_6_gram111
private theorem box12133_6_gram109_checked : box12133_6_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram108_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram109_run box12133_6_gram109_left_eq box12133_6_gram109_right_eq box12133_6_gram110_checked box12133_6_gram111_checked

private def box12133_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram108_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031))).map Grid.toRows)
private def box12133_6_gram112_run0 : Option (Grid 12) := box12133_6_gram112_run0Rows.map Grid.ofRows
private theorem box12133_6_gram112_run0_eq : (box12133_6_gram108_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031)) = box12133_6_gram112_run0 := by decide +kernel

private theorem box12133_6_gram112_run : box12133_6_gram108_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031) = box12133_6_gram112_run0 :=
  box12133_6_gram112_run0_eq

private def box12133_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram112_run0 0 0 4 8 (78189156916851) false).map Grid.toRows)
private def box12133_6_gram112_left : Option (Grid 12) := box12133_6_gram112_leftRows.map Grid.ofRows
private theorem box12133_6_gram112_left_eq : splitChild? row12133Orientation.signs box12133_6_gram112_run0 0 0 4 8 (78189156916851) false = box12133_6_gram112_left := by decide +kernel

private def box12133_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram112_run0 0 0 4 8 (78189156916851) true).map Grid.toRows)
private def box12133_6_gram112_right : Option (Grid 12) := box12133_6_gram112_rightRows.map Grid.ofRows
private theorem box12133_6_gram112_right_eq : splitChild? row12133Orientation.signs box12133_6_gram112_run0 0 0 4 8 (78189156916851) true = box12133_6_gram112_right := by decide +kernel

private def box12133_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram112_left.bind (run row12133Orientation.signs 31 0xb3212130b120321021baba85a8b4b062b5a1b2a1ba51a25151a460b354b8b384b184b0845183b5a1ba41b4985398b198ba85ba849384b18491844381a841))).map Grid.toRows)
private def box12133_6_gram113_run0 : Option (Grid 12) := box12133_6_gram113_run0Rows.map Grid.ofRows
private theorem box12133_6_gram113_run0_eq : (box12133_6_gram112_left.bind (run row12133Orientation.signs 31 0xb3212130b120321021baba85a8b4b062b5a1b2a1ba51a25151a460b354b8b384b184b0845183b5a1ba41b4985398b198ba85ba849384b18491844381a841)) = box12133_6_gram113_run0 := by decide +kernel

private theorem box12133_6_gram113_run : box12133_6_gram112_left.bind (run row12133Orientation.signs 31 0xb3212130b120321021baba85a8b4b062b5a1b2a1ba51a25151a460b354b8b384b184b0845183b5a1ba41b4985398b198ba85ba849384b18491844381a841) = box12133_6_gram113_run0 :=
  box12133_6_gram113_run0_eq

def box12133_6_gram113 : Tree 12 := .close 31 0xb3212130b120321021baba85a8b4b062b5a1b2a1ba51a25151a460b354b8b384b184b0845183b5a1ba41b4985398b198ba85ba849384b18491844381a841
private theorem box12133_6_gram113_checked : box12133_6_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram112_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram113_run (by decide +kernel)

private def box12133_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram112_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba84b384918443814081a841))).map Grid.toRows)
private def box12133_6_gram114_run0 : Option (Grid 12) := box12133_6_gram114_run0Rows.map Grid.ofRows
private theorem box12133_6_gram114_run0_eq : (box12133_6_gram112_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba84b384918443814081a841)) = box12133_6_gram114_run0 := by decide +kernel

private theorem box12133_6_gram114_run : box12133_6_gram112_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba84b384918443814081a841) = box12133_6_gram114_run0 :=
  box12133_6_gram114_run0_eq

def box12133_6_gram114 : Tree 12 := .close 20 0xb3212130321021b772b6b384b243b7a1b73132404210b498b198ba85ba84b384918443814081a841
private theorem box12133_6_gram114_checked : box12133_6_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram112_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram114_run (by decide +kernel)

def box12133_6_gram112 : Tree 12 := .split 8 0x5183b58053989384b084438140818031 4 8 (78189156916851) box12133_6_gram113 box12133_6_gram114
private theorem box12133_6_gram112_checked : box12133_6_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram108_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram112_run box12133_6_gram112_left_eq box12133_6_gram112_right_eq box12133_6_gram113_checked box12133_6_gram114_checked

def box12133_6_gram108 : Tree 12 := .split 1 0x42a1 1 8 (138179019285479) box12133_6_gram109 box12133_6_gram112
private theorem box12133_6_gram108_checked : box12133_6_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram108_run box12133_6_gram108_left_eq box12133_6_gram108_right_eq box12133_6_gram109_checked box12133_6_gram112_checked

def box12133_6_gram102 : Tree 12 := .split 2 0xba84b498 1 10 (43352836386111) box12133_6_gram103 box12133_6_gram108
private theorem box12133_6_gram102_checked : box12133_6_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram102_run box12133_6_gram102_left_eq box12133_6_gram102_right_eq box12133_6_gram103_checked box12133_6_gram108_checked

def box12133_6_gram72 : Tree 12 := .split 0 0x0 4 8 (58814140639893) box12133_6_gram73 box12133_6_gram102
theorem box12133_6_gram72_checked : box12133_6_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram72_run box12133_6_gram72_left_eq box12133_6_gram72_right_eq box12133_6_gram73_checked box12133_6_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
