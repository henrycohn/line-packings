module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram78_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_7_gram79_run0 : Option (Grid 12) := box12133_7_gram79_run0Rows.map Grid.ofRows
private theorem box12133_7_gram79_run0_eq : (box12133_7_gram78_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_7_gram79_run0 := by decide +kernel

private theorem box12133_7_gram79_run : box12133_7_gram78_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_7_gram79_run0 :=
  box12133_7_gram79_run0_eq

private def box12133_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram79_left : Option (Grid 12) := box12133_7_gram79_leftRows.map Grid.ofRows
private theorem box12133_7_gram79_left_eq : splitChild? row12133Orientation.signs box12133_7_gram79_run0 0 0 1 10 (44346197587929) false = box12133_7_gram79_left := by decide +kernel

private def box12133_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram79_right : Option (Grid 12) := box12133_7_gram79_rightRows.map Grid.ofRows
private theorem box12133_7_gram79_right_eq : splitChild? row12133Orientation.signs box12133_7_gram79_run0 0 0 1 10 (44346197587929) true = box12133_7_gram79_right := by decide +kernel

private theorem box12133_7_gram80_run : box12133_7_gram79_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram79_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram79_left

private def box12133_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_left 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram80_left : Option (Grid 12) := box12133_7_gram80_leftRows.map Grid.ofRows
private theorem box12133_7_gram80_left_eq : splitChild? row12133Orientation.signs box12133_7_gram79_left 0 0 1 8 (138790687257739) false = box12133_7_gram80_left := by decide +kernel

private def box12133_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_left 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram80_right : Option (Grid 12) := box12133_7_gram80_rightRows.map Grid.ofRows
private theorem box12133_7_gram80_right_eq : splitChild? row12133Orientation.signs box12133_7_gram79_left 0 0 1 8 (138790687257739) true = box12133_7_gram80_right := by decide +kernel

private def box12133_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram80_left.bind (run row12133Orientation.signs 10 0x3240421021303240421042a14381408187318031))).map Grid.toRows)
private def box12133_7_gram81_run0 : Option (Grid 12) := box12133_7_gram81_run0Rows.map Grid.ofRows
private theorem box12133_7_gram81_run0_eq : (box12133_7_gram80_left.bind (run row12133Orientation.signs 10 0x3240421021303240421042a14381408187318031)) = box12133_7_gram81_run0 := by decide +kernel

private theorem box12133_7_gram81_run : box12133_7_gram80_left.bind (run row12133Orientation.signs 10 0x3240421021303240421042a14381408187318031) = box12133_7_gram81_run0 :=
  box12133_7_gram81_run0_eq

private def box12133_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram81_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram81_left : Option (Grid 12) := box12133_7_gram81_leftRows.map Grid.ofRows
private theorem box12133_7_gram81_left_eq : splitChild? row12133Orientation.signs box12133_7_gram81_run0 0 0 4 8 (40448106293966) false = box12133_7_gram81_left := by decide +kernel

private def box12133_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram81_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram81_right : Option (Grid 12) := box12133_7_gram81_rightRows.map Grid.ofRows
private theorem box12133_7_gram81_right_eq : splitChild? row12133Orientation.signs box12133_7_gram81_run0 0 0 4 8 (40448106293966) true = box12133_7_gram81_right := by decide +kernel

private def box12133_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram81_left.bind (run row12133Orientation.signs 25 0x42b3824032404210213032404210213042b3324042102130324042102130b3989381b7313240b498b1989384918443814081))).map Grid.toRows)
private def box12133_7_gram82_run0 : Option (Grid 12) := box12133_7_gram82_run0Rows.map Grid.ofRows
private theorem box12133_7_gram82_run0_eq : (box12133_7_gram81_left.bind (run row12133Orientation.signs 25 0x42b3824032404210213032404210213042b3324042102130324042102130b3989381b7313240b498b1989384918443814081)) = box12133_7_gram82_run0 := by decide +kernel

private theorem box12133_7_gram82_run : box12133_7_gram81_left.bind (run row12133Orientation.signs 25 0x42b3824032404210213032404210213042b3324042102130324042102130b3989381b7313240b498b1989384918443814081) = box12133_7_gram82_run0 :=
  box12133_7_gram82_run0_eq

private def box12133_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram82_run0 0 0 1 10 (32746399530354) false).map Grid.toRows)
private def box12133_7_gram82_left : Option (Grid 12) := box12133_7_gram82_leftRows.map Grid.ofRows
private theorem box12133_7_gram82_left_eq : splitChild? row12133Orientation.signs box12133_7_gram82_run0 0 0 1 10 (32746399530354) false = box12133_7_gram82_left := by decide +kernel

private def box12133_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram82_run0 0 0 1 10 (32746399530354) true).map Grid.toRows)
private def box12133_7_gram82_right : Option (Grid 12) := box12133_7_gram82_rightRows.map Grid.ofRows
private theorem box12133_7_gram82_right_eq : splitChild? row12133Orientation.signs box12133_7_gram82_run0 0 0 1 10 (32746399530354) true = box12133_7_gram82_right := by decide +kernel

private def box12133_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram82_left.bind (run row12133Orientation.signs 21 0x21a772b6a285a2b1b7a1b2a1ba71a871a271b7218240421072b6a28587b3b7a1ba81ba41a841b2312130))).map Grid.toRows)
private def box12133_7_gram83_run0 : Option (Grid 12) := box12133_7_gram83_run0Rows.map Grid.ofRows
private theorem box12133_7_gram83_run0_eq : (box12133_7_gram82_left.bind (run row12133Orientation.signs 21 0x21a772b6a285a2b1b7a1b2a1ba71a871a271b7218240421072b6a28587b3b7a1ba81ba41a841b2312130)) = box12133_7_gram83_run0 := by decide +kernel

private theorem box12133_7_gram83_run : box12133_7_gram82_left.bind (run row12133Orientation.signs 21 0x21a772b6a285a2b1b7a1b2a1ba71a871a271b7218240421072b6a28587b3b7a1ba81ba41a841b2312130) = box12133_7_gram83_run0 :=
  box12133_7_gram83_run0_eq

def box12133_7_gram83 : Tree 12 := .close 21 0x21a772b6a285a2b1b7a1b2a1ba71a871a271b7218240421072b6a28587b3b7a1ba81ba41a841b2312130
private theorem box12133_7_gram83_checked : box12133_7_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram83_run (by decide +kernel)

private def box12133_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram82_right.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1ba7132404210a285ba81ba41a84121402130))).map Grid.toRows)
private def box12133_7_gram84_run0 : Option (Grid 12) := box12133_7_gram84_run0Rows.map Grid.ofRows
private theorem box12133_7_gram84_run0_eq : (box12133_7_gram82_right.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1ba7132404210a285ba81ba41a84121402130)) = box12133_7_gram84_run0 := by decide +kernel

private theorem box12133_7_gram84_run : box12133_7_gram82_right.bind (run row12133Orientation.signs 15 0xb3212130321021b3b1a2b2a1ba7132404210a285ba81ba41a84121402130) = box12133_7_gram84_run0 :=
  box12133_7_gram84_run0_eq

def box12133_7_gram84 : Tree 12 := .close 15 0xb3212130321021b3b1a2b2a1ba7132404210a285ba81ba41a84121402130
private theorem box12133_7_gram84_checked : box12133_7_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram84_run (by decide +kernel)

def box12133_7_gram82 : Tree 12 := .split 25 0x42b3824032404210213032404210213042b3324042102130324042102130b3989381b7313240b498b1989384918443814081 1 10 (32746399530354) box12133_7_gram83 box12133_7_gram84
private theorem box12133_7_gram82_checked : box12133_7_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram82_run box12133_7_gram82_left_eq box12133_7_gram82_right_eq box12133_7_gram83_checked box12133_7_gram84_checked

private def box12133_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram81_right.bind (run row12133Orientation.signs 17 0xb3212130321021b32140b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_7_gram85_run0 : Option (Grid 12) := box12133_7_gram85_run0Rows.map Grid.ofRows
private theorem box12133_7_gram85_run0_eq : (box12133_7_gram81_right.bind (run row12133Orientation.signs 17 0xb3212130321021b32140b384b18442b332404210b498b398b1989384438140812130)) = box12133_7_gram85_run0 := by decide +kernel

private theorem box12133_7_gram85_run : box12133_7_gram81_right.bind (run row12133Orientation.signs 17 0xb3212130321021b32140b384b18442b332404210b498b398b1989384438140812130) = box12133_7_gram85_run0 :=
  box12133_7_gram85_run0_eq

def box12133_7_gram85 : Tree 12 := .close 17 0xb3212130321021b32140b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_7_gram85_checked : box12133_7_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram81_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram85_run (by decide +kernel)

def box12133_7_gram81 : Tree 12 := .split 10 0x3240421021303240421042a14381408187318031 4 8 (40448106293966) box12133_7_gram82 box12133_7_gram85
private theorem box12133_7_gram81_checked : box12133_7_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram80_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram81_run box12133_7_gram81_left_eq box12133_7_gram81_right_eq box12133_7_gram82_checked box12133_7_gram85_checked

private def box12133_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram80_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_7_gram86_run0 : Option (Grid 12) := box12133_7_gram86_run0Rows.map Grid.ofRows
private theorem box12133_7_gram86_run0_eq : (box12133_7_gram80_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_7_gram86_run0 := by decide +kernel

private theorem box12133_7_gram86_run : box12133_7_gram80_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_7_gram86_run0 :=
  box12133_7_gram86_run0_eq

private def box12133_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram86_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram86_left : Option (Grid 12) := box12133_7_gram86_leftRows.map Grid.ofRows
private theorem box12133_7_gram86_left_eq : splitChild? row12133Orientation.signs box12133_7_gram86_run0 0 0 4 8 (40448106293966) false = box12133_7_gram86_left := by decide +kernel

private def box12133_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram86_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram86_right : Option (Grid 12) := box12133_7_gram86_rightRows.map Grid.ofRows
private theorem box12133_7_gram86_right_eq : splitChild? row12133Orientation.signs box12133_7_gram86_run0 0 0 4 8 (40448106293966) true = box12133_7_gram86_right := by decide +kernel

private def box12133_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram86_left.bind (run row12133Orientation.signs 14 0x5183b0319031b3985398b4819381b7314031b498b198938491844381))).map Grid.toRows)
private def box12133_7_gram87_run0 : Option (Grid 12) := box12133_7_gram87_run0Rows.map Grid.ofRows
private theorem box12133_7_gram87_run0_eq : (box12133_7_gram86_left.bind (run row12133Orientation.signs 14 0x5183b0319031b3985398b4819381b7314031b498b198938491844381)) = box12133_7_gram87_run0 := by decide +kernel

private theorem box12133_7_gram87_run : box12133_7_gram86_left.bind (run row12133Orientation.signs 14 0x5183b0319031b3985398b4819381b7314031b498b198938491844381) = box12133_7_gram87_run0 :=
  box12133_7_gram87_run0_eq

private def box12133_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram87_run0 0 0 1 10 (32746399530354) false).map Grid.toRows)
private def box12133_7_gram87_left : Option (Grid 12) := box12133_7_gram87_leftRows.map Grid.ofRows
private theorem box12133_7_gram87_left_eq : splitChild? row12133Orientation.signs box12133_7_gram87_run0 0 0 1 10 (32746399530354) false = box12133_7_gram87_left := by decide +kernel

private def box12133_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram87_run0 0 0 1 10 (32746399530354) true).map Grid.toRows)
private def box12133_7_gram87_right : Option (Grid 12) := box12133_7_gram87_rightRows.map Grid.ofRows
private theorem box12133_7_gram87_right_eq : splitChild? row12133Orientation.signs box12133_7_gram87_run0 0 0 1 10 (32746399530354) true = box12133_7_gram87_right := by decide +kernel

private def box12133_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram87_left.bind (run row12133Orientation.signs 31 0xb062b2312130321021b7b7a6607270a1ba712130321021b772b6b7a6ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041))).map Grid.toRows)
private def box12133_7_gram88_run0 : Option (Grid 12) := box12133_7_gram88_run0Rows.map Grid.ofRows
private theorem box12133_7_gram88_run0_eq : (box12133_7_gram87_left.bind (run row12133Orientation.signs 31 0xb062b2312130321021b7b7a6607270a1ba712130321021b772b6b7a6ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041)) = box12133_7_gram88_run0 := by decide +kernel

private theorem box12133_7_gram88_run : box12133_7_gram87_left.bind (run row12133Orientation.signs 31 0xb062b2312130321021b7b7a6607270a1ba712130321021b772b6b7a6ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041) = box12133_7_gram88_run0 :=
  box12133_7_gram88_run0_eq

def box12133_7_gram88 : Tree 12 := .close 31 0xb062b2312130321021b7b7a6607270a1ba712130321021b772b6b7a6ba71b27172b6b7a6a073b271a6b772b670b3a3b1b7a1b2a1ba71ba81ba41a841a041
private theorem box12133_7_gram88_checked : box12133_7_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram88_run (by decide +kernel)

private def box12133_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram87_right.bind (run row12133Orientation.signs 32 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271a89072b670b3a073a3b1b7a1ba8570b3b7a1b5a1b2a1a890ba85a07370b3a3b1b7a1b5a1ba85b5a1a25151a9ba8551a454b8b5a1ba71ba81ba41a941a841a041))).map Grid.toRows)
private def box12133_7_gram89_run0 : Option (Grid 12) := box12133_7_gram89_run0Rows.map Grid.ofRows
private theorem box12133_7_gram89_run0_eq : (box12133_7_gram87_right.bind (run row12133Orientation.signs 32 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271a89072b670b3a073a3b1b7a1ba8570b3b7a1b5a1b2a1a890ba85a07370b3a3b1b7a1b5a1ba85b5a1a25151a9ba8551a454b8b5a1ba71ba81ba41a941a841a041)) = box12133_7_gram89_run0 := by decide +kernel

private def box12133_7_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram89_run0.bind (run row12133Orientation.signs 13 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271))).map Grid.toRows)
private def box12133_7_gram89_run32 : Option (Grid 12) := box12133_7_gram89_run32Rows.map Grid.ofRows
private theorem box12133_7_gram89_run32_eq : (box12133_7_gram89_run0.bind (run row12133Orientation.signs 13 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271)) = box12133_7_gram89_run32 := by decide +kernel

private theorem box12133_7_gram89_run : box12133_7_gram87_right.bind (run row12133Orientation.signs 45 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271a89072b670b3a073a3b1b7a1ba8570b3b7a1b5a1b2a1a890ba85a07370b3a3b1b7a1b5a1ba85b5a1a25151a9ba8551a454b8b5a1ba71ba81ba41a941a841a041) = box12133_7_gram89_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271a89072b670b3a073a3b1b7a1ba8570b3b7a1b5a1b2a1a890ba85a07370b3a3b1b7a1b5a1ba85b5a1a25151a9ba8551a454b8b5a1ba71ba81ba41a941a841a041 box12133_7_gram89_run0_eq (box12133_7_gram89_run32_eq)

private def box12133_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram89_run32 0 0 1 8 (150116134447112) false).map Grid.toRows)
private def box12133_7_gram89_left : Option (Grid 12) := box12133_7_gram89_leftRows.map Grid.ofRows
private theorem box12133_7_gram89_left_eq : splitChild? row12133Orientation.signs box12133_7_gram89_run32 0 0 1 8 (150116134447112) false = box12133_7_gram89_left := by decide +kernel

private def box12133_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram89_run32 0 0 1 8 (150116134447112) true).map Grid.toRows)
private def box12133_7_gram89_right : Option (Grid 12) := box12133_7_gram89_rightRows.map Grid.ofRows
private theorem box12133_7_gram89_right_eq : splitChild? row12133Orientation.signs box12133_7_gram89_run32 0 0 1 8 (150116134447112) true = box12133_7_gram89_right := by decide +kernel

private def box12133_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram89_left.bind (run row12133Orientation.signs 25 0xb321b1802130321021baba85b062b5a1b2a1ba71a271a251b73151b8b398b198b098ba8593846072938143819081a8418031))).map Grid.toRows)
private def box12133_7_gram90_run0 : Option (Grid 12) := box12133_7_gram90_run0Rows.map Grid.ofRows
private theorem box12133_7_gram90_run0_eq : (box12133_7_gram89_left.bind (run row12133Orientation.signs 25 0xb321b1802130321021baba85b062b5a1b2a1ba71a271a251b73151b8b398b198b098ba8593846072938143819081a8418031)) = box12133_7_gram90_run0 := by decide +kernel

private theorem box12133_7_gram90_run : box12133_7_gram89_left.bind (run row12133Orientation.signs 25 0xb321b1802130321021baba85b062b5a1b2a1ba71a271a251b73151b8b398b198b098ba8593846072938143819081a8418031) = box12133_7_gram90_run0 :=
  box12133_7_gram90_run0_eq

def box12133_7_gram90 : Tree 12 := .close 25 0xb321b1802130321021baba85b062b5a1b2a1ba71a271a251b73151b8b398b198b098ba8593846072938143819081a8418031
private theorem box12133_7_gram90_checked : box12133_7_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram90_run (by decide +kernel)

private def box12133_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram89_right.bind (run row12133Orientation.signs 31 0x321032a721a772b6a295928521755183a3b1b7a175a1b2a192a1ba51a251a941928051b85398b19872b682a59184b7a1b2a1ba8193819081a271a8418031))).map Grid.toRows)
private def box12133_7_gram91_run0 : Option (Grid 12) := box12133_7_gram91_run0Rows.map Grid.ofRows
private theorem box12133_7_gram91_run0_eq : (box12133_7_gram89_right.bind (run row12133Orientation.signs 31 0x321032a721a772b6a295928521755183a3b1b7a175a1b2a192a1ba51a251a941928051b85398b19872b682a59184b7a1b2a1ba8193819081a271a8418031)) = box12133_7_gram91_run0 := by decide +kernel

private theorem box12133_7_gram91_run : box12133_7_gram89_right.bind (run row12133Orientation.signs 31 0x321032a721a772b6a295928521755183a3b1b7a175a1b2a192a1ba51a251a941928051b85398b19872b682a59184b7a1b2a1ba8193819081a271a8418031) = box12133_7_gram91_run0 :=
  box12133_7_gram91_run0_eq

def box12133_7_gram91 : Tree 12 := .close 31 0x321032a721a772b6a295928521755183a3b1b7a175a1b2a192a1ba51a251a941928051b85398b19872b682a59184b7a1b2a1ba8193819081a271a8418031
private theorem box12133_7_gram91_checked : box12133_7_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram91_run (by decide +kernel)

def box12133_7_gram89 : Tree 12 := .split 45 0x72b6ba8570b3b7a1b2a1a271a89072b6ba85a073b5a1b2a1a271a89072b670b3a073a3b1b7a1ba8570b3b7a1b5a1b2a1a890ba85a07370b3a3b1b7a1b5a1ba85b5a1a25151a9ba8551a454b8b5a1ba71ba81ba41a941a841a041 1 8 (150116134447112) box12133_7_gram90 box12133_7_gram91
private theorem box12133_7_gram89_checked : box12133_7_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram89_run box12133_7_gram89_left_eq box12133_7_gram89_right_eq box12133_7_gram90_checked box12133_7_gram91_checked

def box12133_7_gram87 : Tree 12 := .split 14 0x5183b0319031b3985398b4819381b7314031b498b198938491844381 1 10 (32746399530354) box12133_7_gram88 box12133_7_gram89
private theorem box12133_7_gram87_checked : box12133_7_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram87_run box12133_7_gram87_left_eq box12133_7_gram87_right_eq box12133_7_gram88_checked box12133_7_gram89_checked

private def box12133_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram86_right.bind (run row12133Orientation.signs 14 0x54b8b731b580ba84b384b184b0845183b4985398b198938443814081))).map Grid.toRows)
private def box12133_7_gram92_run0 : Option (Grid 12) := box12133_7_gram92_run0Rows.map Grid.ofRows
private theorem box12133_7_gram92_run0_eq : (box12133_7_gram86_right.bind (run row12133Orientation.signs 14 0x54b8b731b580ba84b384b184b0845183b4985398b198938443814081)) = box12133_7_gram92_run0 := by decide +kernel

private theorem box12133_7_gram92_run : box12133_7_gram86_right.bind (run row12133Orientation.signs 14 0x54b8b731b580ba84b384b184b0845183b4985398b198938443814081) = box12133_7_gram92_run0 :=
  box12133_7_gram92_run0_eq

private def box12133_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram92_run0 0 0 1 10 (32746399530354) false).map Grid.toRows)
private def box12133_7_gram92_left : Option (Grid 12) := box12133_7_gram92_leftRows.map Grid.ofRows
private theorem box12133_7_gram92_left_eq : splitChild? row12133Orientation.signs box12133_7_gram92_run0 0 0 1 10 (32746399530354) false = box12133_7_gram92_left := by decide +kernel

private def box12133_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram92_run0 0 0 1 10 (32746399530354) true).map Grid.toRows)
private def box12133_7_gram92_right : Option (Grid 12) := box12133_7_gram92_rightRows.map Grid.ofRows
private theorem box12133_7_gram92_right_eq : splitChild? row12133Orientation.signs box12133_7_gram92_run0 0 0 1 10 (32746399530354) true = box12133_7_gram92_right := by decide +kernel

private def box12133_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram92_left.bind (run row12133Orientation.signs 26 0x3120217572b6b7a175a1b2a1a2515187ba8587a1b5a175a1a87151a487b3b7a154b8ba85b5a1ba71a871ba8487b3b7a1ba41a841))).map Grid.toRows)
private def box12133_7_gram93_run0 : Option (Grid 12) := box12133_7_gram93_run0Rows.map Grid.ofRows
private theorem box12133_7_gram93_run0_eq : (box12133_7_gram92_left.bind (run row12133Orientation.signs 26 0x3120217572b6b7a175a1b2a1a2515187ba8587a1b5a175a1a87151a487b3b7a154b8ba85b5a1ba71a871ba8487b3b7a1ba41a841)) = box12133_7_gram93_run0 := by decide +kernel

private theorem box12133_7_gram93_run : box12133_7_gram92_left.bind (run row12133Orientation.signs 26 0x3120217572b6b7a175a1b2a1a2515187ba8587a1b5a175a1a87151a487b3b7a154b8ba85b5a1ba71a871ba8487b3b7a1ba41a841) = box12133_7_gram93_run0 :=
  box12133_7_gram93_run0_eq

def box12133_7_gram93 : Tree 12 := .close 26 0x3120217572b6b7a175a1b2a1a2515187ba8587a1b5a175a1a87151a487b3b7a154b8ba85b5a1ba71a871ba8487b3b7a1ba41a841
private theorem box12133_7_gram93_checked : box12133_7_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram93_run (by decide +kernel)

private def box12133_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram92_right.bind (run row12133Orientation.signs 28 0x21a772b6b276b762b2a172a1a2512130321021a5a27172b651a4b7a1b2a1a25154b8ba8551a4b5a154b8ba85b5a1ba71ba8551a4ba84a841))).map Grid.toRows)
private def box12133_7_gram94_run0 : Option (Grid 12) := box12133_7_gram94_run0Rows.map Grid.ofRows
private theorem box12133_7_gram94_run0_eq : (box12133_7_gram92_right.bind (run row12133Orientation.signs 28 0x21a772b6b276b762b2a172a1a2512130321021a5a27172b651a4b7a1b2a1a25154b8ba8551a4b5a154b8ba85b5a1ba71ba8551a4ba84a841)) = box12133_7_gram94_run0 := by decide +kernel

private theorem box12133_7_gram94_run : box12133_7_gram92_right.bind (run row12133Orientation.signs 28 0x21a772b6b276b762b2a172a1a2512130321021a5a27172b651a4b7a1b2a1a25154b8ba8551a4b5a154b8ba85b5a1ba71ba8551a4ba84a841) = box12133_7_gram94_run0 :=
  box12133_7_gram94_run0_eq

def box12133_7_gram94 : Tree 12 := .close 28 0x21a772b6b276b762b2a172a1a2512130321021a5a27172b651a4b7a1b2a1a25154b8ba8551a4b5a154b8ba85b5a1ba71ba8551a4ba84a841
private theorem box12133_7_gram94_checked : box12133_7_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram94_run (by decide +kernel)

def box12133_7_gram92 : Tree 12 := .split 14 0x54b8b731b580ba84b384b184b0845183b4985398b198938443814081 1 10 (32746399530354) box12133_7_gram93 box12133_7_gram94
private theorem box12133_7_gram92_checked : box12133_7_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram92_run box12133_7_gram92_left_eq box12133_7_gram92_right_eq box12133_7_gram93_checked box12133_7_gram94_checked

def box12133_7_gram86 : Tree 12 := .split 1 0x8031 4 8 (40448106293966) box12133_7_gram87 box12133_7_gram92
private theorem box12133_7_gram86_checked : box12133_7_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram80_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram86_run box12133_7_gram86_left_eq box12133_7_gram86_right_eq box12133_7_gram87_checked box12133_7_gram92_checked

def box12133_7_gram80 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram81 box12133_7_gram86
private theorem box12133_7_gram80_checked : box12133_7_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram80_run box12133_7_gram80_left_eq box12133_7_gram80_right_eq box12133_7_gram81_checked box12133_7_gram86_checked

private theorem box12133_7_gram95_run : box12133_7_gram79_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram79_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram79_right

private def box12133_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_right 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram95_left : Option (Grid 12) := box12133_7_gram95_leftRows.map Grid.ofRows
private theorem box12133_7_gram95_left_eq : splitChild? row12133Orientation.signs box12133_7_gram79_right 0 0 1 8 (138790687257739) false = box12133_7_gram95_left := by decide +kernel

private def box12133_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram79_right 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram95_right : Option (Grid 12) := box12133_7_gram95_rightRows.map Grid.ofRows
private theorem box12133_7_gram95_right_eq : splitChild? row12133Orientation.signs box12133_7_gram79_right 0 0 1 8 (138790687257739) true = box12133_7_gram95_right := by decide +kernel

private def box12133_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram95_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031))).map Grid.toRows)
private def box12133_7_gram96_run0 : Option (Grid 12) := box12133_7_gram96_run0Rows.map Grid.ofRows
private theorem box12133_7_gram96_run0_eq : (box12133_7_gram95_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031)) = box12133_7_gram96_run0 := by decide +kernel

private theorem box12133_7_gram96_run : box12133_7_gram95_left.bind (run row12133Orientation.signs 11 0x3240421042a190819031b19893849381438140818031) = box12133_7_gram96_run0 :=
  box12133_7_gram96_run0_eq

private def box12133_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram96_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram96_left : Option (Grid 12) := box12133_7_gram96_leftRows.map Grid.ofRows
private theorem box12133_7_gram96_left_eq : splitChild? row12133Orientation.signs box12133_7_gram96_run0 0 0 4 8 (40448106293966) false = box12133_7_gram96_left := by decide +kernel

private def box12133_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram96_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram96_right : Option (Grid 12) := box12133_7_gram96_rightRows.map Grid.ofRows
private theorem box12133_7_gram96_right_eq : splitChild? row12133Orientation.signs box12133_7_gram96_run0 0 0 4 8 (40448106293966) true = box12133_7_gram96_right := by decide +kernel

private def box12133_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram96_left.bind (run row12133Orientation.signs 20 0x51a454b8b398ba85b731b580324051b8b498b198b09893849184908442a1ba8143814081a8412130))).map Grid.toRows)
private def box12133_7_gram97_run0 : Option (Grid 12) := box12133_7_gram97_run0Rows.map Grid.ofRows
private theorem box12133_7_gram97_run0_eq : (box12133_7_gram96_left.bind (run row12133Orientation.signs 20 0x51a454b8b398ba85b731b580324051b8b498b198b09893849184908442a1ba8143814081a8412130)) = box12133_7_gram97_run0 := by decide +kernel

private theorem box12133_7_gram97_run : box12133_7_gram96_left.bind (run row12133Orientation.signs 20 0x51a454b8b398ba85b731b580324051b8b498b198b09893849184908442a1ba8143814081a8412130) = box12133_7_gram97_run0 :=
  box12133_7_gram97_run0_eq

private def box12133_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram97_run0 0 0 1 10 (55945995645504) false).map Grid.toRows)
private def box12133_7_gram97_left : Option (Grid 12) := box12133_7_gram97_leftRows.map Grid.ofRows
private theorem box12133_7_gram97_left_eq : splitChild? row12133Orientation.signs box12133_7_gram97_run0 0 0 1 10 (55945995645504) false = box12133_7_gram97_left := by decide +kernel

private def box12133_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram97_run0 0 0 1 10 (55945995645504) true).map Grid.toRows)
private def box12133_7_gram97_right : Option (Grid 12) := box12133_7_gram97_rightRows.map Grid.ofRows
private theorem box12133_7_gram97_right_eq : splitChild? row12133Orientation.signs box12133_7_gram97_run0 0 0 1 10 (55945995645504) true = box12133_7_gram97_right := by decide +kernel

private def box12133_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram97_left.bind (run row12133Orientation.signs 32 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a18240213021ba42b8ba85a285b5a1b2a1824032404210ba85b5a142a1213051a9ba85a28551a4b5a182403240421054b882a5ba85b5a142a1ba71a941a8412130))).map Grid.toRows)
private def box12133_7_gram98_run0 : Option (Grid 12) := box12133_7_gram98_run0Rows.map Grid.ofRows
private theorem box12133_7_gram98_run0_eq : (box12133_7_gram97_left.bind (run row12133Orientation.signs 32 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a18240213021ba42b8ba85a285b5a1b2a1824032404210ba85b5a142a1213051a9ba85a28551a4b5a182403240421054b882a5ba85b5a142a1ba71a941a8412130)) = box12133_7_gram98_run0 := by decide +kernel

private def box12133_7_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram98_run0.bind (run row12133Orientation.signs 28 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a1))).map Grid.toRows)
private def box12133_7_gram98_run32 : Option (Grid 12) := box12133_7_gram98_run32Rows.map Grid.ofRows
private theorem box12133_7_gram98_run32_eq : (box12133_7_gram98_run0.bind (run row12133Orientation.signs 28 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a1)) = box12133_7_gram98_run32 := by decide +kernel

private theorem box12133_7_gram98_run : box12133_7_gram97_left.bind (run row12133Orientation.signs 60 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a18240213021ba42b8ba85a285b5a1b2a1824032404210ba85b5a142a1213051a9ba85a28551a4b5a182403240421054b882a5ba85b5a142a1ba71a941a8412130) = box12133_7_gram98_run32 :=
  run_from_eq row12133Orientation.signs 32 28 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a18240213021ba42b8ba85a285b5a1b2a1824032404210ba85b5a142a1213051a9ba85a28551a4b5a182403240421054b882a5ba85b5a142a1ba71a941a8412130 box12133_7_gram98_run0_eq (box12133_7_gram98_run32_eq)

def box12133_7_gram98 : Tree 12 := .close 60 0x21b02130b120321021b3b0626032b2312130321021baba85a285b1a2b5a1ba71b731824021304210321021ba51b8ba85a285b1a2b5a1b2a18240213021ba42b8ba85a285b5a1b2a1824032404210ba85b5a142a1213051a9ba85a28551a4b5a182403240421054b882a5ba85b5a142a1ba71a941a8412130
private theorem box12133_7_gram98_checked : box12133_7_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram98_run (by decide +kernel)

private def box12133_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram97_right.bind (run row12133Orientation.signs 6 0x324051a951a442a1a941a041))).map Grid.toRows)
private def box12133_7_gram99_run0 : Option (Grid 12) := box12133_7_gram99_run0Rows.map Grid.ofRows
private theorem box12133_7_gram99_run0_eq : (box12133_7_gram97_right.bind (run row12133Orientation.signs 6 0x324051a951a442a1a941a041)) = box12133_7_gram99_run0 := by decide +kernel

private theorem box12133_7_gram99_run : box12133_7_gram97_right.bind (run row12133Orientation.signs 6 0x324051a951a442a1a941a041) = box12133_7_gram99_run0 :=
  box12133_7_gram99_run0_eq

private def box12133_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram99_run0 0 0 1 8 (127465240068366) false).map Grid.toRows)
private def box12133_7_gram99_left : Option (Grid 12) := box12133_7_gram99_leftRows.map Grid.ofRows
private theorem box12133_7_gram99_left_eq : splitChild? row12133Orientation.signs box12133_7_gram99_run0 0 0 1 8 (127465240068366) false = box12133_7_gram99_left := by decide +kernel

private def box12133_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram99_run0 0 0 1 8 (127465240068366) true).map Grid.toRows)
private def box12133_7_gram99_right : Option (Grid 12) := box12133_7_gram99_rightRows.map Grid.ofRows
private theorem box12133_7_gram99_right_eq : splitChild? row12133Orientation.signs box12133_7_gram99_run0 0 0 1 8 (127465240068366) true = box12133_7_gram99_right := by decide +kernel

private def box12133_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram99_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031))).map Grid.toRows)
private def box12133_7_gram100_run0 : Option (Grid 12) := box12133_7_gram100_run0Rows.map Grid.ofRows
private theorem box12133_7_gram100_run0_eq : (box12133_7_gram99_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031)) = box12133_7_gram100_run0 := by decide +kernel

private theorem box12133_7_gram100_run : box12133_7_gram99_left.bind (run row12133Orientation.signs 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031) = box12133_7_gram100_run0 :=
  box12133_7_gram100_run0_eq

def box12133_7_gram100 : Tree 12 := .close 13 0xb3212130321021baba85a285b5a1ba818240b1984081a8418031
private theorem box12133_7_gram100_checked : box12133_7_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram99_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram100_run (by decide +kernel)

private def box12133_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram99_right.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a941a04150a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130))).map Grid.toRows)
private def box12133_7_gram101_run0 : Option (Grid 12) := box12133_7_gram101_run0Rows.map Grid.ofRows
private theorem box12133_7_gram101_run0_eq : (box12133_7_gram99_right.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a941a04150a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130)) = box12133_7_gram101_run0 := by decide +kernel

private theorem box12133_7_gram101_run : box12133_7_gram99_right.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a941a04150a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130) = box12133_7_gram101_run0 :=
  box12133_7_gram101_run0_eq

def box12133_7_gram101 : Tree 12 := .close 26 0xb09890a550b2b052b5a1b2a1ba81a251a941a04150a951b8b198b0985098ba8591849084b5a1ba81a08190814081a84180312130
private theorem box12133_7_gram101_checked : box12133_7_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram99_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram101_run (by decide +kernel)

def box12133_7_gram99 : Tree 12 := .split 6 0x324051a951a442a1a941a041 1 8 (127465240068366) box12133_7_gram100 box12133_7_gram101
private theorem box12133_7_gram99_checked : box12133_7_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram99_run box12133_7_gram99_left_eq box12133_7_gram99_right_eq box12133_7_gram100_checked box12133_7_gram101_checked

def box12133_7_gram97 : Tree 12 := .split 20 0x51a454b8b398ba85b731b580324051b8b498b198b09893849184908442a1ba8143814081a8412130 1 10 (55945995645504) box12133_7_gram98 box12133_7_gram99
private theorem box12133_7_gram97_checked : box12133_7_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram96_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram97_run box12133_7_gram97_left_eq box12133_7_gram97_right_eq box12133_7_gram98_checked box12133_7_gram99_checked

private def box12133_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram96_right.bind (run row12133Orientation.signs 13 0x40b880b4b06260b3b243b384b08432404210b498438140812130))).map Grid.toRows)
private def box12133_7_gram102_run0 : Option (Grid 12) := box12133_7_gram102_run0Rows.map Grid.ofRows
private theorem box12133_7_gram102_run0_eq : (box12133_7_gram96_right.bind (run row12133Orientation.signs 13 0x40b880b4b06260b3b243b384b08432404210b498438140812130)) = box12133_7_gram102_run0 := by decide +kernel

private theorem box12133_7_gram102_run : box12133_7_gram96_right.bind (run row12133Orientation.signs 13 0x40b880b4b06260b3b243b384b08432404210b498438140812130) = box12133_7_gram102_run0 :=
  box12133_7_gram102_run0_eq

def box12133_7_gram102 : Tree 12 := .close 13 0x40b880b4b06260b3b243b384b08432404210b498438140812130
private theorem box12133_7_gram102_checked : box12133_7_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram96_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram102_run (by decide +kernel)

def box12133_7_gram96 : Tree 12 := .split 11 0x3240421042a190819031b19893849381438140818031 4 8 (40448106293966) box12133_7_gram97 box12133_7_gram102
private theorem box12133_7_gram96_checked : box12133_7_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram96_run box12133_7_gram96_left_eq box12133_7_gram96_right_eq box12133_7_gram97_checked box12133_7_gram102_checked

private def box12133_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram95_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_7_gram103_run0 : Option (Grid 12) := box12133_7_gram103_run0Rows.map Grid.ofRows
private theorem box12133_7_gram103_run0_eq : (box12133_7_gram95_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_7_gram103_run0 := by decide +kernel

private theorem box12133_7_gram103_run : box12133_7_gram95_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_7_gram103_run0 :=
  box12133_7_gram103_run0_eq

private def box12133_7_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram103_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram103_left : Option (Grid 12) := box12133_7_gram103_leftRows.map Grid.ofRows
private theorem box12133_7_gram103_left_eq : splitChild? row12133Orientation.signs box12133_7_gram103_run0 0 0 4 8 (40448106293966) false = box12133_7_gram103_left := by decide +kernel

private def box12133_7_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram103_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram103_right : Option (Grid 12) := box12133_7_gram103_rightRows.map Grid.ofRows
private theorem box12133_7_gram103_right_eq : splitChild? row12133Orientation.signs box12133_7_gram103_run0 0 0 4 8 (40448106293966) true = box12133_7_gram103_right := by decide +kernel

private def box12133_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram103_left.bind (run row12133Orientation.signs 21 0xba8551a4b58054b8b098509851839031b5805398b098b481938190314031b1989384918443814081a841))).map Grid.toRows)
private def box12133_7_gram104_run0 : Option (Grid 12) := box12133_7_gram104_run0Rows.map Grid.ofRows
private theorem box12133_7_gram104_run0_eq : (box12133_7_gram103_left.bind (run row12133Orientation.signs 21 0xba8551a4b58054b8b098509851839031b5805398b098b481938190314031b1989384918443814081a841)) = box12133_7_gram104_run0 := by decide +kernel

private theorem box12133_7_gram104_run : box12133_7_gram103_left.bind (run row12133Orientation.signs 21 0xba8551a4b58054b8b098509851839031b5805398b098b481938190314031b1989384918443814081a841) = box12133_7_gram104_run0 :=
  box12133_7_gram104_run0_eq

private def box12133_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram104_run0 0 0 1 10 (55945995645504) false).map Grid.toRows)
private def box12133_7_gram104_left : Option (Grid 12) := box12133_7_gram104_leftRows.map Grid.ofRows
private theorem box12133_7_gram104_left_eq : splitChild? row12133Orientation.signs box12133_7_gram104_run0 0 0 1 10 (55945995645504) false = box12133_7_gram104_left := by decide +kernel

private def box12133_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram104_run0 0 0 1 10 (55945995645504) true).map Grid.toRows)
private def box12133_7_gram104_right : Option (Grid 12) := box12133_7_gram104_rightRows.map Grid.ofRows
private theorem box12133_7_gram104_right_eq : splitChild? row12133Orientation.signs box12133_7_gram104_run0 0 0 1 10 (55945995645504) true = box12133_7_gram104_right := by decide +kernel

private def box12133_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram104_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041))).map Grid.toRows)
private def box12133_7_gram105_run0 : Option (Grid 12) := box12133_7_gram105_run0Rows.map Grid.ofRows
private theorem box12133_7_gram105_run0_eq : (box12133_7_gram104_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041)) = box12133_7_gram105_run0 := by decide +kernel

private theorem box12133_7_gram105_run : box12133_7_gram104_left.bind (run row12133Orientation.signs 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041) = box12133_7_gram105_run0 :=
  box12133_7_gram105_run0_eq

private def box12133_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram105_run0 0 0 1 8 (150116134447112) false).map Grid.toRows)
private def box12133_7_gram105_left : Option (Grid 12) := box12133_7_gram105_leftRows.map Grid.ofRows
private theorem box12133_7_gram105_left_eq : splitChild? row12133Orientation.signs box12133_7_gram105_run0 0 0 1 8 (150116134447112) false = box12133_7_gram105_left := by decide +kernel

private def box12133_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram105_run0 0 0 1 8 (150116134447112) true).map Grid.toRows)
private def box12133_7_gram105_right : Option (Grid 12) := box12133_7_gram105_rightRows.map Grid.ofRows
private theorem box12133_7_gram105_right_eq : splitChild? row12133Orientation.signs box12133_7_gram105_run0 0 0 1 8 (150116134447112) true = box12133_7_gram105_right := by decide +kernel

private def box12133_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram105_left.bind (run row12133Orientation.signs 11 0x32b12130321021bab398b198ba85b5a1ba819381a841))).map Grid.toRows)
private def box12133_7_gram106_run0 : Option (Grid 12) := box12133_7_gram106_run0Rows.map Grid.ofRows
private theorem box12133_7_gram106_run0_eq : (box12133_7_gram105_left.bind (run row12133Orientation.signs 11 0x32b12130321021bab398b198ba85b5a1ba819381a841)) = box12133_7_gram106_run0 := by decide +kernel

private theorem box12133_7_gram106_run : box12133_7_gram105_left.bind (run row12133Orientation.signs 11 0x32b12130321021bab398b198ba85b5a1ba819381a841) = box12133_7_gram106_run0 :=
  box12133_7_gram106_run0_eq

def box12133_7_gram106 : Tree 12 := .close 11 0x32b12130321021bab398b198ba85b5a1ba819381a841
private theorem box12133_7_gram106_checked : box12133_7_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram105_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram106_run (by decide +kernel)

private def box12133_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram105_right.bind (run row12133Orientation.signs 11 0x80b990b8b052b5a1b2a150a1ba81a0819081a8418031))).map Grid.toRows)
private def box12133_7_gram107_run0 : Option (Grid 12) := box12133_7_gram107_run0Rows.map Grid.ofRows
private theorem box12133_7_gram107_run0_eq : (box12133_7_gram105_right.bind (run row12133Orientation.signs 11 0x80b990b8b052b5a1b2a150a1ba81a0819081a8418031)) = box12133_7_gram107_run0 := by decide +kernel

private theorem box12133_7_gram107_run : box12133_7_gram105_right.bind (run row12133Orientation.signs 11 0x80b990b8b052b5a1b2a150a1ba81a0819081a8418031) = box12133_7_gram107_run0 :=
  box12133_7_gram107_run0_eq

def box12133_7_gram107 : Tree 12 := .close 11 0x80b990b8b052b5a1b2a150a1ba81a0819081a8418031
private theorem box12133_7_gram107_checked : box12133_7_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram105_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram107_run (by decide +kernel)

def box12133_7_gram105 : Tree 12 := .split 10 0xba85b5a1ba85b5a1a25151a9ba81a941a841a041 1 8 (150116134447112) box12133_7_gram106 box12133_7_gram107
private theorem box12133_7_gram105_checked : box12133_7_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram105_run box12133_7_gram105_left_eq box12133_7_gram105_right_eq box12133_7_gram106_checked box12133_7_gram107_checked

private def box12133_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram104_right.bind (run row12133Orientation.signs 16 0x80b990b8b052b2a1b581ba51a25151a950a9a095ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_7_gram108_run0 : Option (Grid 12) := box12133_7_gram108_run0Rows.map Grid.ofRows
private theorem box12133_7_gram108_run0_eq : (box12133_7_gram104_right.bind (run row12133Orientation.signs 16 0x80b990b8b052b2a1b581ba51a25151a950a9a095ba85b5a1ba81a941a841a041)) = box12133_7_gram108_run0 := by decide +kernel

private theorem box12133_7_gram108_run : box12133_7_gram104_right.bind (run row12133Orientation.signs 16 0x80b990b8b052b2a1b581ba51a25151a950a9a095ba85b5a1ba81a941a841a041) = box12133_7_gram108_run0 :=
  box12133_7_gram108_run0_eq

def box12133_7_gram108 : Tree 12 := .close 16 0x80b990b8b052b2a1b581ba51a25151a950a9a095ba85b5a1ba81a941a841a041
private theorem box12133_7_gram108_checked : box12133_7_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram108_run (by decide +kernel)

def box12133_7_gram104 : Tree 12 := .split 21 0xba8551a4b58054b8b098509851839031b5805398b098b481938190314031b1989384918443814081a841 1 10 (55945995645504) box12133_7_gram105 box12133_7_gram108
private theorem box12133_7_gram104_checked : box12133_7_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram103_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram104_run box12133_7_gram104_left_eq box12133_7_gram104_right_eq box12133_7_gram105_checked box12133_7_gram108_checked

private def box12133_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_7_gram109_run0 : Option (Grid 12) := box12133_7_gram109_run0Rows.map Grid.ofRows
private theorem box12133_7_gram109_run0_eq : (box12133_7_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_7_gram109_run0 := by decide +kernel

private theorem box12133_7_gram109_run : box12133_7_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_7_gram109_run0 :=
  box12133_7_gram109_run0_eq

private def box12133_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram109_run0 0 0 1 10 (55945995645504) false).map Grid.toRows)
private def box12133_7_gram109_left : Option (Grid 12) := box12133_7_gram109_leftRows.map Grid.ofRows
private theorem box12133_7_gram109_left_eq : splitChild? row12133Orientation.signs box12133_7_gram109_run0 0 0 1 10 (55945995645504) false = box12133_7_gram109_left := by decide +kernel

private def box12133_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram109_run0 0 0 1 10 (55945995645504) true).map Grid.toRows)
private def box12133_7_gram109_right : Option (Grid 12) := box12133_7_gram109_rightRows.map Grid.ofRows
private theorem box12133_7_gram109_right_eq : splitChild? row12133Orientation.signs box12133_7_gram109_run0 0 0 1 10 (55945995645504) true = box12133_7_gram109_right := by decide +kernel

private def box12133_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram109_left.bind (run row12133Orientation.signs 13 0xb3212130321021b3b1a22130321021baba85b5a1a251ba41a841))).map Grid.toRows)
private def box12133_7_gram110_run0 : Option (Grid 12) := box12133_7_gram110_run0Rows.map Grid.ofRows
private theorem box12133_7_gram110_run0_eq : (box12133_7_gram109_left.bind (run row12133Orientation.signs 13 0xb3212130321021b3b1a22130321021baba85b5a1a251ba41a841)) = box12133_7_gram110_run0 := by decide +kernel

private theorem box12133_7_gram110_run : box12133_7_gram109_left.bind (run row12133Orientation.signs 13 0xb3212130321021b3b1a22130321021baba85b5a1a251ba41a841) = box12133_7_gram110_run0 :=
  box12133_7_gram110_run0_eq

def box12133_7_gram110 : Tree 12 := .close 13 0xb3212130321021b3b1a22130321021baba85b5a1a251ba41a841
private theorem box12133_7_gram110_checked : box12133_7_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram110_run (by decide +kernel)

private def box12133_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram109_right.bind (run row12133Orientation.signs 14 0xa1b2ba32a3b1b2a1a2512130321021baba8551a4b5a1a251ba41a841))).map Grid.toRows)
private def box12133_7_gram111_run0 : Option (Grid 12) := box12133_7_gram111_run0Rows.map Grid.ofRows
private theorem box12133_7_gram111_run0_eq : (box12133_7_gram109_right.bind (run row12133Orientation.signs 14 0xa1b2ba32a3b1b2a1a2512130321021baba8551a4b5a1a251ba41a841)) = box12133_7_gram111_run0 := by decide +kernel

private theorem box12133_7_gram111_run : box12133_7_gram109_right.bind (run row12133Orientation.signs 14 0xa1b2ba32a3b1b2a1a2512130321021baba8551a4b5a1a251ba41a841) = box12133_7_gram111_run0 :=
  box12133_7_gram111_run0_eq

def box12133_7_gram111 : Tree 12 := .close 14 0xa1b2ba32a3b1b2a1a2512130321021baba8551a4b5a1a251ba41a841
private theorem box12133_7_gram111_checked : box12133_7_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram111_run (by decide +kernel)

def box12133_7_gram109 : Tree 12 := .split 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (55945995645504) box12133_7_gram110 box12133_7_gram111
private theorem box12133_7_gram109_checked : box12133_7_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram109_run box12133_7_gram109_left_eq box12133_7_gram109_right_eq box12133_7_gram110_checked box12133_7_gram111_checked

def box12133_7_gram103 : Tree 12 := .split 1 0x8031 4 8 (40448106293966) box12133_7_gram104 box12133_7_gram109
private theorem box12133_7_gram103_checked : box12133_7_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram103_run box12133_7_gram103_left_eq box12133_7_gram103_right_eq box12133_7_gram104_checked box12133_7_gram109_checked

def box12133_7_gram95 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram96 box12133_7_gram103
private theorem box12133_7_gram95_checked : box12133_7_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram79_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram95_run box12133_7_gram95_left_eq box12133_7_gram95_right_eq box12133_7_gram96_checked box12133_7_gram103_checked

def box12133_7_gram79 : Tree 12 := .split 1 0x9184 1 10 (44346197587929) box12133_7_gram80 box12133_7_gram95
theorem box12133_7_gram79_checked : box12133_7_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram79_run box12133_7_gram79_left_eq box12133_7_gram79_right_eq box12133_7_gram80_checked box12133_7_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
