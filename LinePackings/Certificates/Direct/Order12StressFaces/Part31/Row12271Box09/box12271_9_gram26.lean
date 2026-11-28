module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box09.Bounds

/-! # Gram checks for row 12271 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_9_gram26_run0 : Option (Grid 12) := box12271_9_gram26_run0Rows.map Grid.ofRows
private theorem box12271_9_gram26_run0_eq : (box12271_9_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_9_gram26_run0 := by decide +kernel

private theorem box12271_9_gram26_run : box12271_9_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_9_gram26_run0 :=
  box12271_9_gram26_run0_eq

private def box12271_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram26_run0 0 0 0 11 (111916866930178) false).map Grid.toRows)
private def box12271_9_gram26_left : Option (Grid 12) := box12271_9_gram26_leftRows.map Grid.ofRows
private theorem box12271_9_gram26_left_eq : splitChild? row12271Orientation.signs box12271_9_gram26_run0 0 0 0 11 (111916866930178) false = box12271_9_gram26_left := by decide +kernel

private def box12271_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram26_run0 0 0 0 11 (111916866930178) true).map Grid.toRows)
private def box12271_9_gram26_right : Option (Grid 12) := box12271_9_gram26_rightRows.map Grid.ofRows
private theorem box12271_9_gram26_right_eq : splitChild? row12271Orientation.signs box12271_9_gram26_run0 0 0 0 11 (111916866930178) true = box12271_9_gram26_right := by decide +kernel

private theorem box12271_9_gram27_run : box12271_9_gram26_left.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram26_left :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram26_left

private def box12271_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram26_left 0 0 3 11 (-130003205782059) false).map Grid.toRows)
private def box12271_9_gram27_left : Option (Grid 12) := box12271_9_gram27_leftRows.map Grid.ofRows
private theorem box12271_9_gram27_left_eq : splitChild? row12271Orientation.signs box12271_9_gram26_left 0 0 3 11 (-130003205782059) false = box12271_9_gram27_left := by decide +kernel

private def box12271_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram26_left 0 0 3 11 (-130003205782059) true).map Grid.toRows)
private def box12271_9_gram27_right : Option (Grid 12) := box12271_9_gram27_rightRows.map Grid.ofRows
private theorem box12271_9_gram27_right_eq : splitChild? row12271Orientation.signs box12271_9_gram26_left 0 0 3 11 (-130003205782059) true = box12271_9_gram27_right := by decide +kernel

private theorem box12271_9_gram28_run : box12271_9_gram27_left.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram27_left :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram27_left

private def box12271_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram27_left 0 0 0 11 (64134179291346) false).map Grid.toRows)
private def box12271_9_gram28_left : Option (Grid 12) := box12271_9_gram28_leftRows.map Grid.ofRows
private theorem box12271_9_gram28_left_eq : splitChild? row12271Orientation.signs box12271_9_gram27_left 0 0 0 11 (64134179291346) false = box12271_9_gram28_left := by decide +kernel

private def box12271_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram27_left 0 0 0 11 (64134179291346) true).map Grid.toRows)
private def box12271_9_gram28_right : Option (Grid 12) := box12271_9_gram28_rightRows.map Grid.ofRows
private theorem box12271_9_gram28_right_eq : splitChild? row12271Orientation.signs box12271_9_gram27_left 0 0 0 11 (64134179291346) true = box12271_9_gram28_right := by decide +kernel

private theorem box12271_9_gram29_run : box12271_9_gram28_left.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram28_left :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram28_left

private def box12271_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram28_left 0 0 3 11 (-168742723994950) false).map Grid.toRows)
private def box12271_9_gram29_left : Option (Grid 12) := box12271_9_gram29_leftRows.map Grid.ofRows
private theorem box12271_9_gram29_left_eq : splitChild? row12271Orientation.signs box12271_9_gram28_left 0 0 3 11 (-168742723994950) false = box12271_9_gram29_left := by decide +kernel

private def box12271_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram28_left 0 0 3 11 (-168742723994950) true).map Grid.toRows)
private def box12271_9_gram29_right : Option (Grid 12) := box12271_9_gram29_rightRows.map Grid.ofRows
private theorem box12271_9_gram29_right_eq : splitChild? row12271Orientation.signs box12271_9_gram28_left 0 0 3 11 (-168742723994950) true = box12271_9_gram29_right := by decide +kernel

private def box12271_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram29_left.bind (run row12271Orientation.signs 4 0xa0838753a3b787b3))).map Grid.toRows)
private def box12271_9_gram30_run0 : Option (Grid 12) := box12271_9_gram30_run0Rows.map Grid.ofRows
private theorem box12271_9_gram30_run0_eq : (box12271_9_gram29_left.bind (run row12271Orientation.signs 4 0xa0838753a3b787b3)) = box12271_9_gram30_run0 := by decide +kernel

private theorem box12271_9_gram30_run : box12271_9_gram29_left.bind (run row12271Orientation.signs 4 0xa0838753a3b787b3) = box12271_9_gram30_run0 :=
  box12271_9_gram30_run0_eq

private def box12271_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram30_run0 0 0 0 11 (37905855209431) false).map Grid.toRows)
private def box12271_9_gram30_left : Option (Grid 12) := box12271_9_gram30_leftRows.map Grid.ofRows
private theorem box12271_9_gram30_left_eq : splitChild? row12271Orientation.signs box12271_9_gram30_run0 0 0 0 11 (37905855209431) false = box12271_9_gram30_left := by decide +kernel

private def box12271_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram30_run0 0 0 0 11 (37905855209431) true).map Grid.toRows)
private def box12271_9_gram30_right : Option (Grid 12) := box12271_9_gram30_rightRows.map Grid.ofRows
private theorem box12271_9_gram30_right_eq : splitChild? row12271Orientation.signs box12271_9_gram30_run0 0 0 0 11 (37905855209431) true = box12271_9_gram30_right := by decide +kernel

private def box12271_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram30_left.bind (run row12271Orientation.signs 32 0xa19491b2a941a9b090b191b0b12092b690b6b285a0b391b290b260b292b1b25182b051b021b082b5b285b1a4a18350b282b081b0b12082b5b285817582b051b0b250b12082b550b26052b250512050b850b2b130))).map Grid.toRows)
private def box12271_9_gram31_run0 : Option (Grid 12) := box12271_9_gram31_run0Rows.map Grid.ofRows
private theorem box12271_9_gram31_run0_eq : (box12271_9_gram30_left.bind (run row12271Orientation.signs 32 0xa19491b2a941a9b090b191b0b12092b690b6b285a0b391b290b260b292b1b25182b051b021b082b5b285b1a4a18350b282b081b0b12082b5b285817582b051b0b250b12082b550b26052b250512050b850b2b130)) = box12271_9_gram31_run0 := by decide +kernel

private def box12271_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram31_run0.bind (run row12271Orientation.signs 10 0xa19491b2a941a9b090b191b0b12092b690b6b285))).map Grid.toRows)
private def box12271_9_gram31_run32 : Option (Grid 12) := box12271_9_gram31_run32Rows.map Grid.ofRows
private theorem box12271_9_gram31_run32_eq : (box12271_9_gram31_run0.bind (run row12271Orientation.signs 10 0xa19491b2a941a9b090b191b0b12092b690b6b285)) = box12271_9_gram31_run32 := by decide +kernel

private theorem box12271_9_gram31_run : box12271_9_gram30_left.bind (run row12271Orientation.signs 42 0xa19491b2a941a9b090b191b0b12092b690b6b285a0b391b290b260b292b1b25182b051b021b082b5b285b1a4a18350b282b081b0b12082b5b285817582b051b0b250b12082b550b26052b250512050b850b2b130) = box12271_9_gram31_run32 :=
  run_from_eq row12271Orientation.signs 32 10 0xa19491b2a941a9b090b191b0b12092b690b6b285a0b391b290b260b292b1b25182b051b021b082b5b285b1a4a18350b282b081b0b12082b5b285817582b051b0b250b12082b550b26052b250512050b850b2b130 box12271_9_gram31_run0_eq (box12271_9_gram31_run32_eq)

def box12271_9_gram31 : Tree 12 := .close 42 0xa19491b2a941a9b090b191b0b12092b690b6b285a0b391b290b260b292b1b25182b051b021b082b5b285b1a4a18350b282b081b0b12082b5b285817582b051b0b250b12082b550b26052b250512050b850b2b130
private theorem box12271_9_gram31_checked : box12271_9_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram31_run (by decide +kernel)

private def box12271_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram30_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_9_gram32_run0 : Option (Grid 12) := box12271_9_gram32_run0Rows.map Grid.ofRows
private theorem box12271_9_gram32_run0_eq : (box12271_9_gram30_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_9_gram32_run0 := by decide +kernel

private theorem box12271_9_gram32_run : box12271_9_gram30_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_9_gram32_run0 :=
  box12271_9_gram32_run0_eq

def box12271_9_gram32 : Tree 12 := .close 1 0xb130
private theorem box12271_9_gram32_checked : box12271_9_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram32_run (by decide +kernel)

def box12271_9_gram30 : Tree 12 := .split 4 0xa0838753a3b787b3 0 11 (37905855209431) box12271_9_gram31 box12271_9_gram32
private theorem box12271_9_gram30_checked : box12271_9_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram30_run box12271_9_gram30_left_eq box12271_9_gram30_right_eq box12271_9_gram31_checked box12271_9_gram32_checked

private def box12271_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3))).map Grid.toRows)
private def box12271_9_gram33_run0 : Option (Grid 12) := box12271_9_gram33_run0Rows.map Grid.ofRows
private theorem box12271_9_gram33_run0_eq : (box12271_9_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3)) = box12271_9_gram33_run0 := by decide +kernel

private theorem box12271_9_gram33_run : box12271_9_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3) = box12271_9_gram33_run0 :=
  box12271_9_gram33_run0_eq

private def box12271_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram33_run0 0 0 0 11 (40242835471930) false).map Grid.toRows)
private def box12271_9_gram33_left : Option (Grid 12) := box12271_9_gram33_leftRows.map Grid.ofRows
private theorem box12271_9_gram33_left_eq : splitChild? row12271Orientation.signs box12271_9_gram33_run0 0 0 0 11 (40242835471930) false = box12271_9_gram33_left := by decide +kernel

private def box12271_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram33_run0 0 0 0 11 (40242835471930) true).map Grid.toRows)
private def box12271_9_gram33_right : Option (Grid 12) := box12271_9_gram33_rightRows.map Grid.ofRows
private theorem box12271_9_gram33_right_eq : splitChild? row12271Orientation.signs box12271_9_gram33_run0 0 0 0 11 (40242835471930) true = box12271_9_gram33_right := by decide +kernel

private def box12271_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram33_left.bind (run row12271Orientation.signs 9 0x82b550b2b25050b26052b250512050b850b2))).map Grid.toRows)
private def box12271_9_gram34_run0 : Option (Grid 12) := box12271_9_gram34_run0Rows.map Grid.ofRows
private theorem box12271_9_gram34_run0_eq : (box12271_9_gram33_left.bind (run row12271Orientation.signs 9 0x82b550b2b25050b26052b250512050b850b2)) = box12271_9_gram34_run0 := by decide +kernel

private theorem box12271_9_gram34_run : box12271_9_gram33_left.bind (run row12271Orientation.signs 9 0x82b550b2b25050b26052b250512050b850b2) = box12271_9_gram34_run0 :=
  box12271_9_gram34_run0_eq

private def box12271_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram34_run0 0 0 3 11 (-149372964888505) false).map Grid.toRows)
private def box12271_9_gram34_left : Option (Grid 12) := box12271_9_gram34_leftRows.map Grid.ofRows
private theorem box12271_9_gram34_left_eq : splitChild? row12271Orientation.signs box12271_9_gram34_run0 0 0 3 11 (-149372964888505) false = box12271_9_gram34_left := by decide +kernel

private def box12271_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram34_run0 0 0 3 11 (-149372964888505) true).map Grid.toRows)
private def box12271_9_gram34_right : Option (Grid 12) := box12271_9_gram34_rightRows.map Grid.ofRows
private theorem box12271_9_gram34_right_eq : splitChild? row12271Orientation.signs box12271_9_gram34_run0 0 0 3 11 (-149372964888505) true = box12271_9_gram34_right := by decide +kernel

private def box12271_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram34_left.bind (run row12271Orientation.signs 27 0xb1a4a18381b0b1a4a18381b021b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130))).map Grid.toRows)
private def box12271_9_gram35_run0 : Option (Grid 12) := box12271_9_gram35_run0Rows.map Grid.ofRows
private theorem box12271_9_gram35_run0_eq : (box12271_9_gram34_left.bind (run row12271Orientation.signs 27 0xb1a4a18381b0b1a4a18381b021b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130)) = box12271_9_gram35_run0 := by decide +kernel

private theorem box12271_9_gram35_run : box12271_9_gram34_left.bind (run row12271Orientation.signs 27 0xb1a4a18381b0b1a4a18381b021b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130) = box12271_9_gram35_run0 :=
  box12271_9_gram35_run0_eq

private def box12271_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram35_run0 0 0 0 11 (28297163562222) false).map Grid.toRows)
private def box12271_9_gram35_left : Option (Grid 12) := box12271_9_gram35_leftRows.map Grid.ofRows
private theorem box12271_9_gram35_left_eq : splitChild? row12271Orientation.signs box12271_9_gram35_run0 0 0 0 11 (28297163562222) false = box12271_9_gram35_left := by decide +kernel

private def box12271_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram35_run0 0 0 0 11 (28297163562222) true).map Grid.toRows)
private def box12271_9_gram35_right : Option (Grid 12) := box12271_9_gram35_rightRows.map Grid.ofRows
private theorem box12271_9_gram35_right_eq : splitChild? row12271Orientation.signs box12271_9_gram35_run0 0 0 0 11 (28297163562222) true = box12271_9_gram35_right := by decide +kernel

private def box12271_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram35_left.bind (run row12271Orientation.signs 32 0x21b992b6b296b196b28591a4a183815391b261b2513292b1b25182b081b051b021b061205120321050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130))).map Grid.toRows)
private def box12271_9_gram36_run0 : Option (Grid 12) := box12271_9_gram36_run0Rows.map Grid.ofRows
private theorem box12271_9_gram36_run0_eq : (box12271_9_gram35_left.bind (run row12271Orientation.signs 32 0x21b992b6b296b196b28591a4a183815391b261b2513292b1b25182b081b051b021b061205120321050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130)) = box12271_9_gram36_run0 := by decide +kernel

private def box12271_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram36_run0.bind (run row12271Orientation.signs 1 0x21b9))).map Grid.toRows)
private def box12271_9_gram36_run32 : Option (Grid 12) := box12271_9_gram36_run32Rows.map Grid.ofRows
private theorem box12271_9_gram36_run32_eq : (box12271_9_gram36_run0.bind (run row12271Orientation.signs 1 0x21b9)) = box12271_9_gram36_run32 := by decide +kernel

private theorem box12271_9_gram36_run : box12271_9_gram35_left.bind (run row12271Orientation.signs 33 0x21b992b6b296b196b28591a4a183815391b261b2513292b1b25182b081b051b021b061205120321050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130) = box12271_9_gram36_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x21b992b6b296b196b28591a4a183815391b261b2513292b1b25182b081b051b021b061205120321050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130 box12271_9_gram36_run0_eq (box12271_9_gram36_run32_eq)

def box12271_9_gram36 : Tree 12 := .close 33 0x21b992b6b296b196b28591a4a183815391b261b2513292b1b25182b081b051b021b061205120321050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130
private theorem box12271_9_gram36_checked : box12271_9_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram36_run (by decide +kernel)

private def box12271_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram35_right.bind (run row12271Orientation.signs 27 0xb261b25161b051b021b0b1606120512061b950b861b7b1a491a4a183b25391b260b250b292b1b251325181b051b021b0b250b1303210))).map Grid.toRows)
private def box12271_9_gram37_run0 : Option (Grid 12) := box12271_9_gram37_run0Rows.map Grid.ofRows
private theorem box12271_9_gram37_run0_eq : (box12271_9_gram35_right.bind (run row12271Orientation.signs 27 0xb261b25161b051b021b0b1606120512061b950b861b7b1a491a4a183b25391b260b250b292b1b251325181b051b021b0b250b1303210)) = box12271_9_gram37_run0 := by decide +kernel

private theorem box12271_9_gram37_run : box12271_9_gram35_right.bind (run row12271Orientation.signs 27 0xb261b25161b051b021b0b1606120512061b950b861b7b1a491a4a183b25391b260b250b292b1b251325181b051b021b0b250b1303210) = box12271_9_gram37_run0 :=
  box12271_9_gram37_run0_eq

def box12271_9_gram37 : Tree 12 := .close 27 0xb261b25161b051b021b0b1606120512061b950b861b7b1a491a4a183b25391b260b250b292b1b251325181b051b021b0b250b1303210
private theorem box12271_9_gram37_checked : box12271_9_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram37_run (by decide +kernel)

def box12271_9_gram35 : Tree 12 := .split 27 0xb1a4a18381b0b1a4a18381b021b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130 0 11 (28297163562222) box12271_9_gram36 box12271_9_gram37
private theorem box12271_9_gram35_checked : box12271_9_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram35_run box12271_9_gram35_left_eq box12271_9_gram35_right_eq box12271_9_gram36_checked box12271_9_gram37_checked

private def box12271_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram34_right.bind (run row12271Orientation.signs 24 0xb031b19090b691a4a183605290b1903181b0b13091a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_9_gram38_run0 : Option (Grid 12) := box12271_9_gram38_run0Rows.map Grid.ofRows
private theorem box12271_9_gram38_run0_eq : (box12271_9_gram34_right.bind (run row12271Orientation.signs 24 0xb031b19090b691a4a183605290b1903181b0b13091a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3)) = box12271_9_gram38_run0 := by decide +kernel

private theorem box12271_9_gram38_run : box12271_9_gram34_right.bind (run row12271Orientation.signs 24 0xb031b19090b691a4a183605290b1903181b0b13091a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3) = box12271_9_gram38_run0 :=
  box12271_9_gram38_run0_eq

def box12271_9_gram38 : Tree 12 := .close 24 0xb031b19090b691a4a183605290b1903181b0b13091a4a9b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3
private theorem box12271_9_gram38_checked : box12271_9_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram38_run (by decide +kernel)

def box12271_9_gram34 : Tree 12 := .split 9 0x82b550b2b25050b26052b250512050b850b2 3 11 (-149372964888505) box12271_9_gram35 box12271_9_gram38
private theorem box12271_9_gram34_checked : box12271_9_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram34_run box12271_9_gram34_left_eq box12271_9_gram34_right_eq box12271_9_gram35_checked box12271_9_gram38_checked

private def box12271_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram33_right.bind (run row12271Orientation.signs 3 0x50b8b130b120))).map Grid.toRows)
private def box12271_9_gram39_run0 : Option (Grid 12) := box12271_9_gram39_run0Rows.map Grid.ofRows
private theorem box12271_9_gram39_run0_eq : (box12271_9_gram33_right.bind (run row12271Orientation.signs 3 0x50b8b130b120)) = box12271_9_gram39_run0 := by decide +kernel

private theorem box12271_9_gram39_run : box12271_9_gram33_right.bind (run row12271Orientation.signs 3 0x50b8b130b120) = box12271_9_gram39_run0 :=
  box12271_9_gram39_run0_eq

private def box12271_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram39_run0 0 0 3 11 (-149372964888505) false).map Grid.toRows)
private def box12271_9_gram39_left : Option (Grid 12) := box12271_9_gram39_leftRows.map Grid.ofRows
private theorem box12271_9_gram39_left_eq : splitChild? row12271Orientation.signs box12271_9_gram39_run0 0 0 3 11 (-149372964888505) false = box12271_9_gram39_left := by decide +kernel

private def box12271_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram39_run0 0 0 3 11 (-149372964888505) true).map Grid.toRows)
private def box12271_9_gram39_right : Option (Grid 12) := box12271_9_gram39_rightRows.map Grid.ofRows
private theorem box12271_9_gram39_right_eq : splitChild? row12271Orientation.signs box12271_9_gram39_run0 0 0 3 11 (-149372964888505) true = box12271_9_gram39_right := by decide +kernel

private def box12271_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a2b0a210321032b8b29682b5a1b492b1b4a1b25151b021b05120b21050b8a8b7b1a491a4a5b3a0b3a183a08380735073875321b08170b21075b853b8a8b7a3b787b370b321b0b130))).map Grid.toRows)
private def box12271_9_gram40_run0 : Option (Grid 12) := box12271_9_gram40_run0Rows.map Grid.ofRows
private theorem box12271_9_gram40_run0_eq : (box12271_9_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a2b0a210321032b8b29682b5a1b492b1b4a1b25151b021b05120b21050b8a8b7b1a491a4a5b3a0b3a183a08380735073875321b08170b21075b853b8a8b7a3b787b370b321b0b130)) = box12271_9_gram40_run0 := by decide +kernel

private def box12271_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram40_run0.bind (run row12271Orientation.signs 8 0x82b5b28582a3a253a2b0a210321032b8))).map Grid.toRows)
private def box12271_9_gram40_run32 : Option (Grid 12) := box12271_9_gram40_run32Rows.map Grid.ofRows
private theorem box12271_9_gram40_run32_eq : (box12271_9_gram40_run0.bind (run row12271Orientation.signs 8 0x82b5b28582a3a253a2b0a210321032b8)) = box12271_9_gram40_run32 := by decide +kernel

private theorem box12271_9_gram40_run : box12271_9_gram39_left.bind (run row12271Orientation.signs 40 0x82b5b28582a3a253a2b0a210321032b8b29682b5a1b492b1b4a1b25151b021b05120b21050b8a8b7b1a491a4a5b3a0b3a183a08380735073875321b08170b21075b853b8a8b7a3b787b370b321b0b130) = box12271_9_gram40_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0x82b5b28582a3a253a2b0a210321032b8b29682b5a1b492b1b4a1b25151b021b05120b21050b8a8b7b1a491a4a5b3a0b3a183a08380735073875321b08170b21075b853b8a8b7a3b787b370b321b0b130 box12271_9_gram40_run0_eq (box12271_9_gram40_run32_eq)

def box12271_9_gram40 : Tree 12 := .close 40 0x82b5b28582a3a253a2b0a210321032b8b29682b5a1b492b1b4a1b25151b021b05120b21050b8a8b7b1a491a4a5b3a0b3a183a08380735073875321b08170b21075b853b8a8b7a3b787b370b321b0b130
private theorem box12271_9_gram40_checked : box12271_9_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram40_run (by decide +kernel)

private def box12271_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram39_right.bind (run row12271Orientation.signs 31 0xb931b190b160613061b960b9619490b191b090b691a4b183a183605290318170a8b791a4a9b365b3a1837083817093b863b853b8a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_9_gram41_run0 : Option (Grid 12) := box12271_9_gram41_run0Rows.map Grid.ofRows
private theorem box12271_9_gram41_run0_eq : (box12271_9_gram39_right.bind (run row12271Orientation.signs 31 0xb931b190b160613061b960b9619490b191b090b691a4b183a183605290318170a8b791a4a9b365b3a1837083817093b863b853b8a3b793b763b787b370b3)) = box12271_9_gram41_run0 := by decide +kernel

private theorem box12271_9_gram41_run : box12271_9_gram39_right.bind (run row12271Orientation.signs 31 0xb931b190b160613061b960b9619490b191b090b691a4b183a183605290318170a8b791a4a9b365b3a1837083817093b863b853b8a3b793b763b787b370b3) = box12271_9_gram41_run0 :=
  box12271_9_gram41_run0_eq

def box12271_9_gram41 : Tree 12 := .close 31 0xb931b190b160613061b960b9619490b191b090b691a4b183a183605290318170a8b791a4a9b365b3a1837083817093b863b853b8a3b793b763b787b370b3
private theorem box12271_9_gram41_checked : box12271_9_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram41_run (by decide +kernel)

def box12271_9_gram39 : Tree 12 := .split 3 0x50b8b130b120 3 11 (-149372964888505) box12271_9_gram40 box12271_9_gram41
private theorem box12271_9_gram39_checked : box12271_9_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram39_run box12271_9_gram39_left_eq box12271_9_gram39_right_eq box12271_9_gram40_checked box12271_9_gram41_checked

def box12271_9_gram33 : Tree 12 := .split 4 0x7083875353b887b3 0 11 (40242835471930) box12271_9_gram34 box12271_9_gram39
private theorem box12271_9_gram33_checked : box12271_9_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram33_run box12271_9_gram33_left_eq box12271_9_gram33_right_eq box12271_9_gram34_checked box12271_9_gram39_checked

def box12271_9_gram29 : Tree 12 := .split 0 0x0 3 11 (-168742723994950) box12271_9_gram30 box12271_9_gram33
private theorem box12271_9_gram29_checked : box12271_9_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram29_run box12271_9_gram29_left_eq box12271_9_gram29_right_eq box12271_9_gram30_checked box12271_9_gram33_checked

private def box12271_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram28_right.bind (run row12271Orientation.signs 32 0x32b882b5b28582a3a2737253b230a230321053b832b8a3b72130b310321032b82130b120b31032b882b5b285b12082b5b285a0b3a3b782b5b310b210b130b120))).map Grid.toRows)
private def box12271_9_gram42_run0 : Option (Grid 12) := box12271_9_gram42_run0Rows.map Grid.ofRows
private theorem box12271_9_gram42_run0_eq : (box12271_9_gram28_right.bind (run row12271Orientation.signs 32 0x32b882b5b28582a3a2737253b230a230321053b832b8a3b72130b310321032b82130b120b31032b882b5b285b12082b5b285a0b3a3b782b5b310b210b130b120)) = box12271_9_gram42_run0 := by decide +kernel

private theorem box12271_9_gram42_run : box12271_9_gram28_right.bind (run row12271Orientation.signs 32 0x32b882b5b28582a3a2737253b230a230321053b832b8a3b72130b310321032b82130b120b31032b882b5b285b12082b5b285a0b3a3b782b5b310b210b130b120) = box12271_9_gram42_run0 :=
  box12271_9_gram42_run0_eq

def box12271_9_gram42 : Tree 12 := .close 32 0x32b882b5b28582a3a2737253b230a230321053b832b8a3b72130b310321032b82130b120b31032b882b5b285b12082b5b285a0b3a3b782b5b310b210b130b120
private theorem box12271_9_gram42_checked : box12271_9_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram42_run (by decide +kernel)

def box12271_9_gram28 : Tree 12 := .split 0 0x0 0 11 (64134179291346) box12271_9_gram29 box12271_9_gram42
private theorem box12271_9_gram28_checked : box12271_9_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram28_run box12271_9_gram28_left_eq box12271_9_gram28_right_eq box12271_9_gram29_checked box12271_9_gram42_checked

private def box12271_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7))).map Grid.toRows)
private def box12271_9_gram43_run0 : Option (Grid 12) := box12271_9_gram43_run0Rows.map Grid.ofRows
private theorem box12271_9_gram43_run0_eq : (box12271_9_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7)) = box12271_9_gram43_run0 := by decide +kernel

private theorem box12271_9_gram43_run : box12271_9_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7) = box12271_9_gram43_run0 :=
  box12271_9_gram43_run0_eq

private def box12271_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram43_run0 0 0 0 11 (64134179291346) false).map Grid.toRows)
private def box12271_9_gram43_left : Option (Grid 12) := box12271_9_gram43_leftRows.map Grid.ofRows
private theorem box12271_9_gram43_left_eq : splitChild? row12271Orientation.signs box12271_9_gram43_run0 0 0 0 11 (64134179291346) false = box12271_9_gram43_left := by decide +kernel

private def box12271_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram43_run0 0 0 0 11 (64134179291346) true).map Grid.toRows)
private def box12271_9_gram43_right : Option (Grid 12) := box12271_9_gram43_rightRows.map Grid.ofRows
private theorem box12271_9_gram43_right_eq : splitChild? row12271Orientation.signs box12271_9_gram43_run0 0 0 0 11 (64134179291346) true = box12271_9_gram43_right := by decide +kernel

private def box12271_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram43_left.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_9_gram44_run0 : Option (Grid 12) := box12271_9_gram44_run0Rows.map Grid.ofRows
private theorem box12271_9_gram44_run0_eq : (box12271_9_gram43_left.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_9_gram44_run0 := by decide +kernel

private theorem box12271_9_gram44_run : box12271_9_gram43_left.bind (run row12271Orientation.signs 1 0x50b8) = box12271_9_gram44_run0 :=
  box12271_9_gram44_run0_eq

private def box12271_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram44_run0 0 0 3 11 (-91263687569168) false).map Grid.toRows)
private def box12271_9_gram44_left : Option (Grid 12) := box12271_9_gram44_leftRows.map Grid.ofRows
private theorem box12271_9_gram44_left_eq : splitChild? row12271Orientation.signs box12271_9_gram44_run0 0 0 3 11 (-91263687569168) false = box12271_9_gram44_left := by decide +kernel

private def box12271_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram44_run0 0 0 3 11 (-91263687569168) true).map Grid.toRows)
private def box12271_9_gram44_right : Option (Grid 12) := box12271_9_gram44_rightRows.map Grid.ofRows
private theorem box12271_9_gram44_right_eq : splitChild? row12271Orientation.signs box12271_9_gram44_run0 0 0 3 11 (-91263687569168) true = box12271_9_gram44_right := by decide +kernel

private def box12271_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram44_left.bind (run row12271Orientation.signs 11 0x2130321021303260605265a7a9b3a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_9_gram45_run0 : Option (Grid 12) := box12271_9_gram45_run0Rows.map Grid.ofRows
private theorem box12271_9_gram45_run0_eq : (box12271_9_gram44_left.bind (run row12271Orientation.signs 11 0x2130321021303260605265a7a9b3a5b353b8a3b7a6b3)) = box12271_9_gram45_run0 := by decide +kernel

private theorem box12271_9_gram45_run : box12271_9_gram44_left.bind (run row12271Orientation.signs 11 0x2130321021303260605265a7a9b3a5b353b8a3b7a6b3) = box12271_9_gram45_run0 :=
  box12271_9_gram45_run0_eq

private def box12271_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram45_run0 0 0 0 11 (40242835471930) false).map Grid.toRows)
private def box12271_9_gram45_left : Option (Grid 12) := box12271_9_gram45_leftRows.map Grid.ofRows
private theorem box12271_9_gram45_left_eq : splitChild? row12271Orientation.signs box12271_9_gram45_run0 0 0 0 11 (40242835471930) false = box12271_9_gram45_left := by decide +kernel

private def box12271_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram45_run0 0 0 0 11 (40242835471930) true).map Grid.toRows)
private def box12271_9_gram45_right : Option (Grid 12) := box12271_9_gram45_rightRows.map Grid.ofRows
private theorem box12271_9_gram45_right_eq : splitChild? row12271Orientation.signs box12271_9_gram45_run0 0 0 0 11 (40242835471930) true = box12271_9_gram45_right := by decide +kernel

private def box12271_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram45_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0))).map Grid.toRows)
private def box12271_9_gram46_run0 : Option (Grid 12) := box12271_9_gram46_run0Rows.map Grid.ofRows
private theorem box12271_9_gram46_run0_eq : (box12271_9_gram45_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0)) = box12271_9_gram46_run0 := by decide +kernel

private theorem box12271_9_gram46_run : box12271_9_gram45_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0) = box12271_9_gram46_run0 :=
  box12271_9_gram46_run0_eq

def box12271_9_gram46 : Tree 12 := .close 4 0x60b3608386b063b0
private theorem box12271_9_gram46_checked : box12271_9_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram46_run (by decide +kernel)

private def box12271_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram45_right.bind (run row12271Orientation.signs 32 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b36052326021306320321065a7a6b3605272613260213063206120321065a7a6b3605221306320321065a7a6b3213063b886b032603210605221305120321050b821303210))).map Grid.toRows)
private def box12271_9_gram47_run0 : Option (Grid 12) := box12271_9_gram47_run0Rows.map Grid.ofRows
private theorem box12271_9_gram47_run0_eq : (box12271_9_gram45_right.bind (run row12271Orientation.signs 32 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b36052326021306320321065a7a6b3605272613260213063206120321065a7a6b3605221306320321065a7a6b3213063b886b032603210605221305120321050b821303210)) = box12271_9_gram47_run0 := by decide +kernel

private def box12271_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram47_run0.bind (run row12271Orientation.signs 32 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b360523260))).map Grid.toRows)
private def box12271_9_gram47_run32 : Option (Grid 12) := box12271_9_gram47_run32Rows.map Grid.ofRows
private theorem box12271_9_gram47_run32_eq : (box12271_9_gram47_run0.bind (run row12271Orientation.signs 32 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b360523260)) = box12271_9_gram47_run32 := by decide +kernel

private def box12271_9_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram47_run32.bind (run row12271Orientation.signs 18 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b25381536153))).map Grid.toRows)
private def box12271_9_gram47_run64 : Option (Grid 12) := box12271_9_gram47_run64Rows.map Grid.ofRows
private theorem box12271_9_gram47_run64_eq : (box12271_9_gram47_run32.bind (run row12271Orientation.signs 18 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b25381536153)) = box12271_9_gram47_run64 := by decide +kernel

private theorem box12271_9_gram47_run : box12271_9_gram45_right.bind (run row12271Orientation.signs 82 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b36052326021306320321065a7a6b3605272613260213063206120321065a7a6b3605221306320321065a7a6b3213063b886b032603210605221305120321050b821303210) = box12271_9_gram47_run64 :=
  run_from_eq row12271Orientation.signs 32 50 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b36052326021306320321065a7a6b3605272613260213063206120321065a7a6b3605221306320321065a7a6b3213063b886b032603210605221305120321050b821303210 box12271_9_gram47_run0_eq (run_from_eq row12271Orientation.signs 32 18 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b360523260 box12271_9_gram47_run32_eq (box12271_9_gram47_run64_eq))

def box12271_9_gram47 : Tree 12 := .close 82 0xb632b291b921b1302130b120321092b632b6b17691a492b3a183b2638163b253815361536152513286b0326021306320321065a7b285a6b382a36573a27372536052326021306320321065a7a276a6b372536052326021306320321065a7a6b36052326021306320321065a7a6b3605272613260213063206120321065a7a6b3605221306320321065a7a6b3213063b886b032603210605221305120321050b821303210
private theorem box12271_9_gram47_checked : box12271_9_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram47_run (by decide +kernel)

def box12271_9_gram45 : Tree 12 := .split 11 0x2130321021303260605265a7a9b3a5b353b8a3b7a6b3 0 11 (40242835471930) box12271_9_gram46 box12271_9_gram47
private theorem box12271_9_gram45_checked : box12271_9_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram45_run box12271_9_gram45_left_eq box12271_9_gram45_right_eq box12271_9_gram46_checked box12271_9_gram47_checked

private def box12271_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram44_right.bind (run row12271Orientation.signs 9 0xb053506265b853b860b886b7b6a7a68787b3))).map Grid.toRows)
private def box12271_9_gram48_run0 : Option (Grid 12) := box12271_9_gram48_run0Rows.map Grid.ofRows
private theorem box12271_9_gram48_run0_eq : (box12271_9_gram44_right.bind (run row12271Orientation.signs 9 0xb053506265b853b860b886b7b6a7a68787b3)) = box12271_9_gram48_run0 := by decide +kernel

private theorem box12271_9_gram48_run : box12271_9_gram44_right.bind (run row12271Orientation.signs 9 0xb053506265b853b860b886b7b6a7a68787b3) = box12271_9_gram48_run0 :=
  box12271_9_gram48_run0_eq

def box12271_9_gram48 : Tree 12 := .close 9 0xb053506265b853b860b886b7b6a7a68787b3
private theorem box12271_9_gram48_checked : box12271_9_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram48_run (by decide +kernel)

def box12271_9_gram44 : Tree 12 := .split 1 0x50b8 3 11 (-91263687569168) box12271_9_gram45 box12271_9_gram48
private theorem box12271_9_gram44_checked : box12271_9_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram44_run box12271_9_gram44_left_eq box12271_9_gram44_right_eq box12271_9_gram45_checked box12271_9_gram48_checked

private def box12271_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram43_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_9_gram49_run0 : Option (Grid 12) := box12271_9_gram49_run0Rows.map Grid.ofRows
private theorem box12271_9_gram49_run0_eq : (box12271_9_gram43_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_9_gram49_run0 := by decide +kernel

private theorem box12271_9_gram49_run : box12271_9_gram43_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_9_gram49_run0 :=
  box12271_9_gram49_run0_eq

private def box12271_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram49_run0 0 0 3 11 (-91263687569168) false).map Grid.toRows)
private def box12271_9_gram49_left : Option (Grid 12) := box12271_9_gram49_leftRows.map Grid.ofRows
private theorem box12271_9_gram49_left_eq : splitChild? row12271Orientation.signs box12271_9_gram49_run0 0 0 3 11 (-91263687569168) false = box12271_9_gram49_left := by decide +kernel

private def box12271_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram49_run0 0 0 3 11 (-91263687569168) true).map Grid.toRows)
private def box12271_9_gram49_right : Option (Grid 12) := box12271_9_gram49_rightRows.map Grid.ofRows
private theorem box12271_9_gram49_right_eq : splitChild? row12271Orientation.signs box12271_9_gram49_run0 0 0 3 11 (-91263687569168) true = box12271_9_gram49_right := by decide +kernel

private def box12271_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram49_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7))).map Grid.toRows)
private def box12271_9_gram50_run0 : Option (Grid 12) := box12271_9_gram50_run0Rows.map Grid.ofRows
private theorem box12271_9_gram50_run0_eq : (box12271_9_gram49_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7)) = box12271_9_gram50_run0 := by decide +kernel

private theorem box12271_9_gram50_run : box12271_9_gram49_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7) = box12271_9_gram50_run0 :=
  box12271_9_gram50_run0_eq

private def box12271_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram50_run0 0 0 0 11 (88025523110762) false).map Grid.toRows)
private def box12271_9_gram50_left : Option (Grid 12) := box12271_9_gram50_leftRows.map Grid.ofRows
private theorem box12271_9_gram50_left_eq : splitChild? row12271Orientation.signs box12271_9_gram50_run0 0 0 0 11 (88025523110762) false = box12271_9_gram50_left := by decide +kernel

private def box12271_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram50_run0 0 0 0 11 (88025523110762) true).map Grid.toRows)
private def box12271_9_gram50_right : Option (Grid 12) := box12271_9_gram50_rightRows.map Grid.ofRows
private theorem box12271_9_gram50_right_eq : splitChild? row12271Orientation.signs box12271_9_gram50_run0 0 0 0 11 (88025523110762) true = box12271_9_gram50_right := by decide +kernel

private def box12271_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram50_left.bind (run row12271Orientation.signs 2 0x512050b8))).map Grid.toRows)
private def box12271_9_gram51_run0 : Option (Grid 12) := box12271_9_gram51_run0Rows.map Grid.ofRows
private theorem box12271_9_gram51_run0_eq : (box12271_9_gram50_left.bind (run row12271Orientation.signs 2 0x512050b8)) = box12271_9_gram51_run0 := by decide +kernel

private theorem box12271_9_gram51_run : box12271_9_gram50_left.bind (run row12271Orientation.signs 2 0x512050b8) = box12271_9_gram51_run0 :=
  box12271_9_gram51_run0_eq

private def box12271_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram51_run0 0 0 3 11 (-110633446675614) false).map Grid.toRows)
private def box12271_9_gram51_left : Option (Grid 12) := box12271_9_gram51_leftRows.map Grid.ofRows
private theorem box12271_9_gram51_left_eq : splitChild? row12271Orientation.signs box12271_9_gram51_run0 0 0 3 11 (-110633446675614) false = box12271_9_gram51_left := by decide +kernel

private def box12271_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram51_run0 0 0 3 11 (-110633446675614) true).map Grid.toRows)
private def box12271_9_gram51_right : Option (Grid 12) := box12271_9_gram51_rightRows.map Grid.ofRows
private theorem box12271_9_gram51_right_eq : splitChild? row12271Orientation.signs box12271_9_gram51_run0 0 0 3 11 (-110633446675614) true = box12271_9_gram51_right := by decide +kernel

private def box12271_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram51_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130))).map Grid.toRows)
private def box12271_9_gram52_run0 : Option (Grid 12) := box12271_9_gram52_run0Rows.map Grid.ofRows
private theorem box12271_9_gram52_run0_eq : (box12271_9_gram51_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130)) = box12271_9_gram52_run0 := by decide +kernel

private theorem box12271_9_gram52_run : box12271_9_gram51_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130) = box12271_9_gram52_run0 :=
  box12271_9_gram52_run0_eq

def box12271_9_gram52 : Tree 12 := .close 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130
private theorem box12271_9_gram52_checked : box12271_9_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram52_run (by decide +kernel)

private def box12271_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram51_right.bind (run row12271Orientation.signs 18 0x903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_9_gram53_run0 : Option (Grid 12) := box12271_9_gram53_run0Rows.map Grid.ofRows
private theorem box12271_9_gram53_run0_eq : (box12271_9_gram51_right.bind (run row12271Orientation.signs 18 0x903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3)) = box12271_9_gram53_run0 := by decide +kernel

private theorem box12271_9_gram53_run : box12271_9_gram51_right.bind (run row12271Orientation.signs 18 0x903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3) = box12271_9_gram53_run0 :=
  box12271_9_gram53_run0_eq

def box12271_9_gram53 : Tree 12 := .close 18 0x903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3
private theorem box12271_9_gram53_checked : box12271_9_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram53_run (by decide +kernel)

def box12271_9_gram51 : Tree 12 := .split 2 0x512050b8 3 11 (-110633446675614) box12271_9_gram52 box12271_9_gram53
private theorem box12271_9_gram51_checked : box12271_9_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram51_run box12271_9_gram51_left_eq box12271_9_gram51_right_eq box12271_9_gram52_checked box12271_9_gram53_checked

private def box12271_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram50_right.bind (run row12271Orientation.signs 27 0x10baa1b7b1a7a194a0b1a03191b0b120b285a194903191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120))).map Grid.toRows)
private def box12271_9_gram54_run0 : Option (Grid 12) := box12271_9_gram54_run0Rows.map Grid.ofRows
private theorem box12271_9_gram54_run0_eq : (box12271_9_gram50_right.bind (run row12271Orientation.signs 27 0x10baa1b7b1a7a194a0b1a03191b0b120b285a194903191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120)) = box12271_9_gram54_run0 := by decide +kernel

private theorem box12271_9_gram54_run : box12271_9_gram50_right.bind (run row12271Orientation.signs 27 0x10baa1b7b1a7a194a0b1a03191b0b120b285a194903191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120) = box12271_9_gram54_run0 :=
  box12271_9_gram54_run0_eq

def box12271_9_gram54 : Tree 12 := .close 27 0x10baa1b7b1a7a194a0b1a03191b0b120b285a194903191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120
private theorem box12271_9_gram54_checked : box12271_9_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram54_run (by decide +kernel)

def box12271_9_gram50 : Tree 12 := .split 4 0xa9b3a5b353b8a3b7 0 11 (88025523110762) box12271_9_gram51 box12271_9_gram54
private theorem box12271_9_gram50_checked : box12271_9_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram50_run box12271_9_gram50_left_eq box12271_9_gram50_right_eq box12271_9_gram51_checked box12271_9_gram54_checked

private def box12271_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram49_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_9_gram55_run0 : Option (Grid 12) := box12271_9_gram55_run0Rows.map Grid.ofRows
private theorem box12271_9_gram55_run0_eq : (box12271_9_gram49_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_9_gram55_run0 := by decide +kernel

private theorem box12271_9_gram55_run : box12271_9_gram49_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_9_gram55_run0 :=
  box12271_9_gram55_run0_eq

def box12271_9_gram55 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_9_gram55_checked : box12271_9_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram55_run (by decide +kernel)

def box12271_9_gram49 : Tree 12 := .split 1 0xb120 3 11 (-91263687569168) box12271_9_gram50 box12271_9_gram55
private theorem box12271_9_gram49_checked : box12271_9_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram49_run box12271_9_gram49_left_eq box12271_9_gram49_right_eq box12271_9_gram50_checked box12271_9_gram55_checked

def box12271_9_gram43 : Tree 12 := .split 4 0x93b863b893b763b7 0 11 (64134179291346) box12271_9_gram44 box12271_9_gram49
private theorem box12271_9_gram43_checked : box12271_9_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram43_run box12271_9_gram43_left_eq box12271_9_gram43_right_eq box12271_9_gram44_checked box12271_9_gram49_checked

def box12271_9_gram27 : Tree 12 := .split 0 0x0 3 11 (-130003205782059) box12271_9_gram28 box12271_9_gram43
private theorem box12271_9_gram27_checked : box12271_9_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram27_run box12271_9_gram27_left_eq box12271_9_gram27_right_eq box12271_9_gram28_checked box12271_9_gram43_checked

private def box12271_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram26_right.bind (run row12271Orientation.signs 23 0x93b893b7a1838170b31070b9b0869783867363b7b310b086867393b863b7b310b086867363b7b31090b887b0b120))).map Grid.toRows)
private def box12271_9_gram56_run0 : Option (Grid 12) := box12271_9_gram56_run0Rows.map Grid.ofRows
private theorem box12271_9_gram56_run0_eq : (box12271_9_gram26_right.bind (run row12271Orientation.signs 23 0x93b893b7a1838170b31070b9b0869783867363b7b310b086867393b863b7b310b086867363b7b31090b887b0b120)) = box12271_9_gram56_run0 := by decide +kernel

private theorem box12271_9_gram56_run : box12271_9_gram26_right.bind (run row12271Orientation.signs 23 0x93b893b7a1838170b31070b9b0869783867363b7b310b086867393b863b7b310b086867363b7b31090b887b0b120) = box12271_9_gram56_run0 :=
  box12271_9_gram56_run0_eq

private def box12271_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram56_run0 0 0 0 11 (156701038464685) false).map Grid.toRows)
private def box12271_9_gram56_left : Option (Grid 12) := box12271_9_gram56_leftRows.map Grid.ofRows
private theorem box12271_9_gram56_left_eq : splitChild? row12271Orientation.signs box12271_9_gram56_run0 0 0 0 11 (156701038464685) false = box12271_9_gram56_left := by decide +kernel

private def box12271_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram56_run0 0 0 0 11 (156701038464685) true).map Grid.toRows)
private def box12271_9_gram56_right : Option (Grid 12) := box12271_9_gram56_rightRows.map Grid.ofRows
private theorem box12271_9_gram56_right_eq : splitChild? row12271Orientation.signs box12271_9_gram56_run0 0 0 0 11 (156701038464685) true = box12271_9_gram56_right := by decide +kernel

private def box12271_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram56_left.bind (run row12271Orientation.signs 32 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b98091709710931053a85198a37591a4a5b395b3a983a183907190319170817070b953a8b386a37591a4a9b3a5b39783a183903193b853a8a3b793b763b791a4a9b3a5b39183b310))).map Grid.toRows)
private def box12271_9_gram57_run0 : Option (Grid 12) := box12271_9_gram57_run0Rows.map Grid.ofRows
private theorem box12271_9_gram57_run0_eq : (box12271_9_gram56_left.bind (run row12271Orientation.signs 32 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b98091709710931053a85198a37591a4a5b395b3a983a183907190319170817070b953a8b386a37591a4a9b3a5b39783a183903193b853a8a3b793b763b791a4a9b3a5b39183b310)) = box12271_9_gram57_run0 := by decide +kernel

private def box12271_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram57_run0.bind (run row12271Orientation.signs 18 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b980917097109310))).map Grid.toRows)
private def box12271_9_gram57_run32 : Option (Grid 12) := box12271_9_gram57_run32Rows.map Grid.ofRows
private theorem box12271_9_gram57_run32_eq : (box12271_9_gram57_run0.bind (run row12271Orientation.signs 18 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b980917097109310)) = box12271_9_gram57_run32 := by decide +kernel

private theorem box12271_9_gram57_run : box12271_9_gram56_left.bind (run row12271Orientation.signs 50 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b98091709710931053a85198a37591a4a5b395b3a983a183907190319170817070b953a8b386a37591a4a9b3a5b39783a183903193b853a8a3b793b763b791a4a9b3a5b39183b310) = box12271_9_gram57_run32 :=
  run_from_eq row12271Orientation.signs 32 18 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b98091709710931053a85198a37591a4a5b395b3a983a183907190319170817070b953a8b386a37591a4a9b3a5b39783a183903193b853a8a3b793b763b791a4a9b3a5b39183b310 box12271_9_gram57_run0_eq (box12271_9_gram57_run32_eq)

def box12271_9_gram57 : Tree 12 := .close 50 0x51b8b19881b7b1a751a7519791a4a194a5b3a9839783a18371838790b98091709710931053a85198a37591a4a5b395b3a983a183907190319170817070b953a8b386a37591a4a9b3a5b39783a183903193b853a8a3b793b763b791a4a9b3a5b39183b310
private theorem box12271_9_gram57_checked : box12271_9_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram57_run (by decide +kernel)

private def box12271_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram56_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_9_gram58_run0 : Option (Grid 12) := box12271_9_gram58_run0Rows.map Grid.ofRows
private theorem box12271_9_gram58_run0_eq : (box12271_9_gram56_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_9_gram58_run0 := by decide +kernel

private theorem box12271_9_gram58_run : box12271_9_gram56_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_9_gram58_run0 :=
  box12271_9_gram58_run0_eq

def box12271_9_gram58 : Tree 12 := .close 1 0xb130
private theorem box12271_9_gram58_checked : box12271_9_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram58_run (by decide +kernel)

def box12271_9_gram56 : Tree 12 := .split 23 0x93b893b7a1838170b31070b9b0869783867363b7b310b086867393b863b7b310b086867363b7b31090b887b0b120 0 11 (156701038464685) box12271_9_gram57 box12271_9_gram58
private theorem box12271_9_gram56_checked : box12271_9_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram56_run box12271_9_gram56_left_eq box12271_9_gram56_right_eq box12271_9_gram57_checked box12271_9_gram58_checked

def box12271_9_gram26 : Tree 12 := .split 1 0x90b8 0 11 (111916866930178) box12271_9_gram27 box12271_9_gram56
theorem box12271_9_gram26_checked : box12271_9_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram26_run box12271_9_gram26_left_eq box12271_9_gram26_right_eq box12271_9_gram27_checked box12271_9_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
