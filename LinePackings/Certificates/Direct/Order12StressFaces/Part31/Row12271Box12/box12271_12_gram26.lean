module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.Bounds

/-! # Gram checks for row 12271 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_12_gram26_run0 : Option (Grid 12) := box12271_12_gram26_run0Rows.map Grid.ofRows
private theorem box12271_12_gram26_run0_eq : (box12271_12_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_12_gram26_run0 := by decide +kernel

private theorem box12271_12_gram26_run : box12271_12_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_12_gram26_run0 :=
  box12271_12_gram26_run0_eq

private def box12271_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram26_run0 0 0 0 11 (113722338616179) false).map Grid.toRows)
private def box12271_12_gram26_left : Option (Grid 12) := box12271_12_gram26_leftRows.map Grid.ofRows
private theorem box12271_12_gram26_left_eq : splitChild? row12271Orientation.signs box12271_12_gram26_run0 0 0 0 11 (113722338616179) false = box12271_12_gram26_left := by decide +kernel

private def box12271_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram26_run0 0 0 0 11 (113722338616179) true).map Grid.toRows)
private def box12271_12_gram26_right : Option (Grid 12) := box12271_12_gram26_rightRows.map Grid.ofRows
private theorem box12271_12_gram26_right_eq : splitChild? row12271Orientation.signs box12271_12_gram26_run0 0 0 0 11 (113722338616179) true = box12271_12_gram26_right := by decide +kernel

private theorem box12271_12_gram27_run : box12271_12_gram26_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram26_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram26_left

private def box12271_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram26_left 0 0 3 11 (-131919912123289) false).map Grid.toRows)
private def box12271_12_gram27_left : Option (Grid 12) := box12271_12_gram27_leftRows.map Grid.ofRows
private theorem box12271_12_gram27_left_eq : splitChild? row12271Orientation.signs box12271_12_gram26_left 0 0 3 11 (-131919912123289) false = box12271_12_gram27_left := by decide +kernel

private def box12271_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram26_left 0 0 3 11 (-131919912123289) true).map Grid.toRows)
private def box12271_12_gram27_right : Option (Grid 12) := box12271_12_gram27_rightRows.map Grid.ofRows
private theorem box12271_12_gram27_right_eq : splitChild? row12271Orientation.signs box12271_12_gram26_left 0 0 3 11 (-131919912123289) true = box12271_12_gram27_right := by decide +kernel

private def box12271_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7))).map Grid.toRows)
private def box12271_12_gram28_run0 : Option (Grid 12) := box12271_12_gram28_run0Rows.map Grid.ofRows
private theorem box12271_12_gram28_run0_eq : (box12271_12_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7)) = box12271_12_gram28_run0 := by decide +kernel

private theorem box12271_12_gram28_run : box12271_12_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7) = box12271_12_gram28_run0 :=
  box12271_12_gram28_run0_eq

private def box12271_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram28_run0 0 0 0 11 (66279462022506) false).map Grid.toRows)
private def box12271_12_gram28_left : Option (Grid 12) := box12271_12_gram28_leftRows.map Grid.ofRows
private theorem box12271_12_gram28_left_eq : splitChild? row12271Orientation.signs box12271_12_gram28_run0 0 0 0 11 (66279462022506) false = box12271_12_gram28_left := by decide +kernel

private def box12271_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram28_run0 0 0 0 11 (66279462022506) true).map Grid.toRows)
private def box12271_12_gram28_right : Option (Grid 12) := box12271_12_gram28_rightRows.map Grid.ofRows
private theorem box12271_12_gram28_right_eq : splitChild? row12271Orientation.signs box12271_12_gram28_run0 0 0 0 11 (66279462022506) true = box12271_12_gram28_right := by decide +kernel

private theorem box12271_12_gram29_run : box12271_12_gram28_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram28_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram28_left

private def box12271_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram28_left 0 0 3 11 (-170255231025965) false).map Grid.toRows)
private def box12271_12_gram29_left : Option (Grid 12) := box12271_12_gram29_leftRows.map Grid.ofRows
private theorem box12271_12_gram29_left_eq : splitChild? row12271Orientation.signs box12271_12_gram28_left 0 0 3 11 (-170255231025965) false = box12271_12_gram29_left := by decide +kernel

private def box12271_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram28_left 0 0 3 11 (-170255231025965) true).map Grid.toRows)
private def box12271_12_gram29_right : Option (Grid 12) := box12271_12_gram29_rightRows.map Grid.ofRows
private theorem box12271_12_gram29_right_eq : splitChild? row12271Orientation.signs box12271_12_gram28_left 0 0 3 11 (-170255231025965) true = box12271_12_gram29_right := by decide +kernel

private theorem box12271_12_gram30_run : box12271_12_gram29_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram29_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram29_left

private def box12271_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram29_left 0 0 3 11 (-189422890477303) false).map Grid.toRows)
private def box12271_12_gram30_left : Option (Grid 12) := box12271_12_gram30_leftRows.map Grid.ofRows
private theorem box12271_12_gram30_left_eq : splitChild? row12271Orientation.signs box12271_12_gram29_left 0 0 3 11 (-189422890477303) false = box12271_12_gram30_left := by decide +kernel

private def box12271_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram29_left 0 0 3 11 (-189422890477303) true).map Grid.toRows)
private def box12271_12_gram30_right : Option (Grid 12) := box12271_12_gram30_rightRows.map Grid.ofRows
private theorem box12271_12_gram30_right_eq : splitChild? row12271Orientation.signs box12271_12_gram29_left 0 0 3 11 (-189422890477303) true = box12271_12_gram30_right := by decide +kernel

private def box12271_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram30_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_12_gram31_run0 : Option (Grid 12) := box12271_12_gram31_run0Rows.map Grid.ofRows
private theorem box12271_12_gram31_run0_eq : (box12271_12_gram30_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_12_gram31_run0 := by decide +kernel

private theorem box12271_12_gram31_run : box12271_12_gram30_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_12_gram31_run0 :=
  box12271_12_gram31_run0_eq

def box12271_12_gram31 : Tree 12 := .close 1 0xb130
private theorem box12271_12_gram31_checked : box12271_12_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram31_run (by decide +kernel)

private def box12271_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram30_right.bind (run row12271Orientation.signs 32 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5a1b47153b25151b021b0b1a491a4a183a083a5735073b25151b021b0b130512075b850b8a8b7b1a4a5b3a0b3a183b083708380738753817053b8a3b787b370b3))).map Grid.toRows)
private def box12271_12_gram32_run0 : Option (Grid 12) := box12271_12_gram32_run0Rows.map Grid.ofRows
private theorem box12271_12_gram32_run0_eq : (box12271_12_gram30_right.bind (run row12271Orientation.signs 32 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5a1b47153b25151b021b0b1a491a4a183a083a5735073b25151b021b0b130512075b850b8a8b7b1a4a5b3a0b3a183b083708380738753817053b8a3b787b370b3)) = box12271_12_gram32_run0 := by decide +kernel

private def box12271_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram32_run0.bind (run row12271Orientation.signs 17 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5))).map Grid.toRows)
private def box12271_12_gram32_run32 : Option (Grid 12) := box12271_12_gram32_run32Rows.map Grid.ofRows
private theorem box12271_12_gram32_run32_eq : (box12271_12_gram32_run0.bind (run row12271Orientation.signs 17 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5)) = box12271_12_gram32_run32 := by decide +kernel

private theorem box12271_12_gram32_run : box12271_12_gram30_right.bind (run row12271Orientation.signs 49 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5a1b47153b25151b021b0b1a491a4a183a083a5735073b25151b021b0b130512075b850b8a8b7b1a4a5b3a0b3a183b083708380738753817053b8a3b787b370b3) = box12271_12_gram32_run32 :=
  run_from_eq row12271Orientation.signs 32 17 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5a1b47153b25151b021b0b1a491a4a183a083a5735073b25151b021b0b130512075b850b8a8b7b1a4a5b3a0b3a183b083708380738753817053b8a3b787b370b3 box12271_12_gram32_run0_eq (box12271_12_gram32_run32_eq)

def box12271_12_gram32 : Tree 12 := .close 49 0xb21021b992b6b285b1a491a482a3a25391b292b1a2b032b021b0a2103210a1b782b5a1b47153b25151b021b0b1a491a4a183a083a5735073b25151b021b0b130512075b850b8a8b7b1a4a5b3a0b3a183b083708380738753817053b8a3b787b370b3
private theorem box12271_12_gram32_checked : box12271_12_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram32_run (by decide +kernel)

def box12271_12_gram30 : Tree 12 := .split 0 0x0 3 11 (-189422890477303) box12271_12_gram31 box12271_12_gram32
private theorem box12271_12_gram30_checked : box12271_12_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram30_run box12271_12_gram30_left_eq box12271_12_gram30_right_eq box12271_12_gram31_checked box12271_12_gram32_checked

private def box12271_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3))).map Grid.toRows)
private def box12271_12_gram33_run0 : Option (Grid 12) := box12271_12_gram33_run0Rows.map Grid.ofRows
private theorem box12271_12_gram33_run0_eq : (box12271_12_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3)) = box12271_12_gram33_run0 := by decide +kernel

private theorem box12271_12_gram33_run : box12271_12_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3) = box12271_12_gram33_run0 :=
  box12271_12_gram33_run0_eq

private def box12271_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram33_run0 0 0 0 11 (42566794663112) false).map Grid.toRows)
private def box12271_12_gram33_left : Option (Grid 12) := box12271_12_gram33_leftRows.map Grid.ofRows
private theorem box12271_12_gram33_left_eq : splitChild? row12271Orientation.signs box12271_12_gram33_run0 0 0 0 11 (42566794663112) false = box12271_12_gram33_left := by decide +kernel

private def box12271_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram33_run0 0 0 0 11 (42566794663112) true).map Grid.toRows)
private def box12271_12_gram33_right : Option (Grid 12) := box12271_12_gram33_rightRows.map Grid.ofRows
private theorem box12271_12_gram33_right_eq : splitChild? row12271Orientation.signs box12271_12_gram33_run0 0 0 0 11 (42566794663112) true = box12271_12_gram33_right := by decide +kernel

private def box12271_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130))).map Grid.toRows)
private def box12271_12_gram34_run0 : Option (Grid 12) := box12271_12_gram34_run0Rows.map Grid.ofRows
private theorem box12271_12_gram34_run0_eq : (box12271_12_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130)) = box12271_12_gram34_run0 := by decide +kernel

private theorem box12271_12_gram34_run : box12271_12_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130) = box12271_12_gram34_run0 :=
  box12271_12_gram34_run0_eq

private def box12271_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram34_run0 0 0 3 11 (-151087571574627) false).map Grid.toRows)
private def box12271_12_gram34_left : Option (Grid 12) := box12271_12_gram34_leftRows.map Grid.ofRows
private theorem box12271_12_gram34_left_eq : splitChild? row12271Orientation.signs box12271_12_gram34_run0 0 0 3 11 (-151087571574627) false = box12271_12_gram34_left := by decide +kernel

private def box12271_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram34_run0 0 0 3 11 (-151087571574627) true).map Grid.toRows)
private def box12271_12_gram34_right : Option (Grid 12) := box12271_12_gram34_rightRows.map Grid.ofRows
private theorem box12271_12_gram34_right_eq : splitChild? row12271Orientation.signs box12271_12_gram34_run0 0 0 3 11 (-151087571574627) true = box12271_12_gram34_right := by decide +kernel

private def box12271_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram34_left.bind (run row12271Orientation.signs 21 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7a5b3a0b3b183a0838173875353b8a8b7a3b787b3b130))).map Grid.toRows)
private def box12271_12_gram35_run0 : Option (Grid 12) := box12271_12_gram35_run0Rows.map Grid.ofRows
private theorem box12271_12_gram35_run0_eq : (box12271_12_gram34_left.bind (run row12271Orientation.signs 21 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7a5b3a0b3b183a0838173875353b8a8b7a3b787b3b130)) = box12271_12_gram35_run0 := by decide +kernel

private theorem box12271_12_gram35_run : box12271_12_gram34_left.bind (run row12271Orientation.signs 21 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7a5b3a0b3b183a0838173875353b8a8b7a3b787b3b130) = box12271_12_gram35_run0 :=
  box12271_12_gram35_run0_eq

private def box12271_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram35_run0 0 0 0 11 (30710460983415) false).map Grid.toRows)
private def box12271_12_gram35_left : Option (Grid 12) := box12271_12_gram35_leftRows.map Grid.ofRows
private theorem box12271_12_gram35_left_eq : splitChild? row12271Orientation.signs box12271_12_gram35_run0 0 0 0 11 (30710460983415) false = box12271_12_gram35_left := by decide +kernel

private def box12271_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram35_run0 0 0 0 11 (30710460983415) true).map Grid.toRows)
private def box12271_12_gram35_right : Option (Grid 12) := box12271_12_gram35_rightRows.map Grid.ofRows
private theorem box12271_12_gram35_right_eq : splitChild? row12271Orientation.signs box12271_12_gram35_run0 0 0 0 11 (30710460983415) true = box12271_12_gram35_right := by decide +kernel

private def box12271_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram35_left.bind (run row12271Orientation.signs 21 0xa194a941a9b091b090b690b260b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130))).map Grid.toRows)
private def box12271_12_gram36_run0 : Option (Grid 12) := box12271_12_gram36_run0Rows.map Grid.ofRows
private theorem box12271_12_gram36_run0_eq : (box12271_12_gram35_left.bind (run row12271Orientation.signs 21 0xa194a941a9b091b090b690b260b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130)) = box12271_12_gram36_run0 := by decide +kernel

private theorem box12271_12_gram36_run : box12271_12_gram35_left.bind (run row12271Orientation.signs 21 0xa194a941a9b091b090b690b260b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130) = box12271_12_gram36_run0 :=
  box12271_12_gram36_run0_eq

def box12271_12_gram36 : Tree 12 := .close 21 0xa194a941a9b091b090b690b260b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130
private theorem box12271_12_gram36_checked : box12271_12_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram36_run (by decide +kernel)

private def box12271_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram35_right.bind (run row12271Orientation.signs 32 0xb291b2619261b92191b061b021b0b12061b992b690b6b296b28582a3a25391b290b260b292b1b251a2b032b051b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130))).map Grid.toRows)
private def box12271_12_gram37_run0 : Option (Grid 12) := box12271_12_gram37_run0Rows.map Grid.ofRows
private theorem box12271_12_gram37_run0_eq : (box12271_12_gram35_right.bind (run row12271Orientation.signs 32 0xb291b2619261b92191b061b021b0b12061b992b690b6b296b28582a3a25391b290b260b292b1b251a2b032b051b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130)) = box12271_12_gram37_run0 := by decide +kernel

private def box12271_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram37_run0.bind (run row12271Orientation.signs 5 0xb291b2619261b92191b0))).map Grid.toRows)
private def box12271_12_gram37_run32 : Option (Grid 12) := box12271_12_gram37_run32Rows.map Grid.ofRows
private theorem box12271_12_gram37_run32_eq : (box12271_12_gram37_run0.bind (run row12271Orientation.signs 5 0xb291b2619261b92191b0)) = box12271_12_gram37_run32 := by decide +kernel

private theorem box12271_12_gram37_run : box12271_12_gram35_right.bind (run row12271Orientation.signs 37 0xb291b2619261b92191b061b021b0b12061b992b690b6b296b28582a3a25391b290b260b292b1b251a2b032b051b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130) = box12271_12_gram37_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0xb291b2619261b92191b061b021b0b12061b992b690b6b296b28582a3a25391b290b260b292b1b251a2b032b051b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130 box12271_12_gram37_run0_eq (box12271_12_gram37_run32_eq)

def box12271_12_gram37 : Tree 12 := .close 37 0xb291b2619261b92191b061b021b0b12061b992b690b6b296b28582a3a25391b290b260b292b1b251a2b032b051b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130
private theorem box12271_12_gram37_checked : box12271_12_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram37_run (by decide +kernel)

def box12271_12_gram35 : Tree 12 := .split 21 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0a8b7a5b3a0b3b183a0838173875353b8a8b7a3b787b3b130 0 11 (30710460983415) box12271_12_gram36 box12271_12_gram37
private theorem box12271_12_gram35_checked : box12271_12_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram35_run box12271_12_gram35_left_eq box12271_12_gram35_right_eq box12271_12_gram36_checked box12271_12_gram37_checked

private def box12271_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram34_right.bind (run row12271Orientation.signs 24 0xa19490b1903191b090b66052903191a4a9b3a5b365b3a0b3b183a183a083817393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_12_gram38_run0 : Option (Grid 12) := box12271_12_gram38_run0Rows.map Grid.ofRows
private theorem box12271_12_gram38_run0_eq : (box12271_12_gram34_right.bind (run row12271Orientation.signs 24 0xa19490b1903191b090b66052903191a4a9b3a5b365b3a0b3b183a183a083817393b863b853b8a8b7a3b793b763b787b3)) = box12271_12_gram38_run0 := by decide +kernel

private theorem box12271_12_gram38_run : box12271_12_gram34_right.bind (run row12271Orientation.signs 24 0xa19490b1903191b090b66052903191a4a9b3a5b365b3a0b3b183a183a083817393b863b853b8a8b7a3b793b763b787b3) = box12271_12_gram38_run0 :=
  box12271_12_gram38_run0_eq

private def box12271_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram38_run0 0 0 0 11 (30710460983415) false).map Grid.toRows)
private def box12271_12_gram38_left : Option (Grid 12) := box12271_12_gram38_leftRows.map Grid.ofRows
private theorem box12271_12_gram38_left_eq : splitChild? row12271Orientation.signs box12271_12_gram38_run0 0 0 0 11 (30710460983415) false = box12271_12_gram38_left := by decide +kernel

private def box12271_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram38_run0 0 0 0 11 (30710460983415) true).map Grid.toRows)
private def box12271_12_gram38_right : Option (Grid 12) := box12271_12_gram38_rightRows.map Grid.ofRows
private theorem box12271_12_gram38_right_eq : splitChild? row12271Orientation.signs box12271_12_gram38_run0 0 0 0 11 (30710460983415) true = box12271_12_gram38_right := by decide +kernel

private def box12271_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram38_left.bind (run row12271Orientation.signs 6 0x10bab1a7a194a0b191b0b130))).map Grid.toRows)
private def box12271_12_gram39_run0 : Option (Grid 12) := box12271_12_gram39_run0Rows.map Grid.ofRows
private theorem box12271_12_gram39_run0_eq : (box12271_12_gram38_left.bind (run row12271Orientation.signs 6 0x10bab1a7a194a0b191b0b130)) = box12271_12_gram39_run0 := by decide +kernel

private theorem box12271_12_gram39_run : box12271_12_gram38_left.bind (run row12271Orientation.signs 6 0x10bab1a7a194a0b191b0b130) = box12271_12_gram39_run0 :=
  box12271_12_gram39_run0_eq

def box12271_12_gram39 : Tree 12 := .close 6 0x10bab1a7a194a0b191b0b130
private theorem box12271_12_gram39_checked : box12271_12_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram39_run (by decide +kernel)

private def box12271_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram38_right.bind (run row12271Orientation.signs 32 0xa194a15351a2a531a231a2b091b021b0b1a051a0b250a210321090b6a194b19350b2605290b1a03191b021b0b25050b891a4a194a0b3a15350b290b191b051b0b250b130))).map Grid.toRows)
private def box12271_12_gram40_run0 : Option (Grid 12) := box12271_12_gram40_run0Rows.map Grid.ofRows
private theorem box12271_12_gram40_run0_eq : (box12271_12_gram38_right.bind (run row12271Orientation.signs 32 0xa194a15351a2a531a231a2b091b021b0b1a051a0b250a210321090b6a194b19350b2605290b1a03191b021b0b25050b891a4a194a0b3a15350b290b191b051b0b250b130)) = box12271_12_gram40_run0 := by decide +kernel

private def box12271_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram40_run0.bind (run row12271Orientation.signs 2 0xa194a153))).map Grid.toRows)
private def box12271_12_gram40_run32 : Option (Grid 12) := box12271_12_gram40_run32Rows.map Grid.ofRows
private theorem box12271_12_gram40_run32_eq : (box12271_12_gram40_run0.bind (run row12271Orientation.signs 2 0xa194a153)) = box12271_12_gram40_run32 := by decide +kernel

private theorem box12271_12_gram40_run : box12271_12_gram38_right.bind (run row12271Orientation.signs 34 0xa194a15351a2a531a231a2b091b021b0b1a051a0b250a210321090b6a194b19350b2605290b1a03191b021b0b25050b891a4a194a0b3a15350b290b191b051b0b250b130) = box12271_12_gram40_run32 :=
  run_from_eq row12271Orientation.signs 32 2 0xa194a15351a2a531a231a2b091b021b0b1a051a0b250a210321090b6a194b19350b2605290b1a03191b021b0b25050b891a4a194a0b3a15350b290b191b051b0b250b130 box12271_12_gram40_run0_eq (box12271_12_gram40_run32_eq)

def box12271_12_gram40 : Tree 12 := .close 34 0xa194a15351a2a531a231a2b091b021b0b1a051a0b250a210321090b6a194b19350b2605290b1a03191b021b0b25050b891a4a194a0b3a15350b290b191b051b0b250b130
private theorem box12271_12_gram40_checked : box12271_12_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram40_run (by decide +kernel)

def box12271_12_gram38 : Tree 12 := .split 24 0xa19490b1903191b090b66052903191a4a9b3a5b365b3a0b3b183a183a083817393b863b853b8a8b7a3b793b763b787b3 0 11 (30710460983415) box12271_12_gram39 box12271_12_gram40
private theorem box12271_12_gram38_checked : box12271_12_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram38_run box12271_12_gram38_left_eq box12271_12_gram38_right_eq box12271_12_gram39_checked box12271_12_gram40_checked

def box12271_12_gram34 : Tree 12 := .split 4 0x512050b850b2b130 3 11 (-151087571574627) box12271_12_gram35 box12271_12_gram38
private theorem box12271_12_gram34_checked : box12271_12_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram34_run box12271_12_gram34_left_eq box12271_12_gram34_right_eq box12271_12_gram35_checked box12271_12_gram38_checked

private def box12271_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram33_right.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_12_gram41_run0 : Option (Grid 12) := box12271_12_gram41_run0Rows.map Grid.ofRows
private theorem box12271_12_gram41_run0_eq : (box12271_12_gram33_right.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_12_gram41_run0 := by decide +kernel

private theorem box12271_12_gram41_run : box12271_12_gram33_right.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_12_gram41_run0 :=
  box12271_12_gram41_run0_eq

private def box12271_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram41_run0 0 0 3 11 (-151087571574627) false).map Grid.toRows)
private def box12271_12_gram41_left : Option (Grid 12) := box12271_12_gram41_leftRows.map Grid.ofRows
private theorem box12271_12_gram41_left_eq : splitChild? row12271Orientation.signs box12271_12_gram41_run0 0 0 3 11 (-151087571574627) false = box12271_12_gram41_left := by decide +kernel

private def box12271_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram41_run0 0 0 3 11 (-151087571574627) true).map Grid.toRows)
private def box12271_12_gram41_right : Option (Grid 12) := box12271_12_gram41_rightRows.map Grid.ofRows
private theorem box12271_12_gram41_right_eq : splitChild? row12271Orientation.signs box12271_12_gram41_run0 0 0 3 11 (-151087571574627) true = box12271_12_gram41_right := by decide +kernel

private def box12271_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram41_left.bind (run row12271Orientation.signs 26 0x10b3b15251322130b210321032b882b5b25151b021b05120b21050b8b1a4a183807321b08170b210a8b7a3b787b370b321b0b130))).map Grid.toRows)
private def box12271_12_gram42_run0 : Option (Grid 12) := box12271_12_gram42_run0Rows.map Grid.ofRows
private theorem box12271_12_gram42_run0_eq : (box12271_12_gram41_left.bind (run row12271Orientation.signs 26 0x10b3b15251322130b210321032b882b5b25151b021b05120b21050b8b1a4a183807321b08170b210a8b7a3b787b370b321b0b130)) = box12271_12_gram42_run0 := by decide +kernel

private theorem box12271_12_gram42_run : box12271_12_gram41_left.bind (run row12271Orientation.signs 26 0x10b3b15251322130b210321032b882b5b25151b021b05120b21050b8b1a4a183807321b08170b210a8b7a3b787b370b321b0b130) = box12271_12_gram42_run0 :=
  box12271_12_gram42_run0_eq

def box12271_12_gram42 : Tree 12 := .close 26 0x10b3b15251322130b210321032b882b5b25151b021b05120b21050b8b1a4a183807321b08170b210a8b7a3b787b370b321b0b130
private theorem box12271_12_gram42_checked : box12271_12_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram42_run (by decide +kernel)

private def box12271_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram41_right.bind (run row12271Orientation.signs 32 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b061b0b98060b9b19390b191b090b691a4b193b183a18360529031817075b8a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_12_gram43_run0 : Option (Grid 12) := box12271_12_gram43_run0Rows.map Grid.ofRows
private theorem box12271_12_gram43_run0_eq : (box12271_12_gram41_right.bind (run row12271Orientation.signs 32 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b061b0b98060b9b19390b191b090b691a4b193b183a18360529031817075b8a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_12_gram43_run0 := by decide +kernel

private def box12271_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram43_run0.bind (run row12271Orientation.signs 24 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b0))).map Grid.toRows)
private def box12271_12_gram43_run32 : Option (Grid 12) := box12271_12_gram43_run32Rows.map Grid.ofRows
private theorem box12271_12_gram43_run32_eq : (box12271_12_gram43_run0.bind (run row12271Orientation.signs 24 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b0)) = box12271_12_gram43_run32 := by decide +kernel

private theorem box12271_12_gram43_run : box12271_12_gram41_right.bind (run row12271Orientation.signs 56 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b061b0b98060b9b19390b191b090b691a4b193b183a18360529031817075b8a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_12_gram43_run32 :=
  run_from_eq row12271Orientation.signs 32 24 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b061b0b98060b9b19390b191b090b691a4b193b183a18360529031817075b8a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3 box12271_12_gram43_run0_eq (box12271_12_gram43_run32_eq)

def box12271_12_gram43 : Tree 12 := .close 56 0x91535172516293a1657172617251a94191b061b051b021b0b25061b993b891a4a194a9b3b1939062506293b092b091b061b0b98060b9b19390b191b090b691a4b193b183a18360529031817075b8a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_12_gram43_checked : box12271_12_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram43_run (by decide +kernel)

def box12271_12_gram41 : Tree 12 := .split 3 0x512050b8b130 3 11 (-151087571574627) box12271_12_gram42 box12271_12_gram43
private theorem box12271_12_gram41_checked : box12271_12_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram41_run box12271_12_gram41_left_eq box12271_12_gram41_right_eq box12271_12_gram42_checked box12271_12_gram43_checked

def box12271_12_gram33 : Tree 12 := .split 4 0x7083875353b887b3 0 11 (42566794663112) box12271_12_gram34 box12271_12_gram41
private theorem box12271_12_gram33_checked : box12271_12_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram33_run box12271_12_gram33_left_eq box12271_12_gram33_right_eq box12271_12_gram34_checked box12271_12_gram41_checked

def box12271_12_gram29 : Tree 12 := .split 0 0x0 3 11 (-170255231025965) box12271_12_gram30 box12271_12_gram33
private theorem box12271_12_gram29_checked : box12271_12_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram29_run box12271_12_gram29_left_eq box12271_12_gram29_right_eq box12271_12_gram30_checked box12271_12_gram33_checked

private def box12271_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram28_right.bind (run row12271Orientation.signs 31 0xb28582a3a280b230a230321082b5b285a2b0b2302130321032b882b5b285a0b32130b210321032a8a3b7a2b582b5a2b021b0b310b210a0b321b0b130b120))).map Grid.toRows)
private def box12271_12_gram44_run0 : Option (Grid 12) := box12271_12_gram44_run0Rows.map Grid.ofRows
private theorem box12271_12_gram44_run0_eq : (box12271_12_gram28_right.bind (run row12271Orientation.signs 31 0xb28582a3a280b230a230321082b5b285a2b0b2302130321032b882b5b285a0b32130b210321032a8a3b7a2b582b5a2b021b0b310b210a0b321b0b130b120)) = box12271_12_gram44_run0 := by decide +kernel

private theorem box12271_12_gram44_run : box12271_12_gram28_right.bind (run row12271Orientation.signs 31 0xb28582a3a280b230a230321082b5b285a2b0b2302130321032b882b5b285a0b32130b210321032a8a3b7a2b582b5a2b021b0b310b210a0b321b0b130b120) = box12271_12_gram44_run0 :=
  box12271_12_gram44_run0_eq

def box12271_12_gram44 : Tree 12 := .close 31 0xb28582a3a280b230a230321082b5b285a2b0b2302130321032b882b5b285a0b32130b210321032a8a3b7a2b582b5a2b021b0b310b210a0b321b0b130b120
private theorem box12271_12_gram44_checked : box12271_12_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram44_run (by decide +kernel)

def box12271_12_gram28 : Tree 12 := .split 2 0xa083a3b7 0 11 (66279462022506) box12271_12_gram29 box12271_12_gram44
private theorem box12271_12_gram28_checked : box12271_12_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram28_run box12271_12_gram28_left_eq box12271_12_gram28_right_eq box12271_12_gram29_checked box12271_12_gram44_checked

private def box12271_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7))).map Grid.toRows)
private def box12271_12_gram45_run0 : Option (Grid 12) := box12271_12_gram45_run0Rows.map Grid.ofRows
private theorem box12271_12_gram45_run0_eq : (box12271_12_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7)) = box12271_12_gram45_run0 := by decide +kernel

private theorem box12271_12_gram45_run : box12271_12_gram27_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7) = box12271_12_gram45_run0 :=
  box12271_12_gram45_run0_eq

private def box12271_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram45_run0 0 0 0 11 (66288232959949) false).map Grid.toRows)
private def box12271_12_gram45_left : Option (Grid 12) := box12271_12_gram45_leftRows.map Grid.ofRows
private theorem box12271_12_gram45_left_eq : splitChild? row12271Orientation.signs box12271_12_gram45_run0 0 0 0 11 (66288232959949) false = box12271_12_gram45_left := by decide +kernel

private def box12271_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram45_run0 0 0 0 11 (66288232959949) true).map Grid.toRows)
private def box12271_12_gram45_right : Option (Grid 12) := box12271_12_gram45_rightRows.map Grid.ofRows
private theorem box12271_12_gram45_right_eq : splitChild? row12271Orientation.signs box12271_12_gram45_run0 0 0 0 11 (66288232959949) true = box12271_12_gram45_right := by decide +kernel

private theorem box12271_12_gram46_run : box12271_12_gram45_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram45_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram45_left

private def box12271_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram45_left 0 0 3 11 (-96122825620634) false).map Grid.toRows)
private def box12271_12_gram46_left : Option (Grid 12) := box12271_12_gram46_leftRows.map Grid.ofRows
private theorem box12271_12_gram46_left_eq : splitChild? row12271Orientation.signs box12271_12_gram45_left 0 0 3 11 (-96122825620634) false = box12271_12_gram46_left := by decide +kernel

private def box12271_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram45_left 0 0 3 11 (-96122825620634) true).map Grid.toRows)
private def box12271_12_gram46_right : Option (Grid 12) := box12271_12_gram46_rightRows.map Grid.ofRows
private theorem box12271_12_gram46_right_eq : splitChild? row12271Orientation.signs box12271_12_gram45_left 0 0 3 11 (-96122825620634) true = box12271_12_gram46_right := by decide +kernel

private def box12271_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram46_left.bind (run row12271Orientation.signs 4 0x65a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_12_gram47_run0 : Option (Grid 12) := box12271_12_gram47_run0Rows.map Grid.ofRows
private theorem box12271_12_gram47_run0_eq : (box12271_12_gram46_left.bind (run row12271Orientation.signs 4 0x65a787b3a6b3a5b3)) = box12271_12_gram47_run0 := by decide +kernel

private theorem box12271_12_gram47_run : box12271_12_gram46_left.bind (run row12271Orientation.signs 4 0x65a787b3a6b3a5b3) = box12271_12_gram47_run0 :=
  box12271_12_gram47_run0_eq

private def box12271_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram47_run0 0 0 0 11 (42571180131834) false).map Grid.toRows)
private def box12271_12_gram47_left : Option (Grid 12) := box12271_12_gram47_leftRows.map Grid.ofRows
private theorem box12271_12_gram47_left_eq : splitChild? row12271Orientation.signs box12271_12_gram47_run0 0 0 0 11 (42571180131834) false = box12271_12_gram47_left := by decide +kernel

private def box12271_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram47_run0 0 0 0 11 (42571180131834) true).map Grid.toRows)
private def box12271_12_gram47_right : Option (Grid 12) := box12271_12_gram47_rightRows.map Grid.ofRows
private theorem box12271_12_gram47_right_eq : splitChild? row12271Orientation.signs box12271_12_gram47_run0 0 0 0 11 (42571180131834) true = box12271_12_gram47_right := by decide +kernel

private def box12271_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram47_left.bind (run row12271Orientation.signs 6 0x60b3607363b0605270b850b8))).map Grid.toRows)
private def box12271_12_gram48_run0 : Option (Grid 12) := box12271_12_gram48_run0Rows.map Grid.ofRows
private theorem box12271_12_gram48_run0_eq : (box12271_12_gram47_left.bind (run row12271Orientation.signs 6 0x60b3607363b0605270b850b8)) = box12271_12_gram48_run0 := by decide +kernel

private theorem box12271_12_gram48_run : box12271_12_gram47_left.bind (run row12271Orientation.signs 6 0x60b3607363b0605270b850b8) = box12271_12_gram48_run0 :=
  box12271_12_gram48_run0_eq

def box12271_12_gram48 : Tree 12 := .close 6 0x60b3607363b0605270b850b8
private theorem box12271_12_gram48_checked : box12271_12_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram48_run (by decide +kernel)

private def box12271_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram47_right.bind (run row12271Orientation.signs 3 0x605250b8b120))).map Grid.toRows)
private def box12271_12_gram49_run0 : Option (Grid 12) := box12271_12_gram49_run0Rows.map Grid.ofRows
private theorem box12271_12_gram49_run0_eq : (box12271_12_gram47_right.bind (run row12271Orientation.signs 3 0x605250b8b120)) = box12271_12_gram49_run0 := by decide +kernel

private theorem box12271_12_gram49_run : box12271_12_gram47_right.bind (run row12271Orientation.signs 3 0x605250b8b120) = box12271_12_gram49_run0 :=
  box12271_12_gram49_run0_eq

private def box12271_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram49_run0 0 0 3 11 (-114021368871962) false).map Grid.toRows)
private def box12271_12_gram49_left : Option (Grid 12) := box12271_12_gram49_leftRows.map Grid.ofRows
private theorem box12271_12_gram49_left_eq : splitChild? row12271Orientation.signs box12271_12_gram49_run0 0 0 3 11 (-114021368871962) false = box12271_12_gram49_left := by decide +kernel

private def box12271_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram49_run0 0 0 3 11 (-114021368871962) true).map Grid.toRows)
private def box12271_12_gram49_right : Option (Grid 12) := box12271_12_gram49_rightRows.map Grid.ofRows
private theorem box12271_12_gram49_right_eq : splitChild? row12271Orientation.signs box12271_12_gram49_run0 0 0 3 11 (-114021368871962) true = box12271_12_gram49_right := by decide +kernel

private def box12271_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram49_left.bind (run row12271Orientation.signs 20 0xa194a183816391b061b0b130613090b6b1936052903165a791a4a9b3a5b3a17375b853b8a3b787b3))).map Grid.toRows)
private def box12271_12_gram50_run0 : Option (Grid 12) := box12271_12_gram50_run0Rows.map Grid.ofRows
private theorem box12271_12_gram50_run0_eq : (box12271_12_gram49_left.bind (run row12271Orientation.signs 20 0xa194a183816391b061b0b130613090b6b1936052903165a791a4a9b3a5b3a17375b853b8a3b787b3)) = box12271_12_gram50_run0 := by decide +kernel

private theorem box12271_12_gram50_run : box12271_12_gram49_left.bind (run row12271Orientation.signs 20 0xa194a183816391b061b0b130613090b6b1936052903165a791a4a9b3a5b3a17375b853b8a3b787b3) = box12271_12_gram50_run0 :=
  box12271_12_gram50_run0_eq

def box12271_12_gram50 : Tree 12 := .close 20 0xa194a183816391b061b0b130613090b6b1936052903165a791a4a9b3a5b3a17375b853b8a3b787b3
private theorem box12271_12_gram50_checked : box12271_12_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram50_run (by decide +kernel)

private def box12271_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram49_right.bind (run row12271Orientation.signs 7 0x60b3607363b070b863b787b380b3))).map Grid.toRows)
private def box12271_12_gram51_run0 : Option (Grid 12) := box12271_12_gram51_run0Rows.map Grid.ofRows
private theorem box12271_12_gram51_run0_eq : (box12271_12_gram49_right.bind (run row12271Orientation.signs 7 0x60b3607363b070b863b787b380b3)) = box12271_12_gram51_run0 := by decide +kernel

private theorem box12271_12_gram51_run : box12271_12_gram49_right.bind (run row12271Orientation.signs 7 0x60b3607363b070b863b787b380b3) = box12271_12_gram51_run0 :=
  box12271_12_gram51_run0_eq

def box12271_12_gram51 : Tree 12 := .close 7 0x60b3607363b070b863b787b380b3
private theorem box12271_12_gram51_checked : box12271_12_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram51_run (by decide +kernel)

def box12271_12_gram49 : Tree 12 := .split 3 0x605250b8b120 3 11 (-114021368871962) box12271_12_gram50 box12271_12_gram51
private theorem box12271_12_gram49_checked : box12271_12_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram49_run box12271_12_gram49_left_eq box12271_12_gram49_right_eq box12271_12_gram50_checked box12271_12_gram51_checked

def box12271_12_gram47 : Tree 12 := .split 4 0x65a787b3a6b3a5b3 0 11 (42571180131834) box12271_12_gram48 box12271_12_gram49
private theorem box12271_12_gram47_checked : box12271_12_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram47_run box12271_12_gram47_left_eq box12271_12_gram47_right_eq box12271_12_gram48_checked box12271_12_gram49_checked

private def box12271_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram46_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_12_gram52_run0 : Option (Grid 12) := box12271_12_gram52_run0Rows.map Grid.ofRows
private theorem box12271_12_gram52_run0_eq : (box12271_12_gram46_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_12_gram52_run0 := by decide +kernel

private theorem box12271_12_gram52_run : box12271_12_gram46_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_12_gram52_run0 :=
  box12271_12_gram52_run0_eq

def box12271_12_gram52 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_12_gram52_checked : box12271_12_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram52_run (by decide +kernel)

def box12271_12_gram46 : Tree 12 := .split 0 0x0 3 11 (-96122825620634) box12271_12_gram47 box12271_12_gram52
private theorem box12271_12_gram46_checked : box12271_12_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram46_run box12271_12_gram46_left_eq box12271_12_gram46_right_eq box12271_12_gram47_checked box12271_12_gram52_checked

private def box12271_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram45_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_12_gram53_run0 : Option (Grid 12) := box12271_12_gram53_run0Rows.map Grid.ofRows
private theorem box12271_12_gram53_run0_eq : (box12271_12_gram45_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_12_gram53_run0 := by decide +kernel

private theorem box12271_12_gram53_run : box12271_12_gram45_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_12_gram53_run0 :=
  box12271_12_gram53_run0_eq

private def box12271_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram53_run0 0 0 3 11 (-96122825620634) false).map Grid.toRows)
private def box12271_12_gram53_left : Option (Grid 12) := box12271_12_gram53_leftRows.map Grid.ofRows
private theorem box12271_12_gram53_left_eq : splitChild? row12271Orientation.signs box12271_12_gram53_run0 0 0 3 11 (-96122825620634) false = box12271_12_gram53_left := by decide +kernel

private def box12271_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram53_run0 0 0 3 11 (-96122825620634) true).map Grid.toRows)
private def box12271_12_gram53_right : Option (Grid 12) := box12271_12_gram53_rightRows.map Grid.ofRows
private theorem box12271_12_gram53_right_eq : splitChild? row12271Orientation.signs box12271_12_gram53_run0 0 0 3 11 (-96122825620634) true = box12271_12_gram53_right := by decide +kernel

private def box12271_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram53_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7))).map Grid.toRows)
private def box12271_12_gram54_run0 : Option (Grid 12) := box12271_12_gram54_run0Rows.map Grid.ofRows
private theorem box12271_12_gram54_run0_eq : (box12271_12_gram53_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7)) = box12271_12_gram54_run0 := by decide +kernel

private theorem box12271_12_gram54_run : box12271_12_gram53_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7) = box12271_12_gram54_run0 :=
  box12271_12_gram54_run0_eq

private def box12271_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram54_run0 0 0 0 11 (90005285788064) false).map Grid.toRows)
private def box12271_12_gram54_left : Option (Grid 12) := box12271_12_gram54_leftRows.map Grid.ofRows
private theorem box12271_12_gram54_left_eq : splitChild? row12271Orientation.signs box12271_12_gram54_run0 0 0 0 11 (90005285788064) false = box12271_12_gram54_left := by decide +kernel

private def box12271_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram54_run0 0 0 0 11 (90005285788064) true).map Grid.toRows)
private def box12271_12_gram54_right : Option (Grid 12) := box12271_12_gram54_rightRows.map Grid.ofRows
private theorem box12271_12_gram54_right_eq : splitChild? row12271Orientation.signs box12271_12_gram54_run0 0 0 0 11 (90005285788064) true = box12271_12_gram54_right := by decide +kernel

private def box12271_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram54_left.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_12_gram55_run0 : Option (Grid 12) := box12271_12_gram55_run0Rows.map Grid.ofRows
private theorem box12271_12_gram55_run0_eq : (box12271_12_gram54_left.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_12_gram55_run0 := by decide +kernel

private theorem box12271_12_gram55_run : box12271_12_gram54_left.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_12_gram55_run0 :=
  box12271_12_gram55_run0_eq

private def box12271_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram55_run0 0 0 3 11 (-114021368871962) false).map Grid.toRows)
private def box12271_12_gram55_left : Option (Grid 12) := box12271_12_gram55_leftRows.map Grid.ofRows
private theorem box12271_12_gram55_left_eq : splitChild? row12271Orientation.signs box12271_12_gram55_run0 0 0 3 11 (-114021368871962) false = box12271_12_gram55_left := by decide +kernel

private def box12271_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram55_run0 0 0 3 11 (-114021368871962) true).map Grid.toRows)
private def box12271_12_gram55_right : Option (Grid 12) := box12271_12_gram55_rightRows.map Grid.ofRows
private theorem box12271_12_gram55_right_eq : splitChild? row12271Orientation.signs box12271_12_gram55_run0 0 0 3 11 (-114021368871962) true = box12271_12_gram55_right := by decide +kernel

private def box12271_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram55_left.bind (run row12271Orientation.signs 20 0xb91090b691a4b183a183605290318170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130))).map Grid.toRows)
private def box12271_12_gram56_run0 : Option (Grid 12) := box12271_12_gram56_run0Rows.map Grid.ofRows
private theorem box12271_12_gram56_run0_eq : (box12271_12_gram55_left.bind (run row12271Orientation.signs 20 0xb91090b691a4b183a183605290318170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130)) = box12271_12_gram56_run0 := by decide +kernel

private theorem box12271_12_gram56_run : box12271_12_gram55_left.bind (run row12271Orientation.signs 20 0xb91090b691a4b183a183605290318170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130) = box12271_12_gram56_run0 :=
  box12271_12_gram56_run0_eq

def box12271_12_gram56 : Tree 12 := .close 20 0xb91090b691a4b183a183605290318170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130
private theorem box12271_12_gram56_checked : box12271_12_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram56_run (by decide +kernel)

private def box12271_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram55_right.bind (run row12271Orientation.signs 32 0x861061b960b961b790b691a4b1938193a1836052907190318170613065a791a4a9b3a8b3a18370636052817097b875b893b863b8a8b786b7a3b793b763b765a787b3a6b3a5b370b3))).map Grid.toRows)
private def box12271_12_gram57_run0 : Option (Grid 12) := box12271_12_gram57_run0Rows.map Grid.ofRows
private theorem box12271_12_gram57_run0_eq : (box12271_12_gram55_right.bind (run row12271Orientation.signs 32 0x861061b960b961b790b691a4b1938193a1836052907190318170613065a791a4a9b3a8b3a18370636052817097b875b893b863b8a8b786b7a3b793b763b765a787b3a6b3a5b370b3)) = box12271_12_gram57_run0 := by decide +kernel

private def box12271_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram57_run0.bind (run row12271Orientation.signs 4 0x861061b960b961b7))).map Grid.toRows)
private def box12271_12_gram57_run32 : Option (Grid 12) := box12271_12_gram57_run32Rows.map Grid.ofRows
private theorem box12271_12_gram57_run32_eq : (box12271_12_gram57_run0.bind (run row12271Orientation.signs 4 0x861061b960b961b7)) = box12271_12_gram57_run32 := by decide +kernel

private theorem box12271_12_gram57_run : box12271_12_gram55_right.bind (run row12271Orientation.signs 36 0x861061b960b961b790b691a4b1938193a1836052907190318170613065a791a4a9b3a8b3a18370636052817097b875b893b863b8a8b786b7a3b793b763b765a787b3a6b3a5b370b3) = box12271_12_gram57_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0x861061b960b961b790b691a4b1938193a1836052907190318170613065a791a4a9b3a8b3a18370636052817097b875b893b863b8a8b786b7a3b793b763b765a787b3a6b3a5b370b3 box12271_12_gram57_run0_eq (box12271_12_gram57_run32_eq)

def box12271_12_gram57 : Tree 12 := .close 36 0x861061b960b961b790b691a4b1938193a1836052907190318170613065a791a4a9b3a8b3a18370636052817097b875b893b863b8a8b786b7a3b793b763b765a787b3a6b3a5b370b3
private theorem box12271_12_gram57_checked : box12271_12_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram57_run (by decide +kernel)

def box12271_12_gram55 : Tree 12 := .split 3 0x512050b8b130 3 11 (-114021368871962) box12271_12_gram56 box12271_12_gram57
private theorem box12271_12_gram55_checked : box12271_12_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram55_run box12271_12_gram55_left_eq box12271_12_gram55_right_eq box12271_12_gram56_checked box12271_12_gram57_checked

private def box12271_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram54_right.bind (run row12271Orientation.signs 32 0x21b9b1a792b691a4a194b253a15392b191b051b02130b120321032b882b5b28590312130321032a8a2b582b591a4a153a2b051b021b0b21090b850b851b3a0b3b130b120))).map Grid.toRows)
private def box12271_12_gram58_run0 : Option (Grid 12) := box12271_12_gram58_run0Rows.map Grid.ofRows
private theorem box12271_12_gram58_run0_eq : (box12271_12_gram54_right.bind (run row12271Orientation.signs 32 0x21b9b1a792b691a4a194b253a15392b191b051b02130b120321032b882b5b28590312130321032a8a2b582b591a4a153a2b051b021b0b21090b850b851b3a0b3b130b120)) = box12271_12_gram58_run0 := by decide +kernel

private def box12271_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram58_run0.bind (run row12271Orientation.signs 2 0x21b9b1a7))).map Grid.toRows)
private def box12271_12_gram58_run32 : Option (Grid 12) := box12271_12_gram58_run32Rows.map Grid.ofRows
private theorem box12271_12_gram58_run32_eq : (box12271_12_gram58_run0.bind (run row12271Orientation.signs 2 0x21b9b1a7)) = box12271_12_gram58_run32 := by decide +kernel

private theorem box12271_12_gram58_run : box12271_12_gram54_right.bind (run row12271Orientation.signs 34 0x21b9b1a792b691a4a194b253a15392b191b051b02130b120321032b882b5b28590312130321032a8a2b582b591a4a153a2b051b021b0b21090b850b851b3a0b3b130b120) = box12271_12_gram58_run32 :=
  run_from_eq row12271Orientation.signs 32 2 0x21b9b1a792b691a4a194b253a15392b191b051b02130b120321032b882b5b28590312130321032a8a2b582b591a4a153a2b051b021b0b21090b850b851b3a0b3b130b120 box12271_12_gram58_run0_eq (box12271_12_gram58_run32_eq)

def box12271_12_gram58 : Tree 12 := .close 34 0x21b9b1a792b691a4a194b253a15392b191b051b02130b120321032b882b5b28590312130321032a8a2b582b591a4a153a2b051b021b0b21090b850b851b3a0b3b130b120
private theorem box12271_12_gram58_checked : box12271_12_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram58_run (by decide +kernel)

def box12271_12_gram54 : Tree 12 := .split 4 0xa9b3a5b353b8a3b7 0 11 (90005285788064) box12271_12_gram55 box12271_12_gram58
private theorem box12271_12_gram54_checked : box12271_12_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram54_run box12271_12_gram54_left_eq box12271_12_gram54_right_eq box12271_12_gram55_checked box12271_12_gram58_checked

private def box12271_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram53_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_12_gram59_run0 : Option (Grid 12) := box12271_12_gram59_run0Rows.map Grid.ofRows
private theorem box12271_12_gram59_run0_eq : (box12271_12_gram53_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_12_gram59_run0 := by decide +kernel

private theorem box12271_12_gram59_run : box12271_12_gram53_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_12_gram59_run0 :=
  box12271_12_gram59_run0_eq

def box12271_12_gram59 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_12_gram59_checked : box12271_12_gram59.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram59_run (by decide +kernel)

def box12271_12_gram53 : Tree 12 := .split 1 0xb120 3 11 (-96122825620634) box12271_12_gram54 box12271_12_gram59
private theorem box12271_12_gram53_checked : box12271_12_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram53_run box12271_12_gram53_left_eq box12271_12_gram53_right_eq box12271_12_gram54_checked box12271_12_gram59_checked

def box12271_12_gram45 : Tree 12 := .split 4 0x93b863b893b763b7 0 11 (66288232959949) box12271_12_gram46 box12271_12_gram53
private theorem box12271_12_gram45_checked : box12271_12_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram45_run box12271_12_gram45_left_eq box12271_12_gram45_right_eq box12271_12_gram46_checked box12271_12_gram53_checked

def box12271_12_gram27 : Tree 12 := .split 0 0x0 3 11 (-131919912123289) box12271_12_gram28 box12271_12_gram45
private theorem box12271_12_gram27_checked : box12271_12_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram27_run box12271_12_gram27_left_eq box12271_12_gram27_right_eq box12271_12_gram28_checked box12271_12_gram45_checked

private def box12271_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram26_right.bind (run row12271Orientation.signs 32 0x90737091903197309130931093b791a4a9b3a18390319130b31093b8a3b793b7b386b08691a4867390319170b120b31093b8a9b793b763b7b086b285a183978086708170b31070b990b860b890b6b08682b5867387b0b280b120))).map Grid.toRows)
private def box12271_12_gram60_run0 : Option (Grid 12) := box12271_12_gram60_run0Rows.map Grid.ofRows
private theorem box12271_12_gram60_run0_eq : (box12271_12_gram26_right.bind (run row12271Orientation.signs 32 0x90737091903197309130931093b791a4a9b3a18390319130b31093b8a3b793b7b386b08691a4867390319170b120b31093b8a9b793b763b7b086b285a183978086708170b31070b990b860b890b6b08682b5867387b0b280b120)) = box12271_12_gram60_run0 := by decide +kernel

private def box12271_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram60_run0.bind (run row12271Orientation.signs 13 0x90737091903197309130931093b791a4a9b3a18390319130b310))).map Grid.toRows)
private def box12271_12_gram60_run32 : Option (Grid 12) := box12271_12_gram60_run32Rows.map Grid.ofRows
private theorem box12271_12_gram60_run32_eq : (box12271_12_gram60_run0.bind (run row12271Orientation.signs 13 0x90737091903197309130931093b791a4a9b3a18390319130b310)) = box12271_12_gram60_run32 := by decide +kernel

private theorem box12271_12_gram60_run : box12271_12_gram26_right.bind (run row12271Orientation.signs 45 0x90737091903197309130931093b791a4a9b3a18390319130b31093b8a3b793b7b386b08691a4867390319170b120b31093b8a9b793b763b7b086b285a183978086708170b31070b990b860b890b6b08682b5867387b0b280b120) = box12271_12_gram60_run32 :=
  run_from_eq row12271Orientation.signs 32 13 0x90737091903197309130931093b791a4a9b3a18390319130b31093b8a3b793b7b386b08691a4867390319170b120b31093b8a9b793b763b7b086b285a183978086708170b31070b990b860b890b6b08682b5867387b0b280b120 box12271_12_gram60_run0_eq (box12271_12_gram60_run32_eq)

def box12271_12_gram60 : Tree 12 := .close 45 0x90737091903197309130931093b791a4a9b3a18390319130b31093b8a3b793b7b386b08691a4867390319170b120b31093b8a9b793b763b7b086b285a183978086708170b31070b990b860b890b6b08682b5867387b0b280b120
private theorem box12271_12_gram60_checked : box12271_12_gram60.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram60_run (by decide +kernel)

def box12271_12_gram26 : Tree 12 := .split 1 0x90b8 0 11 (113722338616179) box12271_12_gram27 box12271_12_gram60
theorem box12271_12_gram26_checked : box12271_12_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram26_run box12271_12_gram26_left_eq box12271_12_gram26_right_eq box12271_12_gram27_checked box12271_12_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
