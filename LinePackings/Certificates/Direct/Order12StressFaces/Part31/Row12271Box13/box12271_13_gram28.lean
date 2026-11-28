module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.Bounds

/-! # Gram checks for row 12271 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_13_gram28_run0 : Option (Grid 12) := box12271_13_gram28_run0Rows.map Grid.ofRows
private theorem box12271_13_gram28_run0_eq : (box12271_13_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_13_gram28_run0 := by decide +kernel

private theorem box12271_13_gram28_run : box12271_13_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_13_gram28_run0 :=
  box12271_13_gram28_run0_eq

private def box12271_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram28_run0 0 0 0 11 (114328456176101) false).map Grid.toRows)
private def box12271_13_gram28_left : Option (Grid 12) := box12271_13_gram28_leftRows.map Grid.ofRows
private theorem box12271_13_gram28_left_eq : splitChild? row12271Orientation.signs box12271_13_gram28_run0 0 0 0 11 (114328456176101) false = box12271_13_gram28_left := by decide +kernel

private def box12271_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram28_run0 0 0 0 11 (114328456176101) true).map Grid.toRows)
private def box12271_13_gram28_right : Option (Grid 12) := box12271_13_gram28_rightRows.map Grid.ofRows
private theorem box12271_13_gram28_right_eq : splitChild? row12271Orientation.signs box12271_13_gram28_run0 0 0 0 11 (114328456176101) true = box12271_13_gram28_right := by decide +kernel

private theorem box12271_13_gram29_run : box12271_13_gram28_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram28_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram28_left

private def box12271_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram28_left 0 0 3 11 (-132560542895747) false).map Grid.toRows)
private def box12271_13_gram29_left : Option (Grid 12) := box12271_13_gram29_leftRows.map Grid.ofRows
private theorem box12271_13_gram29_left_eq : splitChild? row12271Orientation.signs box12271_13_gram28_left 0 0 3 11 (-132560542895747) false = box12271_13_gram29_left := by decide +kernel

private def box12271_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram28_left 0 0 3 11 (-132560542895747) true).map Grid.toRows)
private def box12271_13_gram29_right : Option (Grid 12) := box12271_13_gram29_rightRows.map Grid.ofRows
private theorem box12271_13_gram29_right_eq : splitChild? row12271Orientation.signs box12271_13_gram28_left 0 0 3 11 (-132560542895747) true = box12271_13_gram29_right := by decide +kernel

private def box12271_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram29_left.bind (run row12271Orientation.signs 2 0xa083a3b7))).map Grid.toRows)
private def box12271_13_gram30_run0 : Option (Grid 12) := box12271_13_gram30_run0Rows.map Grid.ofRows
private theorem box12271_13_gram30_run0_eq : (box12271_13_gram29_left.bind (run row12271Orientation.signs 2 0xa083a3b7)) = box12271_13_gram30_run0 := by decide +kernel

private theorem box12271_13_gram30_run : box12271_13_gram29_left.bind (run row12271Orientation.signs 2 0xa083a3b7) = box12271_13_gram30_run0 :=
  box12271_13_gram30_run0_eq

private def box12271_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram30_run0 0 0 0 11 (66067681249031) false).map Grid.toRows)
private def box12271_13_gram30_left : Option (Grid 12) := box12271_13_gram30_leftRows.map Grid.ofRows
private theorem box12271_13_gram30_left_eq : splitChild? row12271Orientation.signs box12271_13_gram30_run0 0 0 0 11 (66067681249031) false = box12271_13_gram30_left := by decide +kernel

private def box12271_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram30_run0 0 0 0 11 (66067681249031) true).map Grid.toRows)
private def box12271_13_gram30_right : Option (Grid 12) := box12271_13_gram30_rightRows.map Grid.ofRows
private theorem box12271_13_gram30_right_eq : splitChild? row12271Orientation.signs box12271_13_gram30_run0 0 0 0 11 (66067681249031) true = box12271_13_gram30_right := by decide +kernel

private theorem box12271_13_gram31_run : box12271_13_gram30_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram30_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram30_left

private def box12271_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram30_left 0 0 3 11 (-170760264365660) false).map Grid.toRows)
private def box12271_13_gram31_left : Option (Grid 12) := box12271_13_gram31_leftRows.map Grid.ofRows
private theorem box12271_13_gram31_left_eq : splitChild? row12271Orientation.signs box12271_13_gram30_left 0 0 3 11 (-170760264365660) false = box12271_13_gram31_left := by decide +kernel

private def box12271_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram30_left 0 0 3 11 (-170760264365660) true).map Grid.toRows)
private def box12271_13_gram31_right : Option (Grid 12) := box12271_13_gram31_rightRows.map Grid.ofRows
private theorem box12271_13_gram31_right_eq : splitChild? row12271Orientation.signs box12271_13_gram30_left 0 0 3 11 (-170760264365660) true = box12271_13_gram31_right := by decide +kernel

private theorem box12271_13_gram32_run : box12271_13_gram31_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram31_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram31_left

private def box12271_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram31_left 0 0 3 11 (-189297496249676) false).map Grid.toRows)
private def box12271_13_gram32_left : Option (Grid 12) := box12271_13_gram32_leftRows.map Grid.ofRows
private theorem box12271_13_gram32_left_eq : splitChild? row12271Orientation.signs box12271_13_gram31_left 0 0 3 11 (-189297496249676) false = box12271_13_gram32_left := by decide +kernel

private def box12271_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram31_left 0 0 3 11 (-189297496249676) true).map Grid.toRows)
private def box12271_13_gram32_right : Option (Grid 12) := box12271_13_gram32_rightRows.map Grid.ofRows
private theorem box12271_13_gram32_right_eq : splitChild? row12271Orientation.signs box12271_13_gram31_left 0 0 3 11 (-189297496249676) true = box12271_13_gram32_right := by decide +kernel

private def box12271_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram32_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_13_gram33_run0 : Option (Grid 12) := box12271_13_gram33_run0Rows.map Grid.ofRows
private theorem box12271_13_gram33_run0_eq : (box12271_13_gram32_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_13_gram33_run0 := by decide +kernel

private theorem box12271_13_gram33_run : box12271_13_gram32_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_13_gram33_run0 :=
  box12271_13_gram33_run0_eq

def box12271_13_gram33 : Tree 12 := .close 1 0xb130
private theorem box12271_13_gram33_checked : box12271_13_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram33_run (by decide +kernel)

private def box12271_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram32_right.bind (run row12271Orientation.signs 32 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a490a4a183a083507340a1b25151b021b0b4a0b130512075b890b850b8a8b7a1b4b1a4a0b3a983a183b083a08370838073875340318170b13053b8a3b787b370b3))).map Grid.toRows)
private def box12271_13_gram34_run0 : Option (Grid 12) := box12271_13_gram34_run0Rows.map Grid.ofRows
private theorem box12271_13_gram34_run0_eq : (box12271_13_gram32_right.bind (run row12271Orientation.signs 32 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a490a4a183a083507340a1b25151b021b0b4a0b130512075b890b850b8a8b7a1b4b1a4a0b3a983a183b083a08370838073875340318170b13053b8a3b787b370b3)) = box12271_13_gram34_run0 := by decide +kernel

private def box12271_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram34_run0.bind (run row12271Orientation.signs 25 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a4))).map Grid.toRows)
private def box12271_13_gram34_run32 : Option (Grid 12) := box12271_13_gram34_run32Rows.map Grid.ofRows
private theorem box12271_13_gram34_run32_eq : (box12271_13_gram34_run0.bind (run row12271Orientation.signs 25 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a4)) = box12271_13_gram34_run32 := by decide +kernel

private theorem box12271_13_gram34_run : box12271_13_gram32_right.bind (run row12271Orientation.signs 57 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a490a4a183a083507340a1b25151b021b0b4a0b130512075b890b850b8a8b7a1b4b1a4a0b3a983a183b083a08370838073875340318170b13053b8a3b787b370b3) = box12271_13_gram34_run32 :=
  run_from_eq row12271Orientation.signs 32 25 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a490a4a183a083507340a1b25151b021b0b4a0b130512075b890b850b8a8b7a1b4b1a4a0b3a983a183b083a08370838073875340318170b13053b8a3b787b370b3 box12271_13_gram34_run0_eq (box12271_13_gram34_run32_eq)

def box12271_13_gram34 : Tree 12 := .close 57 0xa09440b390a140a1a941a9b091b0b490a1b790b6a1b4715360b290b140a1b251904191b051b021b0b4a040baa1b4b1a491a490a4a183a083507340a1b25151b021b0b4a0b130512075b890b850b8a8b7a1b4b1a4a0b3a983a183b083a08370838073875340318170b13053b8a3b787b370b3
private theorem box12271_13_gram34_checked : box12271_13_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram34_run (by decide +kernel)

def box12271_13_gram32 : Tree 12 := .split 0 0x0 3 11 (-189297496249676) box12271_13_gram33 box12271_13_gram34
private theorem box12271_13_gram32_checked : box12271_13_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram32_run box12271_13_gram32_left_eq box12271_13_gram32_right_eq box12271_13_gram33_checked box12271_13_gram34_checked

private def box12271_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram31_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3))).map Grid.toRows)
private def box12271_13_gram35_run0 : Option (Grid 12) := box12271_13_gram35_run0Rows.map Grid.ofRows
private theorem box12271_13_gram35_run0_eq : (box12271_13_gram31_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3)) = box12271_13_gram35_run0 := by decide +kernel

private theorem box12271_13_gram35_run : box12271_13_gram31_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3) = box12271_13_gram35_run0 :=
  box12271_13_gram35_run0_eq

private def box12271_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram35_run0 0 0 0 11 (42882303882830) false).map Grid.toRows)
private def box12271_13_gram35_left : Option (Grid 12) := box12271_13_gram35_leftRows.map Grid.ofRows
private theorem box12271_13_gram35_left_eq : splitChild? row12271Orientation.signs box12271_13_gram35_run0 0 0 0 11 (42882303882830) false = box12271_13_gram35_left := by decide +kernel

private def box12271_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram35_run0 0 0 0 11 (42882303882830) true).map Grid.toRows)
private def box12271_13_gram35_right : Option (Grid 12) := box12271_13_gram35_rightRows.map Grid.ofRows
private theorem box12271_13_gram35_right_eq : splitChild? row12271Orientation.signs box12271_13_gram35_run0 0 0 0 11 (42882303882830) true = box12271_13_gram35_right := by decide +kernel

private def box12271_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram35_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130))).map Grid.toRows)
private def box12271_13_gram36_run0 : Option (Grid 12) := box12271_13_gram36_run0Rows.map Grid.ofRows
private theorem box12271_13_gram36_run0_eq : (box12271_13_gram35_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130)) = box12271_13_gram36_run0 := by decide +kernel

private theorem box12271_13_gram36_run : box12271_13_gram35_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130) = box12271_13_gram36_run0 :=
  box12271_13_gram36_run0_eq

private def box12271_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram36_run0 0 0 3 11 (-151660403630704) false).map Grid.toRows)
private def box12271_13_gram36_left : Option (Grid 12) := box12271_13_gram36_leftRows.map Grid.ofRows
private theorem box12271_13_gram36_left_eq : splitChild? row12271Orientation.signs box12271_13_gram36_run0 0 0 3 11 (-151660403630704) false = box12271_13_gram36_left := by decide +kernel

private def box12271_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram36_run0 0 0 3 11 (-151660403630704) true).map Grid.toRows)
private def box12271_13_gram36_right : Option (Grid 12) := box12271_13_gram36_rightRows.map Grid.ofRows
private theorem box12271_13_gram36_right_eq : splitChild? row12271Orientation.signs box12271_13_gram36_run0 0 0 3 11 (-151660403630704) true = box12271_13_gram36_right := by decide +kernel

private def box12271_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram36_left.bind (run row12271Orientation.signs 25 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130))).map Grid.toRows)
private def box12271_13_gram37_run0 : Option (Grid 12) := box12271_13_gram37_run0Rows.map Grid.ofRows
private theorem box12271_13_gram37_run0_eq : (box12271_13_gram36_left.bind (run row12271Orientation.signs 25 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130)) = box12271_13_gram37_run0 := by decide +kernel

private theorem box12271_13_gram37_run : box12271_13_gram36_left.bind (run row12271Orientation.signs 25 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130) = box12271_13_gram37_run0 :=
  box12271_13_gram37_run0_eq

private def box12271_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram37_run0 0 0 0 11 (31289615199730) false).map Grid.toRows)
private def box12271_13_gram37_left : Option (Grid 12) := box12271_13_gram37_leftRows.map Grid.ofRows
private theorem box12271_13_gram37_left_eq : splitChild? row12271Orientation.signs box12271_13_gram37_run0 0 0 0 11 (31289615199730) false = box12271_13_gram37_left := by decide +kernel

private def box12271_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram37_run0 0 0 0 11 (31289615199730) true).map Grid.toRows)
private def box12271_13_gram37_right : Option (Grid 12) := box12271_13_gram37_rightRows.map Grid.ofRows
private theorem box12271_13_gram37_right_eq : splitChild? row12271Orientation.signs box12271_13_gram37_run0 0 0 0 11 (31289615199730) true = box12271_13_gram37_right := by decide +kernel

private def box12271_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram37_left.bind (run row12271Orientation.signs 32 0x21b992b6b196b28591a482a3a253a9b0a2b091b061b021b06120321090b682b590b260b2605292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130))).map Grid.toRows)
private def box12271_13_gram38_run0 : Option (Grid 12) := box12271_13_gram38_run0Rows.map Grid.ofRows
private theorem box12271_13_gram38_run0_eq : (box12271_13_gram37_left.bind (run row12271Orientation.signs 32 0x21b992b6b196b28591a482a3a253a9b0a2b091b061b021b06120321090b682b590b260b2605292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130)) = box12271_13_gram38_run0 := by decide +kernel

private def box12271_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram38_run0.bind (run row12271Orientation.signs 1 0x21b9))).map Grid.toRows)
private def box12271_13_gram38_run32 : Option (Grid 12) := box12271_13_gram38_run32Rows.map Grid.ofRows
private theorem box12271_13_gram38_run32_eq : (box12271_13_gram38_run0.bind (run row12271Orientation.signs 1 0x21b9)) = box12271_13_gram38_run32 := by decide +kernel

private theorem box12271_13_gram38_run : box12271_13_gram37_left.bind (run row12271Orientation.signs 33 0x21b992b6b196b28591a482a3a253a9b0a2b091b061b021b06120321090b682b590b260b2605292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130) = box12271_13_gram38_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x21b992b6b196b28591a482a3a253a9b0a2b091b061b021b06120321090b682b590b260b2605292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130 box12271_13_gram38_run0_eq (box12271_13_gram38_run32_eq)

def box12271_13_gram38 : Tree 12 := .close 33 0x21b992b6b196b28591a482a3a253a9b0a2b091b061b021b06120321090b682b590b260b2605292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b250b130
private theorem box12271_13_gram38_checked : box12271_13_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram38_run (by decide +kernel)

private def box12271_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram37_right.bind (run row12271Orientation.signs 32 0xb162b1525132b261b25161b021b0b120321061b9b28582a391b260b2513292b1b251a251a2b032b051b021b05120a210321050b861b782b5a1b4b1a491a4a0b3a18350b2b25181b051b021b0b250b130))).map Grid.toRows)
private def box12271_13_gram39_run0 : Option (Grid 12) := box12271_13_gram39_run0Rows.map Grid.ofRows
private theorem box12271_13_gram39_run0_eq : (box12271_13_gram37_right.bind (run row12271Orientation.signs 32 0xb162b1525132b261b25161b021b0b120321061b9b28582a391b260b2513292b1b251a251a2b032b051b021b05120a210321050b861b782b5a1b4b1a491a4a0b3a18350b2b25181b051b021b0b250b130)) = box12271_13_gram39_run0 := by decide +kernel

private def box12271_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram39_run0.bind (run row12271Orientation.signs 8 0xb162b1525132b261b25161b021b0b120))).map Grid.toRows)
private def box12271_13_gram39_run32 : Option (Grid 12) := box12271_13_gram39_run32Rows.map Grid.ofRows
private theorem box12271_13_gram39_run32_eq : (box12271_13_gram39_run0.bind (run row12271Orientation.signs 8 0xb162b1525132b261b25161b021b0b120)) = box12271_13_gram39_run32 := by decide +kernel

private theorem box12271_13_gram39_run : box12271_13_gram37_right.bind (run row12271Orientation.signs 40 0xb162b1525132b261b25161b021b0b120321061b9b28582a391b260b2513292b1b251a251a2b032b051b021b05120a210321050b861b782b5a1b4b1a491a4a0b3a18350b2b25181b051b021b0b250b130) = box12271_13_gram39_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0xb162b1525132b261b25161b021b0b120321061b9b28582a391b260b2513292b1b251a251a2b032b051b021b05120a210321050b861b782b5a1b4b1a491a4a0b3a18350b2b25181b051b021b0b250b130 box12271_13_gram39_run0_eq (box12271_13_gram39_run32_eq)

def box12271_13_gram39 : Tree 12 := .close 40 0xb162b1525132b261b25161b021b0b120321061b9b28582a391b260b2513292b1b251a251a2b032b051b021b05120a210321050b861b782b5a1b4b1a491a4a0b3a18350b2b25181b051b021b0b250b130
private theorem box12271_13_gram39_checked : box12271_13_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram39_run (by decide +kernel)

def box12271_13_gram37 : Tree 12 := .split 25 0xb1a4a18381b0b1a4a18381b0b1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130 0 11 (31289615199730) box12271_13_gram38 box12271_13_gram39
private theorem box12271_13_gram37_checked : box12271_13_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram37_run box12271_13_gram37_left_eq box12271_13_gram37_right_eq box12271_13_gram38_checked box12271_13_gram39_checked

private def box12271_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram36_right.bind (run row12271Orientation.signs 28 0xa19490b1903191b0903191b090b6a08360529031a8b791a4a9b3a5b375b365b3b183a1838173875393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_13_gram40_run0 : Option (Grid 12) := box12271_13_gram40_run0Rows.map Grid.ofRows
private theorem box12271_13_gram40_run0_eq : (box12271_13_gram36_right.bind (run row12271Orientation.signs 28 0xa19490b1903191b0903191b090b6a08360529031a8b791a4a9b3a5b375b365b3b183a1838173875393b863b853b8a8b7a3b793b763b787b3)) = box12271_13_gram40_run0 := by decide +kernel

private theorem box12271_13_gram40_run : box12271_13_gram36_right.bind (run row12271Orientation.signs 28 0xa19490b1903191b0903191b090b6a08360529031a8b791a4a9b3a5b375b365b3b183a1838173875393b863b853b8a8b7a3b793b763b787b3) = box12271_13_gram40_run0 :=
  box12271_13_gram40_run0_eq

private def box12271_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram40_run0 0 0 0 11 (31289615199730) false).map Grid.toRows)
private def box12271_13_gram40_left : Option (Grid 12) := box12271_13_gram40_leftRows.map Grid.ofRows
private theorem box12271_13_gram40_left_eq : splitChild? row12271Orientation.signs box12271_13_gram40_run0 0 0 0 11 (31289615199730) false = box12271_13_gram40_left := by decide +kernel

private def box12271_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram40_run0 0 0 0 11 (31289615199730) true).map Grid.toRows)
private def box12271_13_gram40_right : Option (Grid 12) := box12271_13_gram40_rightRows.map Grid.ofRows
private theorem box12271_13_gram40_right_eq : splitChild? row12271Orientation.signs box12271_13_gram40_run0 0 0 0 11 (31289615199730) true = box12271_13_gram40_right := by decide +kernel

private def box12271_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram40_left.bind (run row12271Orientation.signs 12 0xb1a0b19090b691a4a194a0b3a183a0b190b191b081b0b130))).map Grid.toRows)
private def box12271_13_gram41_run0 : Option (Grid 12) := box12271_13_gram41_run0Rows.map Grid.ofRows
private theorem box12271_13_gram41_run0_eq : (box12271_13_gram40_left.bind (run row12271Orientation.signs 12 0xb1a0b19090b691a4a194a0b3a183a0b190b191b081b0b130)) = box12271_13_gram41_run0 := by decide +kernel

private theorem box12271_13_gram41_run : box12271_13_gram40_left.bind (run row12271Orientation.signs 12 0xb1a0b19090b691a4a194a0b3a183a0b190b191b081b0b130) = box12271_13_gram41_run0 :=
  box12271_13_gram41_run0_eq

def box12271_13_gram41 : Tree 12 := .close 12 0xb1a0b19090b691a4a194a0b3a183a0b190b191b081b0b130
private theorem box12271_13_gram41_checked : box12271_13_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram41_run (by decide +kernel)

private def box12271_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram40_right.bind (run row12271Orientation.signs 32 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4a194b183a18390b1a03191b081b091a4a194b193a15390b191b051b090b691a4b193a15350b2605290b151b0b250512050b891a4a0b3a15350b251b0b250b130))).map Grid.toRows)
private def box12271_13_gram42_run0 : Option (Grid 12) := box12271_13_gram42_run0Rows.map Grid.ofRows
private theorem box12271_13_gram42_run0_eq : (box12271_13_gram40_right.bind (run row12271Orientation.signs 32 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4a194b183a18390b1a03191b081b091a4a194b193a15390b191b051b090b691a4b193a15350b2605290b151b0b250512050b891a4a0b3a15350b251b0b250b130)) = box12271_13_gram42_run0 := by decide +kernel

private def box12271_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram42_run0.bind (run row12271Orientation.signs 16 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4))).map Grid.toRows)
private def box12271_13_gram42_run32 : Option (Grid 12) := box12271_13_gram42_run32Rows.map Grid.ofRows
private theorem box12271_13_gram42_run32_eq : (box12271_13_gram42_run0.bind (run row12271Orientation.signs 16 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4)) = box12271_13_gram42_run32 := by decide +kernel

private theorem box12271_13_gram42_run : box12271_13_gram40_right.bind (run row12271Orientation.signs 48 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4a194b183a18390b1a03191b081b091a4a194b193a15390b191b051b090b691a4b193a15350b2605290b151b0b250512050b891a4a0b3a15350b251b0b250b130) = box12271_13_gram42_run32 :=
  run_from_eq row12271Orientation.signs 32 16 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4a194b183a18390b1a03191b081b091a4a194b193a15390b191b051b090b691a4b193a15350b2605290b151b0b250512050b891a4a0b3a15350b251b0b250b130 box12271_13_gram42_run0_eq (box12271_13_gram42_run32_eq)

def box12271_13_gram42 : Tree 12 := .close 48 0x10b9b1a7b19691a4a194a183715390b1a93191b081b061b0b1a051a061b991a4a194b183a18390b1a03191b081b091a4a194b193a15390b191b051b090b691a4b193a15350b2605290b151b0b250512050b891a4a0b3a15350b251b0b250b130
private theorem box12271_13_gram42_checked : box12271_13_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram42_run (by decide +kernel)

def box12271_13_gram40 : Tree 12 := .split 28 0xa19490b1903191b0903191b090b6a08360529031a8b791a4a9b3a5b375b365b3b183a1838173875393b863b853b8a8b7a3b793b763b787b3 0 11 (31289615199730) box12271_13_gram41 box12271_13_gram42
private theorem box12271_13_gram40_checked : box12271_13_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram40_run box12271_13_gram40_left_eq box12271_13_gram40_right_eq box12271_13_gram41_checked box12271_13_gram42_checked

def box12271_13_gram36 : Tree 12 := .split 4 0x512050b850b2b130 3 11 (-151660403630704) box12271_13_gram37 box12271_13_gram40
private theorem box12271_13_gram36_checked : box12271_13_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram36_run box12271_13_gram36_left_eq box12271_13_gram36_right_eq box12271_13_gram37_checked box12271_13_gram40_checked

private def box12271_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram35_right.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_13_gram43_run0 : Option (Grid 12) := box12271_13_gram43_run0Rows.map Grid.ofRows
private theorem box12271_13_gram43_run0_eq : (box12271_13_gram35_right.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_13_gram43_run0 := by decide +kernel

private theorem box12271_13_gram43_run : box12271_13_gram35_right.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_13_gram43_run0 :=
  box12271_13_gram43_run0_eq

private def box12271_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram43_run0 0 0 3 11 (-151660403630704) false).map Grid.toRows)
private def box12271_13_gram43_left : Option (Grid 12) := box12271_13_gram43_leftRows.map Grid.ofRows
private theorem box12271_13_gram43_left_eq : splitChild? row12271Orientation.signs box12271_13_gram43_run0 0 0 3 11 (-151660403630704) false = box12271_13_gram43_left := by decide +kernel

private def box12271_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram43_run0 0 0 3 11 (-151660403630704) true).map Grid.toRows)
private def box12271_13_gram43_right : Option (Grid 12) := box12271_13_gram43_rightRows.map Grid.ofRows
private theorem box12271_13_gram43_right_eq : splitChild? row12271Orientation.signs box12271_13_gram43_run0 0 0 3 11 (-151660403630704) true = box12271_13_gram43_right := by decide +kernel

private def box12271_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram43_left.bind (run row12271Orientation.signs 32 0xb15351b2b1525132b2512130b210321032b882b5b1a4a183b25151b021b05120b21050b8a8b7b1a4a1838073875321b08170b21053b8a8b7a3b787b370b321b0b130))).map Grid.toRows)
private def box12271_13_gram44_run0 : Option (Grid 12) := box12271_13_gram44_run0Rows.map Grid.ofRows
private theorem box12271_13_gram44_run0_eq : (box12271_13_gram43_left.bind (run row12271Orientation.signs 32 0xb15351b2b1525132b2512130b210321032b882b5b1a4a183b25151b021b05120b21050b8a8b7b1a4a1838073875321b08170b21053b8a8b7a3b787b370b321b0b130)) = box12271_13_gram44_run0 := by decide +kernel

private def box12271_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram44_run0.bind (run row12271Orientation.signs 1 0xb153))).map Grid.toRows)
private def box12271_13_gram44_run32 : Option (Grid 12) := box12271_13_gram44_run32Rows.map Grid.ofRows
private theorem box12271_13_gram44_run32_eq : (box12271_13_gram44_run0.bind (run row12271Orientation.signs 1 0xb153)) = box12271_13_gram44_run32 := by decide +kernel

private theorem box12271_13_gram44_run : box12271_13_gram43_left.bind (run row12271Orientation.signs 33 0xb15351b2b1525132b2512130b210321032b882b5b1a4a183b25151b021b05120b21050b8a8b7b1a4a1838073875321b08170b21053b8a8b7a3b787b370b321b0b130) = box12271_13_gram44_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0xb15351b2b1525132b2512130b210321032b882b5b1a4a183b25151b021b05120b21050b8a8b7b1a4a1838073875321b08170b21053b8a8b7a3b787b370b321b0b130 box12271_13_gram44_run0_eq (box12271_13_gram44_run32_eq)

def box12271_13_gram44 : Tree 12 := .close 33 0xb15351b2b1525132b2512130b210321032b882b5b1a4a183b25151b021b05120b21050b8a8b7b1a4a1838073875321b08170b21053b8a8b7a3b787b370b321b0b130
private theorem box12271_13_gram44_checked : box12271_13_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram44_run (by decide +kernel)

private def box12271_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram43_right.bind (run row12271Orientation.signs 32 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062506293b092b091b061b0b98060b990b1903190b691a4b193a1836052817075b891a4a9b3a8b365b3a1837083817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_13_gram45_run0 : Option (Grid 12) := box12271_13_gram45_run0Rows.map Grid.ofRows
private theorem box12271_13_gram45_run0_eq : (box12271_13_gram43_right.bind (run row12271Orientation.signs 32 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062506293b092b091b061b0b98060b990b1903190b691a4b193a1836052817075b891a4a9b3a8b365b3a1837083817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_13_gram45_run0 := by decide +kernel

private def box12271_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram45_run0.bind (run row12271Orientation.signs 19 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062))).map Grid.toRows)
private def box12271_13_gram45_run32 : Option (Grid 12) := box12271_13_gram45_run32Rows.map Grid.ofRows
private theorem box12271_13_gram45_run32_eq : (box12271_13_gram45_run0.bind (run row12271Orientation.signs 19 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062)) = box12271_13_gram45_run32 := by decide +kernel

private theorem box12271_13_gram45_run : box12271_13_gram43_right.bind (run row12271Orientation.signs 51 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062506293b092b091b061b0b98060b990b1903190b691a4b193a1836052817075b891a4a9b3a8b365b3a1837083817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_13_gram45_run32 :=
  run_from_eq row12271Orientation.signs 32 19 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062506293b092b091b061b0b98060b990b1903190b691a4b193a1836052817075b891a4a9b3a8b365b3a1837083817093b863b853b8a8b7a3b793b763b787b370b3 box12271_13_gram45_run0_eq (box12271_13_gram45_run32_eq)

def box12271_13_gram45 : Tree 12 := .close 51 0xb61061b9b1a791a4a194a9b3b19371536052657191b061b051b061b993b891a4a9b3b1939062506293b092b091b061b0b98060b990b1903190b691a4b193a1836052817075b891a4a9b3a8b365b3a1837083817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_13_gram45_checked : box12271_13_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram45_run (by decide +kernel)

def box12271_13_gram43 : Tree 12 := .split 3 0x512050b8b130 3 11 (-151660403630704) box12271_13_gram44 box12271_13_gram45
private theorem box12271_13_gram43_checked : box12271_13_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram43_run box12271_13_gram43_left_eq box12271_13_gram43_right_eq box12271_13_gram44_checked box12271_13_gram45_checked

def box12271_13_gram35 : Tree 12 := .split 4 0x7083875353b887b3 0 11 (42882303882830) box12271_13_gram36 box12271_13_gram43
private theorem box12271_13_gram35_checked : box12271_13_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram35_run box12271_13_gram35_left_eq box12271_13_gram35_right_eq box12271_13_gram36_checked box12271_13_gram43_checked

def box12271_13_gram31 : Tree 12 := .split 0 0x0 3 11 (-170760264365660) box12271_13_gram32 box12271_13_gram35
private theorem box12271_13_gram31_checked : box12271_13_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram31_run box12271_13_gram31_left_eq box12271_13_gram31_right_eq box12271_13_gram32_checked box12271_13_gram35_checked

private def box12271_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram30_right.bind (run row12271Orientation.signs 32 0xb28582a3a280b230321082b5b285a2b02130b210a210321032b882b5b285a0b32130b21032a8a3b782b5a2b021b0b310b210a2103210a1b4a0b321b0b130b120))).map Grid.toRows)
private def box12271_13_gram46_run0 : Option (Grid 12) := box12271_13_gram46_run0Rows.map Grid.ofRows
private theorem box12271_13_gram46_run0_eq : (box12271_13_gram30_right.bind (run row12271Orientation.signs 32 0xb28582a3a280b230321082b5b285a2b02130b210a210321032b882b5b285a0b32130b21032a8a3b782b5a2b021b0b310b210a2103210a1b4a0b321b0b130b120)) = box12271_13_gram46_run0 := by decide +kernel

private theorem box12271_13_gram46_run : box12271_13_gram30_right.bind (run row12271Orientation.signs 32 0xb28582a3a280b230321082b5b285a2b02130b210a210321032b882b5b285a0b32130b21032a8a3b782b5a2b021b0b310b210a2103210a1b4a0b321b0b130b120) = box12271_13_gram46_run0 :=
  box12271_13_gram46_run0_eq

def box12271_13_gram46 : Tree 12 := .close 32 0xb28582a3a280b230321082b5b285a2b02130b210a210321032b882b5b285a0b32130b21032a8a3b782b5a2b021b0b310b210a2103210a1b4a0b321b0b130b120
private theorem box12271_13_gram46_checked : box12271_13_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram46_run (by decide +kernel)

def box12271_13_gram30 : Tree 12 := .split 2 0xa083a3b7 0 11 (66067681249031) box12271_13_gram31 box12271_13_gram46
private theorem box12271_13_gram30_checked : box12271_13_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram30_run box12271_13_gram30_left_eq box12271_13_gram30_right_eq box12271_13_gram31_checked box12271_13_gram46_checked

private def box12271_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram29_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7))).map Grid.toRows)
private def box12271_13_gram47_run0 : Option (Grid 12) := box12271_13_gram47_run0Rows.map Grid.ofRows
private theorem box12271_13_gram47_run0_eq : (box12271_13_gram29_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7)) = box12271_13_gram47_run0 := by decide +kernel

private theorem box12271_13_gram47_run : box12271_13_gram29_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7) = box12271_13_gram47_run0 :=
  box12271_13_gram47_run0_eq

private def box12271_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram47_run0 0 0 0 11 (67012691346365) false).map Grid.toRows)
private def box12271_13_gram47_left : Option (Grid 12) := box12271_13_gram47_leftRows.map Grid.ofRows
private theorem box12271_13_gram47_left_eq : splitChild? row12271Orientation.signs box12271_13_gram47_run0 0 0 0 11 (67012691346365) false = box12271_13_gram47_left := by decide +kernel

private def box12271_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram47_run0 0 0 0 11 (67012691346365) true).map Grid.toRows)
private def box12271_13_gram47_right : Option (Grid 12) := box12271_13_gram47_rightRows.map Grid.ofRows
private theorem box12271_13_gram47_right_eq : splitChild? row12271Orientation.signs box12271_13_gram47_run0 0 0 0 11 (67012691346365) true = box12271_13_gram47_right := by decide +kernel

private theorem box12271_13_gram48_run : box12271_13_gram47_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram47_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram47_left

private def box12271_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram47_left 0 0 3 11 (-97906617601886) false).map Grid.toRows)
private def box12271_13_gram48_left : Option (Grid 12) := box12271_13_gram48_leftRows.map Grid.ofRows
private theorem box12271_13_gram48_left_eq : splitChild? row12271Orientation.signs box12271_13_gram47_left 0 0 3 11 (-97906617601886) false = box12271_13_gram48_left := by decide +kernel

private def box12271_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram47_left 0 0 3 11 (-97906617601886) true).map Grid.toRows)
private def box12271_13_gram48_right : Option (Grid 12) := box12271_13_gram48_rightRows.map Grid.ofRows
private theorem box12271_13_gram48_right_eq : splitChild? row12271Orientation.signs box12271_13_gram47_left 0 0 3 11 (-97906617601886) true = box12271_13_gram48_right := by decide +kernel

private def box12271_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram48_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3))).map Grid.toRows)
private def box12271_13_gram49_run0 : Option (Grid 12) := box12271_13_gram49_run0Rows.map Grid.ofRows
private theorem box12271_13_gram49_run0_eq : (box12271_13_gram48_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3)) = box12271_13_gram49_run0 := by decide +kernel

private theorem box12271_13_gram49_run : box12271_13_gram48_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3) = box12271_13_gram49_run0 :=
  box12271_13_gram49_run0_eq

private def box12271_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram49_run0 0 0 0 11 (43354808931497) false).map Grid.toRows)
private def box12271_13_gram49_left : Option (Grid 12) := box12271_13_gram49_leftRows.map Grid.ofRows
private theorem box12271_13_gram49_left_eq : splitChild? row12271Orientation.signs box12271_13_gram49_run0 0 0 0 11 (43354808931497) false = box12271_13_gram49_left := by decide +kernel

private def box12271_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram49_run0 0 0 0 11 (43354808931497) true).map Grid.toRows)
private def box12271_13_gram49_right : Option (Grid 12) := box12271_13_gram49_rightRows.map Grid.ofRows
private theorem box12271_13_gram49_right_eq : splitChild? row12271Orientation.signs box12271_13_gram49_run0 0 0 0 11 (43354808931497) true = box12271_13_gram49_right := by decide +kernel

private def box12271_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram49_left.bind (run row12271Orientation.signs 13 0x9130931090b691a460b3a1836073816363b06130605270b850b8))).map Grid.toRows)
private def box12271_13_gram50_run0 : Option (Grid 12) := box12271_13_gram50_run0Rows.map Grid.ofRows
private theorem box12271_13_gram50_run0_eq : (box12271_13_gram49_left.bind (run row12271Orientation.signs 13 0x9130931090b691a460b3a1836073816363b06130605270b850b8)) = box12271_13_gram50_run0 := by decide +kernel

private theorem box12271_13_gram50_run : box12271_13_gram49_left.bind (run row12271Orientation.signs 13 0x9130931090b691a460b3a1836073816363b06130605270b850b8) = box12271_13_gram50_run0 :=
  box12271_13_gram50_run0_eq

def box12271_13_gram50 : Tree 12 := .close 13 0x9130931090b691a460b3a1836073816363b06130605270b850b8
private theorem box12271_13_gram50_checked : box12271_13_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram50_run (by decide +kernel)

private def box12271_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram49_right.bind (run row12271Orientation.signs 3 0x6052512050b8))).map Grid.toRows)
private def box12271_13_gram51_run0 : Option (Grid 12) := box12271_13_gram51_run0Rows.map Grid.ofRows
private theorem box12271_13_gram51_run0_eq : (box12271_13_gram49_right.bind (run row12271Orientation.signs 3 0x6052512050b8)) = box12271_13_gram51_run0 := by decide +kernel

private theorem box12271_13_gram51_run : box12271_13_gram49_right.bind (run row12271Orientation.signs 3 0x6052512050b8) = box12271_13_gram51_run0 :=
  box12271_13_gram51_run0_eq

private def box12271_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram51_run0 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box12271_13_gram51_left : Option (Grid 12) := box12271_13_gram51_leftRows.map Grid.ofRows
private theorem box12271_13_gram51_left_eq : splitChild? row12271Orientation.signs box12271_13_gram51_run0 0 0 3 11 (-115233580248817) false = box12271_13_gram51_left := by decide +kernel

private def box12271_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram51_run0 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box12271_13_gram51_right : Option (Grid 12) := box12271_13_gram51_rightRows.map Grid.ofRows
private theorem box12271_13_gram51_right_eq : splitChild? row12271Orientation.signs box12271_13_gram51_run0 0 0 3 11 (-115233580248817) true = box12271_13_gram51_right := by decide +kernel

private def box12271_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram51_left.bind (run row12271Orientation.signs 25 0xa510a1b7b1a751a7a19491b051b090b6b193b1836052903165a791a4a9b3a5b3a083a17375b853b8a3b787b3a6b3a0b3b130))).map Grid.toRows)
private def box12271_13_gram52_run0 : Option (Grid 12) := box12271_13_gram52_run0Rows.map Grid.ofRows
private theorem box12271_13_gram52_run0_eq : (box12271_13_gram51_left.bind (run row12271Orientation.signs 25 0xa510a1b7b1a751a7a19491b051b090b6b193b1836052903165a791a4a9b3a5b3a083a17375b853b8a3b787b3a6b3a0b3b130)) = box12271_13_gram52_run0 := by decide +kernel

private theorem box12271_13_gram52_run : box12271_13_gram51_left.bind (run row12271Orientation.signs 25 0xa510a1b7b1a751a7a19491b051b090b6b193b1836052903165a791a4a9b3a5b3a083a17375b853b8a3b787b3a6b3a0b3b130) = box12271_13_gram52_run0 :=
  box12271_13_gram52_run0_eq

def box12271_13_gram52 : Tree 12 := .close 25 0xa510a1b7b1a751a7a19491b051b090b6b193b1836052903165a791a4a9b3a5b3a083a17375b853b8a3b787b3a6b3a0b3b130
private theorem box12271_13_gram52_checked : box12271_13_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram52_run (by decide +kernel)

private def box12271_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram51_right.bind (run row12271Orientation.signs 8 0x60b3607363b063b870b863b787b380b3))).map Grid.toRows)
private def box12271_13_gram53_run0 : Option (Grid 12) := box12271_13_gram53_run0Rows.map Grid.ofRows
private theorem box12271_13_gram53_run0_eq : (box12271_13_gram51_right.bind (run row12271Orientation.signs 8 0x60b3607363b063b870b863b787b380b3)) = box12271_13_gram53_run0 := by decide +kernel

private theorem box12271_13_gram53_run : box12271_13_gram51_right.bind (run row12271Orientation.signs 8 0x60b3607363b063b870b863b787b380b3) = box12271_13_gram53_run0 :=
  box12271_13_gram53_run0_eq

def box12271_13_gram53 : Tree 12 := .close 8 0x60b3607363b063b870b863b787b380b3
private theorem box12271_13_gram53_checked : box12271_13_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram53_run (by decide +kernel)

def box12271_13_gram51 : Tree 12 := .split 3 0x6052512050b8 3 11 (-115233580248817) box12271_13_gram52 box12271_13_gram53
private theorem box12271_13_gram51_checked : box12271_13_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram51_run box12271_13_gram51_left_eq box12271_13_gram51_right_eq box12271_13_gram52_checked box12271_13_gram53_checked

def box12271_13_gram49 : Tree 12 := .split 7 0x65a7a9b3a5b353b8a3b787b3a6b3 0 11 (43354808931497) box12271_13_gram50 box12271_13_gram51
private theorem box12271_13_gram49_checked : box12271_13_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram49_run box12271_13_gram49_left_eq box12271_13_gram49_right_eq box12271_13_gram50_checked box12271_13_gram51_checked

private def box12271_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram48_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_13_gram54_run0 : Option (Grid 12) := box12271_13_gram54_run0Rows.map Grid.ofRows
private theorem box12271_13_gram54_run0_eq : (box12271_13_gram48_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_13_gram54_run0 := by decide +kernel

private theorem box12271_13_gram54_run : box12271_13_gram48_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_13_gram54_run0 :=
  box12271_13_gram54_run0_eq

def box12271_13_gram54 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_13_gram54_checked : box12271_13_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram54_run (by decide +kernel)

def box12271_13_gram48 : Tree 12 := .split 0 0x0 3 11 (-97906617601886) box12271_13_gram49 box12271_13_gram54
private theorem box12271_13_gram48_checked : box12271_13_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram48_run box12271_13_gram48_left_eq box12271_13_gram48_right_eq box12271_13_gram49_checked box12271_13_gram54_checked

private def box12271_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram47_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_13_gram55_run0 : Option (Grid 12) := box12271_13_gram55_run0Rows.map Grid.ofRows
private theorem box12271_13_gram55_run0_eq : (box12271_13_gram47_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_13_gram55_run0 := by decide +kernel

private theorem box12271_13_gram55_run : box12271_13_gram47_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_13_gram55_run0 :=
  box12271_13_gram55_run0_eq

private def box12271_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram55_run0 0 0 3 11 (-97906617601886) false).map Grid.toRows)
private def box12271_13_gram55_left : Option (Grid 12) := box12271_13_gram55_leftRows.map Grid.ofRows
private theorem box12271_13_gram55_left_eq : splitChild? row12271Orientation.signs box12271_13_gram55_run0 0 0 3 11 (-97906617601886) false = box12271_13_gram55_left := by decide +kernel

private def box12271_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram55_run0 0 0 3 11 (-97906617601886) true).map Grid.toRows)
private def box12271_13_gram55_right : Option (Grid 12) := box12271_13_gram55_rightRows.map Grid.ofRows
private theorem box12271_13_gram55_right_eq : splitChild? row12271Orientation.signs box12271_13_gram55_run0 0 0 3 11 (-97906617601886) true = box12271_13_gram55_right := by decide +kernel

private def box12271_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram55_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3))).map Grid.toRows)
private def box12271_13_gram56_run0 : Option (Grid 12) := box12271_13_gram56_run0Rows.map Grid.ofRows
private theorem box12271_13_gram56_run0_eq : (box12271_13_gram55_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3)) = box12271_13_gram56_run0 := by decide +kernel

private theorem box12271_13_gram56_run : box12271_13_gram55_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b353b8a3b787b3a6b3) = box12271_13_gram56_run0 :=
  box12271_13_gram56_run0_eq

private def box12271_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram56_run0 0 0 0 11 (90670573761233) false).map Grid.toRows)
private def box12271_13_gram56_left : Option (Grid 12) := box12271_13_gram56_leftRows.map Grid.ofRows
private theorem box12271_13_gram56_left_eq : splitChild? row12271Orientation.signs box12271_13_gram56_run0 0 0 0 11 (90670573761233) false = box12271_13_gram56_left := by decide +kernel

private def box12271_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram56_run0 0 0 0 11 (90670573761233) true).map Grid.toRows)
private def box12271_13_gram56_right : Option (Grid 12) := box12271_13_gram56_rightRows.map Grid.ofRows
private theorem box12271_13_gram56_right_eq : splitChild? row12271Orientation.signs box12271_13_gram56_run0 0 0 0 11 (90670573761233) true = box12271_13_gram56_right := by decide +kernel

private def box12271_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram56_left.bind (run row12271Orientation.signs 5 0x61306052512050b8b130))).map Grid.toRows)
private def box12271_13_gram57_run0 : Option (Grid 12) := box12271_13_gram57_run0Rows.map Grid.ofRows
private theorem box12271_13_gram57_run0_eq : (box12271_13_gram56_left.bind (run row12271Orientation.signs 5 0x61306052512050b8b130)) = box12271_13_gram57_run0 := by decide +kernel

private theorem box12271_13_gram57_run : box12271_13_gram56_left.bind (run row12271Orientation.signs 5 0x61306052512050b8b130) = box12271_13_gram57_run0 :=
  box12271_13_gram57_run0_eq

private def box12271_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram57_run0 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box12271_13_gram57_left : Option (Grid 12) := box12271_13_gram57_leftRows.map Grid.ofRows
private theorem box12271_13_gram57_left_eq : splitChild? row12271Orientation.signs box12271_13_gram57_run0 0 0 3 11 (-115233580248817) false = box12271_13_gram57_left := by decide +kernel

private def box12271_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram57_run0 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box12271_13_gram57_right : Option (Grid 12) := box12271_13_gram57_rightRows.map Grid.ofRows
private theorem box12271_13_gram57_right_eq : splitChild? row12271Orientation.signs box12271_13_gram57_run0 0 0 3 11 (-115233580248817) true = box12271_13_gram57_right := by decide +kernel

private def box12271_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram57_left.bind (run row12271Orientation.signs 24 0xb61061b961b7b19691a46194a9b3b193a183918360528170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130))).map Grid.toRows)
private def box12271_13_gram58_run0 : Option (Grid 12) := box12271_13_gram58_run0Rows.map Grid.ofRows
private theorem box12271_13_gram58_run0_eq : (box12271_13_gram57_left.bind (run row12271Orientation.signs 24 0xb61061b961b7b19691a46194a9b3b193a183918360528170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130)) = box12271_13_gram58_run0 := by decide +kernel

private theorem box12271_13_gram58_run : box12271_13_gram57_left.bind (run row12271Orientation.signs 24 0xb61061b961b7b19691a46194a9b3b193a183918360528170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130) = box12271_13_gram58_run0 :=
  box12271_13_gram58_run0_eq

def box12271_13_gram58 : Tree 12 := .close 24 0xb61061b961b7b19691a46194a9b3b193a183918360528170a8b7a3b765a791a4a9b387b3a6b3a5b370b3a15351b0b130
private theorem box12271_13_gram58_checked : box12271_13_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram58_run (by decide +kernel)

private def box12271_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram57_right.bind (run row12271Orientation.signs 28 0x861061b961b791a4b1938193a153605261b051b065a7b197519791a4a9b39783a1838673817075b893b853b8a8b7a3b793b787b3a5b370b3))).map Grid.toRows)
private def box12271_13_gram59_run0 : Option (Grid 12) := box12271_13_gram59_run0Rows.map Grid.ofRows
private theorem box12271_13_gram59_run0_eq : (box12271_13_gram57_right.bind (run row12271Orientation.signs 28 0x861061b961b791a4b1938193a153605261b051b065a7b197519791a4a9b39783a1838673817075b893b853b8a8b7a3b793b787b3a5b370b3)) = box12271_13_gram59_run0 := by decide +kernel

private theorem box12271_13_gram59_run : box12271_13_gram57_right.bind (run row12271Orientation.signs 28 0x861061b961b791a4b1938193a153605261b051b065a7b197519791a4a9b39783a1838673817075b893b853b8a8b7a3b793b787b3a5b370b3) = box12271_13_gram59_run0 :=
  box12271_13_gram59_run0_eq

def box12271_13_gram59 : Tree 12 := .close 28 0x861061b961b791a4b1938193a153605261b051b065a7b197519791a4a9b39783a1838673817075b893b853b8a8b7a3b793b787b3a5b370b3
private theorem box12271_13_gram59_checked : box12271_13_gram59.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram59_run (by decide +kernel)

def box12271_13_gram57 : Tree 12 := .split 5 0x61306052512050b8b130 3 11 (-115233580248817) box12271_13_gram58 box12271_13_gram59
private theorem box12271_13_gram57_checked : box12271_13_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram57_run box12271_13_gram57_left_eq box12271_13_gram57_right_eq box12271_13_gram58_checked box12271_13_gram59_checked

private def box12271_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram56_right.bind (run row12271Orientation.signs 12 0xb980b910b19390b1903191a4a183817090b870b3b130b120))).map Grid.toRows)
private def box12271_13_gram60_run0 : Option (Grid 12) := box12271_13_gram60_run0Rows.map Grid.ofRows
private theorem box12271_13_gram60_run0_eq : (box12271_13_gram56_right.bind (run row12271Orientation.signs 12 0xb980b910b19390b1903191a4a183817090b870b3b130b120)) = box12271_13_gram60_run0 := by decide +kernel

private theorem box12271_13_gram60_run : box12271_13_gram56_right.bind (run row12271Orientation.signs 12 0xb980b910b19390b1903191a4a183817090b870b3b130b120) = box12271_13_gram60_run0 :=
  box12271_13_gram60_run0_eq

def box12271_13_gram60 : Tree 12 := .close 12 0xb980b910b19390b1903191a4a183817090b870b3b130b120
private theorem box12271_13_gram60_checked : box12271_13_gram60.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram60_run (by decide +kernel)

def box12271_13_gram56 : Tree 12 := .split 7 0x65a7a9b3a5b353b8a3b787b3a6b3 0 11 (90670573761233) box12271_13_gram57 box12271_13_gram60
private theorem box12271_13_gram56_checked : box12271_13_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram56_run box12271_13_gram56_left_eq box12271_13_gram56_right_eq box12271_13_gram57_checked box12271_13_gram60_checked

private def box12271_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram55_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_13_gram61_run0 : Option (Grid 12) := box12271_13_gram61_run0Rows.map Grid.ofRows
private theorem box12271_13_gram61_run0_eq : (box12271_13_gram55_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_13_gram61_run0 := by decide +kernel

private theorem box12271_13_gram61_run : box12271_13_gram55_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_13_gram61_run0 :=
  box12271_13_gram61_run0_eq

def box12271_13_gram61 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_13_gram61_checked : box12271_13_gram61.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram61_run (by decide +kernel)

def box12271_13_gram55 : Tree 12 := .split 1 0xb120 3 11 (-97906617601886) box12271_13_gram56 box12271_13_gram61
private theorem box12271_13_gram55_checked : box12271_13_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram55_run box12271_13_gram55_left_eq box12271_13_gram55_right_eq box12271_13_gram56_checked box12271_13_gram61_checked

def box12271_13_gram47 : Tree 12 := .split 4 0x93b863b893b763b7 0 11 (67012691346365) box12271_13_gram48 box12271_13_gram55
private theorem box12271_13_gram47_checked : box12271_13_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram47_run box12271_13_gram47_left_eq box12271_13_gram47_right_eq box12271_13_gram48_checked box12271_13_gram55_checked

def box12271_13_gram29 : Tree 12 := .split 0 0x0 3 11 (-132560542895747) box12271_13_gram30 box12271_13_gram47
private theorem box12271_13_gram29_checked : box12271_13_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram29_run box12271_13_gram29_left_eq box12271_13_gram29_right_eq box12271_13_gram30_checked box12271_13_gram47_checked

private def box12271_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram28_right.bind (run row12271Orientation.signs 26 0x9073709190319130931091a49783a1839031913093b8a9b7a3b793b7978091708170b31070b990b890b7b0869785867387b0b120))).map Grid.toRows)
private def box12271_13_gram62_run0 : Option (Grid 12) := box12271_13_gram62_run0Rows.map Grid.ofRows
private theorem box12271_13_gram62_run0_eq : (box12271_13_gram28_right.bind (run row12271Orientation.signs 26 0x9073709190319130931091a49783a1839031913093b8a9b7a3b793b7978091708170b31070b990b890b7b0869785867387b0b120)) = box12271_13_gram62_run0 := by decide +kernel

private theorem box12271_13_gram62_run : box12271_13_gram28_right.bind (run row12271Orientation.signs 26 0x9073709190319130931091a49783a1839031913093b8a9b7a3b793b7978091708170b31070b990b890b7b0869785867387b0b120) = box12271_13_gram62_run0 :=
  box12271_13_gram62_run0_eq

def box12271_13_gram62 : Tree 12 := .close 26 0x9073709190319130931091a49783a1839031913093b8a9b7a3b793b7978091708170b31070b990b890b7b0869785867387b0b120
private theorem box12271_13_gram62_checked : box12271_13_gram62.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram62_run (by decide +kernel)

def box12271_13_gram28 : Tree 12 := .split 1 0x90b8 0 11 (114328456176101) box12271_13_gram29 box12271_13_gram62
theorem box12271_13_gram28_checked : box12271_13_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram28_run box12271_13_gram28_left_eq box12271_13_gram28_right_eq box12271_13_gram29_checked box12271_13_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
