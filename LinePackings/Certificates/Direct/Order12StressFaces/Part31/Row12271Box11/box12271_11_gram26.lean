module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box11.Bounds

/-! # Gram checks for row 12271 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_11_gram26_run0 : Option (Grid 12) := box12271_11_gram26_run0Rows.map Grid.ofRows
private theorem box12271_11_gram26_run0_eq : (box12271_11_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_11_gram26_run0 := by decide +kernel

private theorem box12271_11_gram26_run : box12271_11_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_11_gram26_run0 :=
  box12271_11_gram26_run0_eq

private def box12271_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram26_run0 0 0 0 11 (113118370431797) false).map Grid.toRows)
private def box12271_11_gram26_left : Option (Grid 12) := box12271_11_gram26_leftRows.map Grid.ofRows
private theorem box12271_11_gram26_left_eq : splitChild? row12271Orientation.signs box12271_11_gram26_run0 0 0 0 11 (113118370431797) false = box12271_11_gram26_left := by decide +kernel

private def box12271_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram26_run0 0 0 0 11 (113118370431797) true).map Grid.toRows)
private def box12271_11_gram26_right : Option (Grid 12) := box12271_11_gram26_rightRows.map Grid.ofRows
private theorem box12271_11_gram26_right_eq : splitChild? row12271Orientation.signs box12271_11_gram26_run0 0 0 0 11 (113118370431797) true = box12271_11_gram26_right := by decide +kernel

private theorem box12271_11_gram27_run : box12271_11_gram26_left.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram26_left :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram26_left

private def box12271_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram26_left 0 0 3 11 (-131280148111517) false).map Grid.toRows)
private def box12271_11_gram27_left : Option (Grid 12) := box12271_11_gram27_leftRows.map Grid.ofRows
private theorem box12271_11_gram27_left_eq : splitChild? row12271Orientation.signs box12271_11_gram26_left 0 0 3 11 (-131280148111517) false = box12271_11_gram27_left := by decide +kernel

private def box12271_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram26_left 0 0 3 11 (-131280148111517) true).map Grid.toRows)
private def box12271_11_gram27_right : Option (Grid 12) := box12271_11_gram27_rightRows.map Grid.ofRows
private theorem box12271_11_gram27_right_eq : splitChild? row12271Orientation.signs box12271_11_gram26_left 0 0 3 11 (-131280148111517) true = box12271_11_gram27_right := by decide +kernel

private def box12271_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7))).map Grid.toRows)
private def box12271_11_gram28_run0 : Option (Grid 12) := box12271_11_gram28_run0Rows.map Grid.ofRows
private theorem box12271_11_gram28_run0_eq : (box12271_11_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7)) = box12271_11_gram28_run0 := by decide +kernel

private theorem box12271_11_gram28_run : box12271_11_gram27_left.bind (run row12271Orientation.signs 2 0xa083a3b7) = box12271_11_gram28_run0 :=
  box12271_11_gram28_run0_eq

private def box12271_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram28_run0 0 0 0 11 (65566998636842) false).map Grid.toRows)
private def box12271_11_gram28_left : Option (Grid 12) := box12271_11_gram28_leftRows.map Grid.ofRows
private theorem box12271_11_gram28_left_eq : splitChild? row12271Orientation.signs box12271_11_gram28_run0 0 0 0 11 (65566998636842) false = box12271_11_gram28_left := by decide +kernel

private def box12271_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram28_run0 0 0 0 11 (65566998636842) true).map Grid.toRows)
private def box12271_11_gram28_right : Option (Grid 12) := box12271_11_gram28_rightRows.map Grid.ofRows
private theorem box12271_11_gram28_right_eq : splitChild? row12271Orientation.signs box12271_11_gram28_run0 0 0 0 11 (65566998636842) true = box12271_11_gram28_right := by decide +kernel

private theorem box12271_11_gram29_run : box12271_11_gram28_left.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram28_left :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram28_left

private def box12271_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram28_left 0 0 3 11 (-169750631066612) false).map Grid.toRows)
private def box12271_11_gram29_left : Option (Grid 12) := box12271_11_gram29_leftRows.map Grid.ofRows
private theorem box12271_11_gram29_left_eq : splitChild? row12271Orientation.signs box12271_11_gram28_left 0 0 3 11 (-169750631066612) false = box12271_11_gram29_left := by decide +kernel

private def box12271_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram28_left 0 0 3 11 (-169750631066612) true).map Grid.toRows)
private def box12271_11_gram29_right : Option (Grid 12) := box12271_11_gram29_rightRows.map Grid.ofRows
private theorem box12271_11_gram29_right_eq : splitChild? row12271Orientation.signs box12271_11_gram28_left 0 0 3 11 (-169750631066612) true = box12271_11_gram29_right := by decide +kernel

private def box12271_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram29_left.bind (run row12271Orientation.signs 6 0xb18381707083a3b787b370b3))).map Grid.toRows)
private def box12271_11_gram30_run0 : Option (Grid 12) := box12271_11_gram30_run0Rows.map Grid.ofRows
private theorem box12271_11_gram30_run0_eq : (box12271_11_gram29_left.bind (run row12271Orientation.signs 6 0xb18381707083a3b787b370b3)) = box12271_11_gram30_run0 := by decide +kernel

private theorem box12271_11_gram30_run : box12271_11_gram29_left.bind (run row12271Orientation.signs 6 0xb18381707083a3b787b370b3) = box12271_11_gram30_run0 :=
  box12271_11_gram30_run0_eq

private def box12271_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram30_run0 0 0 0 11 (37369315085294) false).map Grid.toRows)
private def box12271_11_gram30_left : Option (Grid 12) := box12271_11_gram30_leftRows.map Grid.ofRows
private theorem box12271_11_gram30_left_eq : splitChild? row12271Orientation.signs box12271_11_gram30_run0 0 0 0 11 (37369315085294) false = box12271_11_gram30_left := by decide +kernel

private def box12271_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram30_run0 0 0 0 11 (37369315085294) true).map Grid.toRows)
private def box12271_11_gram30_right : Option (Grid 12) := box12271_11_gram30_rightRows.map Grid.ofRows
private theorem box12271_11_gram30_right_eq : splitChild? row12271Orientation.signs box12271_11_gram30_run0 0 0 0 11 (37369315085294) true = box12271_11_gram30_right := by decide +kernel

private def box12271_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram30_left.bind (run row12271Orientation.signs 32 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b05120b310b210a21050b8a1b4b1a4a0b3a183a083807391b250b2b4a1b25151b021b0a3b750b2b25151b021b0b2505120b31050b8a1b4b1a4a18350b281b0b130))).map Grid.toRows)
private def box12271_11_gram31_run0 : Option (Grid 12) := box12271_11_gram31_run0Rows.map Grid.ofRows
private theorem box12271_11_gram31_run0_eq : (box12271_11_gram30_left.bind (run row12271Orientation.signs 32 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b05120b310b210a21050b8a1b4b1a4a0b3a183a083807391b250b2b4a1b25151b021b0a3b750b2b25151b021b0b2505120b31050b8a1b4b1a4a18350b281b0b130)) = box12271_11_gram31_run0 := by decide +kernel

private def box12271_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram31_run0.bind (run row12271Orientation.signs 32 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b0))).map Grid.toRows)
private def box12271_11_gram31_run32 : Option (Grid 12) := box12271_11_gram31_run32Rows.map Grid.ofRows
private theorem box12271_11_gram31_run32_eq : (box12271_11_gram31_run0.bind (run row12271Orientation.signs 32 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b0)) = box12271_11_gram31_run32 := by decide +kernel

private def box12271_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram31_run32.bind (run row12271Orientation.signs 4 0xb052b271726161b0))).map Grid.toRows)
private def box12271_11_gram31_run64 : Option (Grid 12) := box12271_11_gram31_run64Rows.map Grid.ofRows
private theorem box12271_11_gram31_run64_eq : (box12271_11_gram31_run32.bind (run row12271Orientation.signs 4 0xb052b271726161b0)) = box12271_11_gram31_run64 := by decide +kernel

private theorem box12271_11_gram31_run : box12271_11_gram30_left.bind (run row12271Orientation.signs 68 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b05120b310b210a21050b8a1b4b1a4a0b3a183a083807391b250b2b4a1b25151b021b0a3b750b2b25151b021b0b2505120b31050b8a1b4b1a4a18350b281b0b130) = box12271_11_gram31_run64 :=
  run_from_eq row12271Orientation.signs 32 36 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b05120b310b210a21050b8a1b4b1a4a0b3a183a083807391b250b2b4a1b25151b021b0a3b750b2b25151b021b0b2505120b31050b8a1b4b1a4a18350b281b0b130 box12271_11_gram31_run0_eq (run_from_eq row12271Orientation.signs 32 4 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b0 box12271_11_gram31_run32_eq (box12271_11_gram31_run64_eq))

def box12271_11_gram31 : Tree 12 := .close 68 0xb052b271726161b021b0b120b21061b950b8b28591a4619482a3a1838073715391b2a9b064b0a2b0321053b8a3b792b690b682b587b3a0b390b260b292b172b140a1b25151b021b05120b310b210a21050b8a1b4b1a4a0b3a183a083807391b250b2b4a1b25151b021b0a3b750b2b25151b021b0b2505120b31050b8a1b4b1a4a18350b281b0b130
private theorem box12271_11_gram31_checked : box12271_11_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram31_run (by decide +kernel)

private def box12271_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram30_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_11_gram32_run0 : Option (Grid 12) := box12271_11_gram32_run0Rows.map Grid.ofRows
private theorem box12271_11_gram32_run0_eq : (box12271_11_gram30_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_11_gram32_run0 := by decide +kernel

private theorem box12271_11_gram32_run : box12271_11_gram30_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_11_gram32_run0 :=
  box12271_11_gram32_run0_eq

def box12271_11_gram32 : Tree 12 := .close 1 0xb130
private theorem box12271_11_gram32_checked : box12271_11_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram32_run (by decide +kernel)

def box12271_11_gram30 : Tree 12 := .split 6 0xb18381707083a3b787b370b3 0 11 (37369315085294) box12271_11_gram31 box12271_11_gram32
private theorem box12271_11_gram30_checked : box12271_11_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram30_run box12271_11_gram30_left_eq box12271_11_gram30_right_eq box12271_11_gram31_checked box12271_11_gram32_checked

private def box12271_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3))).map Grid.toRows)
private def box12271_11_gram33_run0 : Option (Grid 12) := box12271_11_gram33_run0Rows.map Grid.ofRows
private theorem box12271_11_gram33_run0_eq : (box12271_11_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3)) = box12271_11_gram33_run0 := by decide +kernel

private theorem box12271_11_gram33_run : box12271_11_gram29_right.bind (run row12271Orientation.signs 4 0x7083875353b887b3) = box12271_11_gram33_run0 :=
  box12271_11_gram33_run0_eq

private def box12271_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram33_run0 0 0 0 11 (41791312739364) false).map Grid.toRows)
private def box12271_11_gram33_left : Option (Grid 12) := box12271_11_gram33_leftRows.map Grid.ofRows
private theorem box12271_11_gram33_left_eq : splitChild? row12271Orientation.signs box12271_11_gram33_run0 0 0 0 11 (41791312739364) false = box12271_11_gram33_left := by decide +kernel

private def box12271_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram33_run0 0 0 0 11 (41791312739364) true).map Grid.toRows)
private def box12271_11_gram33_right : Option (Grid 12) := box12271_11_gram33_rightRows.map Grid.ofRows
private theorem box12271_11_gram33_right_eq : splitChild? row12271Orientation.signs box12271_11_gram33_run0 0 0 0 11 (41791312739364) true = box12271_11_gram33_right := by decide +kernel

private def box12271_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130))).map Grid.toRows)
private def box12271_11_gram34_run0 : Option (Grid 12) := box12271_11_gram34_run0Rows.map Grid.ofRows
private theorem box12271_11_gram34_run0_eq : (box12271_11_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130)) = box12271_11_gram34_run0 := by decide +kernel

private theorem box12271_11_gram34_run : box12271_11_gram33_left.bind (run row12271Orientation.signs 4 0x512050b850b2b130) = box12271_11_gram34_run0 :=
  box12271_11_gram34_run0_eq

private def box12271_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram34_run0 0 0 3 11 (-150515389589065) false).map Grid.toRows)
private def box12271_11_gram34_left : Option (Grid 12) := box12271_11_gram34_leftRows.map Grid.ofRows
private theorem box12271_11_gram34_left_eq : splitChild? row12271Orientation.signs box12271_11_gram34_run0 0 0 3 11 (-150515389589065) false = box12271_11_gram34_left := by decide +kernel

private def box12271_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram34_run0 0 0 3 11 (-150515389589065) true).map Grid.toRows)
private def box12271_11_gram34_right : Option (Grid 12) := box12271_11_gram34_rightRows.map Grid.ofRows
private theorem box12271_11_gram34_right_eq : splitChild? row12271Orientation.signs box12271_11_gram34_run0 0 0 3 11 (-150515389589065) true = box12271_11_gram34_right := by decide +kernel

private def box12271_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram34_left.bind (run row12271Orientation.signs 19 0xb1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130))).map Grid.toRows)
private def box12271_11_gram35_run0 : Option (Grid 12) := box12271_11_gram35_run0Rows.map Grid.ofRows
private theorem box12271_11_gram35_run0_eq : (box12271_11_gram34_left.bind (run row12271Orientation.signs 19 0xb1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130)) = box12271_11_gram35_run0 := by decide +kernel

private theorem box12271_11_gram35_run : box12271_11_gram34_left.bind (run row12271Orientation.signs 19 0xb1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130) = box12271_11_gram35_run0 :=
  box12271_11_gram35_run0_eq

private def box12271_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram35_run0 0 0 0 11 (29903469790625) false).map Grid.toRows)
private def box12271_11_gram35_left : Option (Grid 12) := box12271_11_gram35_leftRows.map Grid.ofRows
private theorem box12271_11_gram35_left_eq : splitChild? row12271Orientation.signs box12271_11_gram35_run0 0 0 0 11 (29903469790625) false = box12271_11_gram35_left := by decide +kernel

private def box12271_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram35_run0 0 0 0 11 (29903469790625) true).map Grid.toRows)
private def box12271_11_gram35_right : Option (Grid 12) := box12271_11_gram35_rightRows.map Grid.ofRows
private theorem box12271_11_gram35_right_eq : splitChild? row12271Orientation.signs box12271_11_gram35_run0 0 0 0 11 (29903469790625) true = box12271_11_gram35_right := by decide +kernel

private def box12271_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram35_left.bind (run row12271Orientation.signs 18 0xa194a9b091b090b690b260b292b1b25151b021b0b250b1a491a4a18350b281b0b250b130))).map Grid.toRows)
private def box12271_11_gram36_run0 : Option (Grid 12) := box12271_11_gram36_run0Rows.map Grid.ofRows
private theorem box12271_11_gram36_run0_eq : (box12271_11_gram35_left.bind (run row12271Orientation.signs 18 0xa194a9b091b090b690b260b292b1b25151b021b0b250b1a491a4a18350b281b0b250b130)) = box12271_11_gram36_run0 := by decide +kernel

private theorem box12271_11_gram36_run : box12271_11_gram35_left.bind (run row12271Orientation.signs 18 0xa194a9b091b090b690b260b292b1b25151b021b0b250b1a491a4a18350b281b0b250b130) = box12271_11_gram36_run0 :=
  box12271_11_gram36_run0_eq

def box12271_11_gram36 : Tree 12 := .close 18 0xa194a9b091b090b690b260b292b1b25151b021b0b250b1a491a4a18350b281b0b250b130
private theorem box12271_11_gram36_checked : box12271_11_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram36_run (by decide +kernel)

private def box12271_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram35_right.bind (run row12271Orientation.signs 32 0x321021b932b892b691b6b29682b5b285b1a491a482a3a183a253815391b261b26152513292b1b251a2b032b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130))).map Grid.toRows)
private def box12271_11_gram37_run0 : Option (Grid 12) := box12271_11_gram37_run0Rows.map Grid.ofRows
private theorem box12271_11_gram37_run0_eq : (box12271_11_gram35_right.bind (run row12271Orientation.signs 32 0x321021b932b892b691b6b29682b5b285b1a491a482a3a183a253815391b261b26152513292b1b251a2b032b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130)) = box12271_11_gram37_run0 := by decide +kernel

private def box12271_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram37_run0.bind (run row12271Orientation.signs 4 0x321021b932b892b6))).map Grid.toRows)
private def box12271_11_gram37_run32 : Option (Grid 12) := box12271_11_gram37_run32Rows.map Grid.ofRows
private theorem box12271_11_gram37_run32_eq : (box12271_11_gram37_run0.bind (run row12271Orientation.signs 4 0x321021b932b892b6)) = box12271_11_gram37_run32 := by decide +kernel

private theorem box12271_11_gram37_run : box12271_11_gram35_right.bind (run row12271Orientation.signs 36 0x321021b932b892b691b6b29682b5b285b1a491a482a3a183a253815391b261b26152513292b1b251a2b032b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130) = box12271_11_gram37_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0x321021b932b892b691b6b29682b5b285b1a491a482a3a183a253815391b261b26152513292b1b251a2b032b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130 box12271_11_gram37_run0_eq (box12271_11_gram37_run32_eq)

def box12271_11_gram37 : Tree 12 := .close 36 0x321021b932b892b691b6b29682b5b285b1a491a482a3a183a253815391b261b26152513292b1b251a2b032b021b0321061b782b5b1a491a4a0b3a183b25181b051b021b0b250b130
private theorem box12271_11_gram37_checked : box12271_11_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram37_run (by decide +kernel)

def box12271_11_gram35 : Tree 12 := .split 19 0xb1a4a18381b0b1a4a18381b0b183a08381b0a8b7a5b3a0b3b1838173875353b8a3b787b3b130 0 11 (29903469790625) box12271_11_gram36 box12271_11_gram37
private theorem box12271_11_gram35_checked : box12271_11_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram35_run box12271_11_gram35_left_eq box12271_11_gram35_right_eq box12271_11_gram36_checked box12271_11_gram37_checked

private def box12271_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram34_right.bind (run row12271Orientation.signs 32 0x10b3b1a3b183a183b1a0817070a3a031a19491b0b19390b1903191b090b691a4a183a08360529031a8b791a4a9b365b3a0b3b183a1838173875393b863b853b8a3b793b763b787b3))).map Grid.toRows)
private def box12271_11_gram38_run0 : Option (Grid 12) := box12271_11_gram38_run0Rows.map Grid.ofRows
private theorem box12271_11_gram38_run0_eq : (box12271_11_gram34_right.bind (run row12271Orientation.signs 32 0x10b3b1a3b183a183b1a0817070a3a031a19491b0b19390b1903191b090b691a4a183a08360529031a8b791a4a9b365b3a0b3b183a1838173875393b863b853b8a3b793b763b787b3)) = box12271_11_gram38_run0 := by decide +kernel

private def box12271_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram38_run0.bind (run row12271Orientation.signs 4 0x10b3b1a3b183a183))).map Grid.toRows)
private def box12271_11_gram38_run32 : Option (Grid 12) := box12271_11_gram38_run32Rows.map Grid.ofRows
private theorem box12271_11_gram38_run32_eq : (box12271_11_gram38_run0.bind (run row12271Orientation.signs 4 0x10b3b1a3b183a183)) = box12271_11_gram38_run32 := by decide +kernel

private theorem box12271_11_gram38_run : box12271_11_gram34_right.bind (run row12271Orientation.signs 36 0x10b3b1a3b183a183b1a0817070a3a031a19491b0b19390b1903191b090b691a4a183a08360529031a8b791a4a9b365b3a0b3b183a1838173875393b863b853b8a3b793b763b787b3) = box12271_11_gram38_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0x10b3b1a3b183a183b1a0817070a3a031a19491b0b19390b1903191b090b691a4a183a08360529031a8b791a4a9b365b3a0b3b183a1838173875393b863b853b8a3b793b763b787b3 box12271_11_gram38_run0_eq (box12271_11_gram38_run32_eq)

def box12271_11_gram38 : Tree 12 := .close 36 0x10b3b1a3b183a183b1a0817070a3a031a19491b0b19390b1903191b090b691a4a183a08360529031a8b791a4a9b365b3a0b3b183a1838173875393b863b853b8a3b793b763b787b3
private theorem box12271_11_gram38_checked : box12271_11_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram38_run (by decide +kernel)

def box12271_11_gram34 : Tree 12 := .split 4 0x512050b850b2b130 3 11 (-150515389589065) box12271_11_gram35 box12271_11_gram38
private theorem box12271_11_gram34_checked : box12271_11_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram34_run box12271_11_gram34_left_eq box12271_11_gram34_right_eq box12271_11_gram35_checked box12271_11_gram38_checked

private def box12271_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130))).map Grid.toRows)
private def box12271_11_gram39_run0 : Option (Grid 12) := box12271_11_gram39_run0Rows.map Grid.ofRows
private theorem box12271_11_gram39_run0_eq : (box12271_11_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130)) = box12271_11_gram39_run0 := by decide +kernel

private theorem box12271_11_gram39_run : box12271_11_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130) = box12271_11_gram39_run0 :=
  box12271_11_gram39_run0_eq

private def box12271_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram39_run0 0 0 3 11 (-150515389589065) false).map Grid.toRows)
private def box12271_11_gram39_left : Option (Grid 12) := box12271_11_gram39_leftRows.map Grid.ofRows
private theorem box12271_11_gram39_left_eq : splitChild? row12271Orientation.signs box12271_11_gram39_run0 0 0 3 11 (-150515389589065) false = box12271_11_gram39_left := by decide +kernel

private def box12271_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram39_run0 0 0 3 11 (-150515389589065) true).map Grid.toRows)
private def box12271_11_gram39_right : Option (Grid 12) := box12271_11_gram39_rightRows.map Grid.ofRows
private theorem box12271_11_gram39_right_eq : splitChild? row12271Orientation.signs box12271_11_gram39_run0 0 0 3 11 (-150515389589065) true = box12271_11_gram39_right := by decide +kernel

private def box12271_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a280b210a210321032b882b5b251a2b051b021b05120b1a4a5b3a0b3a183a083807350738170b21075b853b8a8b7a3b787b370b321b0b130))).map Grid.toRows)
private def box12271_11_gram40_run0 : Option (Grid 12) := box12271_11_gram40_run0Rows.map Grid.ofRows
private theorem box12271_11_gram40_run0_eq : (box12271_11_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a280b210a210321032b882b5b251a2b051b021b05120b1a4a5b3a0b3a183a083807350738170b21075b853b8a8b7a3b787b370b321b0b130)) = box12271_11_gram40_run0 := by decide +kernel

private theorem box12271_11_gram40_run : box12271_11_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a280b210a210321032b882b5b251a2b051b021b05120b1a4a5b3a0b3a183a083807350738170b21075b853b8a8b7a3b787b370b321b0b130) = box12271_11_gram40_run0 :=
  box12271_11_gram40_run0_eq

def box12271_11_gram40 : Tree 12 := .close 32 0x82b5b28582a3a253a280b210a210321032b882b5b251a2b051b021b05120b1a4a5b3a0b3a183a083807350738170b21075b853b8a8b7a3b787b370b321b0b130
private theorem box12271_11_gram40_checked : box12271_11_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram40_run (by decide +kernel)

private def box12271_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram39_right.bind (run row12271Orientation.signs 32 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0b980b26060b990b190b691a4b193b183a183a083605290318170a8b791a4a9b3a5b365b3a0b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_11_gram41_run0 : Option (Grid 12) := box12271_11_gram41_run0Rows.map Grid.ofRows
private theorem box12271_11_gram41_run0_eq : (box12271_11_gram39_right.bind (run row12271Orientation.signs 32 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0b980b26060b990b190b691a4b193b183a183a083605290318170a8b791a4a9b3a5b365b3a0b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_11_gram41_run0 := by decide +kernel

private def box12271_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram41_run0.bind (run row12271Orientation.signs 31 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0))).map Grid.toRows)
private def box12271_11_gram41_run32 : Option (Grid 12) := box12271_11_gram41_run32Rows.map Grid.ofRows
private theorem box12271_11_gram41_run32_eq : (box12271_11_gram41_run0.bind (run row12271Orientation.signs 31 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0)) = box12271_11_gram41_run32 := by decide +kernel

private theorem box12271_11_gram41_run : box12271_11_gram39_right.bind (run row12271Orientation.signs 63 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0b980b26060b990b190b691a4b193b183a183a083605290318170a8b791a4a9b3a5b365b3a0b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_11_gram41_run32 :=
  run_from_eq row12271Orientation.signs 32 31 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0b980b26060b990b190b691a4b193b183a183a083605290318170a8b791a4a9b3a5b365b3a0b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3 box12271_11_gram41_run0_eq (box12271_11_gram41_run32_eq)

def box12271_11_gram41 : Tree 12 := .close 63 0xa53232a1a251a231a2b021b05170b160b25061305120a210321061b950b832a882b591a4a194a9b3b1938073a0537053506293b0a2b091b061b051b021b0b980b26060b990b190b691a4b193b183a183a083605290318170a8b791a4a9b3a5b365b3a0b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_11_gram41_checked : box12271_11_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram41_run (by decide +kernel)

def box12271_11_gram39 : Tree 12 := .split 2 0x50b8b130 3 11 (-150515389589065) box12271_11_gram40 box12271_11_gram41
private theorem box12271_11_gram39_checked : box12271_11_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram39_run box12271_11_gram39_left_eq box12271_11_gram39_right_eq box12271_11_gram40_checked box12271_11_gram41_checked

def box12271_11_gram33 : Tree 12 := .split 4 0x7083875353b887b3 0 11 (41791312739364) box12271_11_gram34 box12271_11_gram39
private theorem box12271_11_gram33_checked : box12271_11_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram33_run box12271_11_gram33_left_eq box12271_11_gram33_right_eq box12271_11_gram34_checked box12271_11_gram39_checked

def box12271_11_gram29 : Tree 12 := .split 0 0x0 3 11 (-169750631066612) box12271_11_gram30 box12271_11_gram33
private theorem box12271_11_gram29_checked : box12271_11_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram29_run box12271_11_gram29_left_eq box12271_11_gram29_right_eq box12271_11_gram30_checked box12271_11_gram33_checked

private def box12271_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram28_right.bind (run row12271Orientation.signs 32 0x32a8a3b7a2b582b5b28582a3a280b230b310321082b5b285a2b02130b120321032b882b5b285a0b3213032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120))).map Grid.toRows)
private def box12271_11_gram42_run0 : Option (Grid 12) := box12271_11_gram42_run0Rows.map Grid.ofRows
private theorem box12271_11_gram42_run0_eq : (box12271_11_gram28_right.bind (run row12271Orientation.signs 32 0x32a8a3b7a2b582b5b28582a3a280b230b310321082b5b285a2b02130b120321032b882b5b285a0b3213032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120)) = box12271_11_gram42_run0 := by decide +kernel

private theorem box12271_11_gram42_run : box12271_11_gram28_right.bind (run row12271Orientation.signs 32 0x32a8a3b7a2b582b5b28582a3a280b230b310321082b5b285a2b02130b120321032b882b5b285a0b3213032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120) = box12271_11_gram42_run0 :=
  box12271_11_gram42_run0_eq

def box12271_11_gram42 : Tree 12 := .close 32 0x32a8a3b7a2b582b5b28582a3a280b230b310321082b5b285a2b02130b120321032b882b5b285a0b3213032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120
private theorem box12271_11_gram42_checked : box12271_11_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram42_run (by decide +kernel)

def box12271_11_gram28 : Tree 12 := .split 2 0xa083a3b7 0 11 (65566998636842) box12271_11_gram29 box12271_11_gram42
private theorem box12271_11_gram28_checked : box12271_11_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram28_run box12271_11_gram28_left_eq box12271_11_gram28_right_eq box12271_11_gram29_checked box12271_11_gram42_checked

private def box12271_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7))).map Grid.toRows)
private def box12271_11_gram43_run0 : Option (Grid 12) := box12271_11_gram43_run0Rows.map Grid.ofRows
private theorem box12271_11_gram43_run0_eq : (box12271_11_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7)) = box12271_11_gram43_run0 := by decide +kernel

private theorem box12271_11_gram43_run : box12271_11_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7) = box12271_11_gram43_run0 :=
  box12271_11_gram43_run0_eq

private def box12271_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram43_run0 0 0 0 11 (65566998636842) false).map Grid.toRows)
private def box12271_11_gram43_left : Option (Grid 12) := box12271_11_gram43_leftRows.map Grid.ofRows
private theorem box12271_11_gram43_left_eq : splitChild? row12271Orientation.signs box12271_11_gram43_run0 0 0 0 11 (65566998636842) false = box12271_11_gram43_left := by decide +kernel

private def box12271_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram43_run0 0 0 0 11 (65566998636842) true).map Grid.toRows)
private def box12271_11_gram43_right : Option (Grid 12) := box12271_11_gram43_rightRows.map Grid.ofRows
private theorem box12271_11_gram43_right_eq : splitChild? row12271Orientation.signs box12271_11_gram43_run0 0 0 0 11 (65566998636842) true = box12271_11_gram43_right := by decide +kernel

private def box12271_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram43_left.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_11_gram44_run0 : Option (Grid 12) := box12271_11_gram44_run0Rows.map Grid.ofRows
private theorem box12271_11_gram44_run0_eq : (box12271_11_gram43_left.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_11_gram44_run0 := by decide +kernel

private theorem box12271_11_gram44_run : box12271_11_gram43_left.bind (run row12271Orientation.signs 1 0x50b8) = box12271_11_gram44_run0 :=
  box12271_11_gram44_run0_eq

private def box12271_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram44_run0 0 0 3 11 (-94369190222217) false).map Grid.toRows)
private def box12271_11_gram44_left : Option (Grid 12) := box12271_11_gram44_leftRows.map Grid.ofRows
private theorem box12271_11_gram44_left_eq : splitChild? row12271Orientation.signs box12271_11_gram44_run0 0 0 3 11 (-94369190222217) false = box12271_11_gram44_left := by decide +kernel

private def box12271_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram44_run0 0 0 3 11 (-94369190222217) true).map Grid.toRows)
private def box12271_11_gram44_right : Option (Grid 12) := box12271_11_gram44_rightRows.map Grid.ofRows
private theorem box12271_11_gram44_right_eq : splitChild? row12271Orientation.signs box12271_11_gram44_run0 0 0 3 11 (-94369190222217) true = box12271_11_gram44_right := by decide +kernel

private def box12271_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram44_left.bind (run row12271Orientation.signs 6 0x605265a7a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_11_gram45_run0 : Option (Grid 12) := box12271_11_gram45_run0Rows.map Grid.ofRows
private theorem box12271_11_gram45_run0_eq : (box12271_11_gram44_left.bind (run row12271Orientation.signs 6 0x605265a7a5b353b8a3b7a6b3)) = box12271_11_gram45_run0 := by decide +kernel

private theorem box12271_11_gram45_run : box12271_11_gram44_left.bind (run row12271Orientation.signs 6 0x605265a7a5b353b8a3b7a6b3) = box12271_11_gram45_run0 :=
  box12271_11_gram45_run0_eq

private def box12271_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram45_run0 0 0 0 11 (41791312739364) false).map Grid.toRows)
private def box12271_11_gram45_left : Option (Grid 12) := box12271_11_gram45_leftRows.map Grid.ofRows
private theorem box12271_11_gram45_left_eq : splitChild? row12271Orientation.signs box12271_11_gram45_run0 0 0 0 11 (41791312739364) false = box12271_11_gram45_left := by decide +kernel

private def box12271_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram45_run0 0 0 0 11 (41791312739364) true).map Grid.toRows)
private def box12271_11_gram45_right : Option (Grid 12) := box12271_11_gram45_rightRows.map Grid.ofRows
private theorem box12271_11_gram45_right_eq : splitChild? row12271Orientation.signs box12271_11_gram45_run0 0 0 0 11 (41791312739364) true = box12271_11_gram45_right := by decide +kernel

private def box12271_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram45_left.bind (run row12271Orientation.signs 6 0xb860b6308630632060b363b0))).map Grid.toRows)
private def box12271_11_gram46_run0 : Option (Grid 12) := box12271_11_gram46_run0Rows.map Grid.ofRows
private theorem box12271_11_gram46_run0_eq : (box12271_11_gram45_left.bind (run row12271Orientation.signs 6 0xb860b6308630632060b363b0)) = box12271_11_gram46_run0 := by decide +kernel

private theorem box12271_11_gram46_run : box12271_11_gram45_left.bind (run row12271Orientation.signs 6 0xb860b6308630632060b363b0) = box12271_11_gram46_run0 :=
  box12271_11_gram46_run0_eq

def box12271_11_gram46 : Tree 12 := .close 6 0xb860b6308630632060b363b0
private theorem box12271_11_gram46_checked : box12271_11_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram46_run (by decide +kernel)

private def box12271_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram45_right.bind (run row12271Orientation.signs 8 0x213032102130321021303260605250b8))).map Grid.toRows)
private def box12271_11_gram47_run0 : Option (Grid 12) := box12271_11_gram47_run0Rows.map Grid.ofRows
private theorem box12271_11_gram47_run0_eq : (box12271_11_gram45_right.bind (run row12271Orientation.signs 8 0x213032102130321021303260605250b8)) = box12271_11_gram47_run0 := by decide +kernel

private theorem box12271_11_gram47_run : box12271_11_gram45_right.bind (run row12271Orientation.signs 8 0x213032102130321021303260605250b8) = box12271_11_gram47_run0 :=
  box12271_11_gram47_run0_eq

private def box12271_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram47_run0 0 0 3 11 (-112824669166867) false).map Grid.toRows)
private def box12271_11_gram47_left : Option (Grid 12) := box12271_11_gram47_leftRows.map Grid.ofRows
private theorem box12271_11_gram47_left_eq : splitChild? row12271Orientation.signs box12271_11_gram47_run0 0 0 3 11 (-112824669166867) false = box12271_11_gram47_left := by decide +kernel

private def box12271_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram47_run0 0 0 3 11 (-112824669166867) true).map Grid.toRows)
private def box12271_11_gram47_right : Option (Grid 12) := box12271_11_gram47_rightRows.map Grid.ofRows
private theorem box12271_11_gram47_right_eq : splitChild? row12271Orientation.signs box12271_11_gram47_run0 0 0 3 11 (-112824669166867) true = box12271_11_gram47_right := by decide +kernel

private def box12271_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram47_left.bind (run row12271Orientation.signs 20 0xb67161b0b190b1309130613090b6b193b1836052903165a791a4a9b3a5b3a17375b8a3b787b3a6b3))).map Grid.toRows)
private def box12271_11_gram48_run0 : Option (Grid 12) := box12271_11_gram48_run0Rows.map Grid.ofRows
private theorem box12271_11_gram48_run0_eq : (box12271_11_gram47_left.bind (run row12271Orientation.signs 20 0xb67161b0b190b1309130613090b6b193b1836052903165a791a4a9b3a5b3a17375b8a3b787b3a6b3)) = box12271_11_gram48_run0 := by decide +kernel

private theorem box12271_11_gram48_run : box12271_11_gram47_left.bind (run row12271Orientation.signs 20 0xb67161b0b190b1309130613090b6b193b1836052903165a791a4a9b3a5b3a17375b8a3b787b3a6b3) = box12271_11_gram48_run0 :=
  box12271_11_gram48_run0_eq

def box12271_11_gram48 : Tree 12 := .close 20 0xb67161b0b190b1309130613090b6b193b1836052903165a791a4a9b3a5b3a17375b8a3b787b3a6b3
private theorem box12271_11_gram48_checked : box12271_11_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram48_run (by decide +kernel)

private def box12271_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram47_right.bind (run row12271Orientation.signs 4 0x632060b363b03210))).map Grid.toRows)
private def box12271_11_gram49_run0 : Option (Grid 12) := box12271_11_gram49_run0Rows.map Grid.ofRows
private theorem box12271_11_gram49_run0_eq : (box12271_11_gram47_right.bind (run row12271Orientation.signs 4 0x632060b363b03210)) = box12271_11_gram49_run0 := by decide +kernel

private theorem box12271_11_gram49_run : box12271_11_gram47_right.bind (run row12271Orientation.signs 4 0x632060b363b03210) = box12271_11_gram49_run0 :=
  box12271_11_gram49_run0_eq

def box12271_11_gram49 : Tree 12 := .close 4 0x632060b363b03210
private theorem box12271_11_gram49_checked : box12271_11_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram49_run (by decide +kernel)

def box12271_11_gram47 : Tree 12 := .split 8 0x213032102130321021303260605250b8 3 11 (-112824669166867) box12271_11_gram48 box12271_11_gram49
private theorem box12271_11_gram47_checked : box12271_11_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram47_run box12271_11_gram47_left_eq box12271_11_gram47_right_eq box12271_11_gram48_checked box12271_11_gram49_checked

def box12271_11_gram45 : Tree 12 := .split 6 0x605265a7a5b353b8a3b7a6b3 0 11 (41791312739364) box12271_11_gram46 box12271_11_gram47
private theorem box12271_11_gram45_checked : box12271_11_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram45_run box12271_11_gram45_left_eq box12271_11_gram45_right_eq box12271_11_gram46_checked box12271_11_gram47_checked

private def box12271_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3))).map Grid.toRows)
private def box12271_11_gram50_run0 : Option (Grid 12) := box12271_11_gram50_run0Rows.map Grid.ofRows
private theorem box12271_11_gram50_run0_eq : (box12271_11_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3)) = box12271_11_gram50_run0 := by decide +kernel

private theorem box12271_11_gram50_run : box12271_11_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3) = box12271_11_gram50_run0 :=
  box12271_11_gram50_run0_eq

def box12271_11_gram50 : Tree 12 := .close 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3
private theorem box12271_11_gram50_checked : box12271_11_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram50_run (by decide +kernel)

def box12271_11_gram44 : Tree 12 := .split 1 0x50b8 3 11 (-94369190222217) box12271_11_gram45 box12271_11_gram50
private theorem box12271_11_gram44_checked : box12271_11_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram44_run box12271_11_gram44_left_eq box12271_11_gram44_right_eq box12271_11_gram45_checked box12271_11_gram50_checked

private def box12271_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram43_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_11_gram51_run0 : Option (Grid 12) := box12271_11_gram51_run0Rows.map Grid.ofRows
private theorem box12271_11_gram51_run0_eq : (box12271_11_gram43_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_11_gram51_run0 := by decide +kernel

private theorem box12271_11_gram51_run : box12271_11_gram43_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_11_gram51_run0 :=
  box12271_11_gram51_run0_eq

private def box12271_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram51_run0 0 0 3 11 (-94369190222217) false).map Grid.toRows)
private def box12271_11_gram51_left : Option (Grid 12) := box12271_11_gram51_leftRows.map Grid.ofRows
private theorem box12271_11_gram51_left_eq : splitChild? row12271Orientation.signs box12271_11_gram51_run0 0 0 3 11 (-94369190222217) false = box12271_11_gram51_left := by decide +kernel

private def box12271_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram51_run0 0 0 3 11 (-94369190222217) true).map Grid.toRows)
private def box12271_11_gram51_right : Option (Grid 12) := box12271_11_gram51_rightRows.map Grid.ofRows
private theorem box12271_11_gram51_right_eq : splitChild? row12271Orientation.signs box12271_11_gram51_run0 0 0 3 11 (-94369190222217) true = box12271_11_gram51_right := by decide +kernel

private def box12271_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram51_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_11_gram52_run0 : Option (Grid 12) := box12271_11_gram52_run0Rows.map Grid.ofRows
private theorem box12271_11_gram52_run0_eq : (box12271_11_gram51_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3)) = box12271_11_gram52_run0 := by decide +kernel

private theorem box12271_11_gram52_run : box12271_11_gram51_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3) = box12271_11_gram52_run0 :=
  box12271_11_gram52_run0_eq

private def box12271_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram52_run0 0 0 0 11 (89342684534319) false).map Grid.toRows)
private def box12271_11_gram52_left : Option (Grid 12) := box12271_11_gram52_leftRows.map Grid.ofRows
private theorem box12271_11_gram52_left_eq : splitChild? row12271Orientation.signs box12271_11_gram52_run0 0 0 0 11 (89342684534319) false = box12271_11_gram52_left := by decide +kernel

private def box12271_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram52_run0 0 0 0 11 (89342684534319) true).map Grid.toRows)
private def box12271_11_gram52_right : Option (Grid 12) := box12271_11_gram52_rightRows.map Grid.ofRows
private theorem box12271_11_gram52_right_eq : splitChild? row12271Orientation.signs box12271_11_gram52_run0 0 0 0 11 (89342684534319) true = box12271_11_gram52_right := by decide +kernel

private def box12271_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram52_left.bind (run row12271Orientation.signs 4 0x6052512050b8b130))).map Grid.toRows)
private def box12271_11_gram53_run0 : Option (Grid 12) := box12271_11_gram53_run0Rows.map Grid.ofRows
private theorem box12271_11_gram53_run0_eq : (box12271_11_gram52_left.bind (run row12271Orientation.signs 4 0x6052512050b8b130)) = box12271_11_gram53_run0 := by decide +kernel

private theorem box12271_11_gram53_run : box12271_11_gram52_left.bind (run row12271Orientation.signs 4 0x6052512050b8b130) = box12271_11_gram53_run0 :=
  box12271_11_gram53_run0_eq

private def box12271_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram53_run0 0 0 3 11 (-112824669166867) false).map Grid.toRows)
private def box12271_11_gram53_left : Option (Grid 12) := box12271_11_gram53_leftRows.map Grid.ofRows
private theorem box12271_11_gram53_left_eq : splitChild? row12271Orientation.signs box12271_11_gram53_run0 0 0 3 11 (-112824669166867) false = box12271_11_gram53_left := by decide +kernel

private def box12271_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram53_run0 0 0 3 11 (-112824669166867) true).map Grid.toRows)
private def box12271_11_gram53_right : Option (Grid 12) := box12271_11_gram53_rightRows.map Grid.ofRows
private theorem box12271_11_gram53_right_eq : splitChild? row12271Orientation.signs box12271_11_gram53_run0 0 0 3 11 (-112824669166867) true = box12271_11_gram53_right := by decide +kernel

private def box12271_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130))).map Grid.toRows)
private def box12271_11_gram54_run0 : Option (Grid 12) := box12271_11_gram54_run0Rows.map Grid.ofRows
private theorem box12271_11_gram54_run0_eq : (box12271_11_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130)) = box12271_11_gram54_run0 := by decide +kernel

private theorem box12271_11_gram54_run : box12271_11_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130) = box12271_11_gram54_run0 :=
  box12271_11_gram54_run0_eq

def box12271_11_gram54 : Tree 12 := .close 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130
private theorem box12271_11_gram54_checked : box12271_11_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram54_run (by decide +kernel)

private def box12271_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram53_right.bind (run row12271Orientation.signs 23 0x60737091903191b0b19790b691a4a9b397839083a17391636052613093b863b8a3b793b763b765a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_11_gram55_run0 : Option (Grid 12) := box12271_11_gram55_run0Rows.map Grid.ofRows
private theorem box12271_11_gram55_run0_eq : (box12271_11_gram53_right.bind (run row12271Orientation.signs 23 0x60737091903191b0b19790b691a4a9b397839083a17391636052613093b863b8a3b793b763b765a787b3a6b3a5b3)) = box12271_11_gram55_run0 := by decide +kernel

private theorem box12271_11_gram55_run : box12271_11_gram53_right.bind (run row12271Orientation.signs 23 0x60737091903191b0b19790b691a4a9b397839083a17391636052613093b863b8a3b793b763b765a787b3a6b3a5b3) = box12271_11_gram55_run0 :=
  box12271_11_gram55_run0_eq

def box12271_11_gram55 : Tree 12 := .close 23 0x60737091903191b0b19790b691a4a9b397839083a17391636052613093b863b8a3b793b763b765a787b3a6b3a5b3
private theorem box12271_11_gram55_checked : box12271_11_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram55_run (by decide +kernel)

def box12271_11_gram53 : Tree 12 := .split 4 0x6052512050b8b130 3 11 (-112824669166867) box12271_11_gram54 box12271_11_gram55
private theorem box12271_11_gram53_checked : box12271_11_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram53_run box12271_11_gram53_left_eq box12271_11_gram53_right_eq box12271_11_gram54_checked box12271_11_gram55_checked

private def box12271_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram52_right.bind (run row12271Orientation.signs 21 0x321021b932b892b682b591a4b253a15351b021b0b12032b5b285321082b521b05120b21050b8b130b120))).map Grid.toRows)
private def box12271_11_gram56_run0 : Option (Grid 12) := box12271_11_gram56_run0Rows.map Grid.ofRows
private theorem box12271_11_gram56_run0_eq : (box12271_11_gram52_right.bind (run row12271Orientation.signs 21 0x321021b932b892b682b591a4b253a15351b021b0b12032b5b285321082b521b05120b21050b8b130b120)) = box12271_11_gram56_run0 := by decide +kernel

private theorem box12271_11_gram56_run : box12271_11_gram52_right.bind (run row12271Orientation.signs 21 0x321021b932b892b682b591a4b253a15351b021b0b12032b5b285321082b521b05120b21050b8b130b120) = box12271_11_gram56_run0 :=
  box12271_11_gram56_run0_eq

def box12271_11_gram56 : Tree 12 := .close 21 0x321021b932b892b682b591a4b253a15351b021b0b12032b5b285321082b521b05120b21050b8b130b120
private theorem box12271_11_gram56_checked : box12271_11_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram56_run (by decide +kernel)

def box12271_11_gram52 : Tree 12 := .split 6 0x65a7a9b3a5b353b8a3b7a6b3 0 11 (89342684534319) box12271_11_gram53 box12271_11_gram56
private theorem box12271_11_gram52_checked : box12271_11_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram52_run box12271_11_gram52_left_eq box12271_11_gram52_right_eq box12271_11_gram53_checked box12271_11_gram56_checked

private def box12271_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_11_gram57_run0 : Option (Grid 12) := box12271_11_gram57_run0Rows.map Grid.ofRows
private theorem box12271_11_gram57_run0_eq : (box12271_11_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_11_gram57_run0 := by decide +kernel

private theorem box12271_11_gram57_run : box12271_11_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_11_gram57_run0 :=
  box12271_11_gram57_run0_eq

def box12271_11_gram57 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_11_gram57_checked : box12271_11_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram57_run (by decide +kernel)

def box12271_11_gram51 : Tree 12 := .split 1 0xb120 3 11 (-94369190222217) box12271_11_gram52 box12271_11_gram57
private theorem box12271_11_gram51_checked : box12271_11_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram51_run box12271_11_gram51_left_eq box12271_11_gram51_right_eq box12271_11_gram52_checked box12271_11_gram57_checked

def box12271_11_gram43 : Tree 12 := .split 5 0xb38693b863b893b763b7 0 11 (65566998636842) box12271_11_gram44 box12271_11_gram51
private theorem box12271_11_gram43_checked : box12271_11_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram43_run box12271_11_gram43_left_eq box12271_11_gram43_right_eq box12271_11_gram44_checked box12271_11_gram51_checked

def box12271_11_gram27 : Tree 12 := .split 0 0x0 3 11 (-131280148111517) box12271_11_gram28 box12271_11_gram43
private theorem box12271_11_gram27_checked : box12271_11_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram27_run box12271_11_gram27_left_eq box12271_11_gram27_right_eq box12271_11_gram28_checked box12271_11_gram43_checked

private def box12271_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram26_right.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b39783a183867390319170b31093b8a3b793b763b7b386b0868673903191708170b31070b993b893b763b7b08697808670b31070b997b890b860b890b687b0b120))).map Grid.toRows)
private def box12271_11_gram58_run0 : Option (Grid 12) := box12271_11_gram58_run0Rows.map Grid.ofRows
private theorem box12271_11_gram58_run0_eq : (box12271_11_gram26_right.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b39783a183867390319170b31093b8a3b793b763b7b386b0868673903191708170b31070b993b893b763b7b08697808670b31070b997b890b860b890b687b0b120)) = box12271_11_gram58_run0 := by decide +kernel

private def box12271_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram58_run0.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b3))).map Grid.toRows)
private def box12271_11_gram58_run32 : Option (Grid 12) := box12271_11_gram58_run32Rows.map Grid.ofRows
private theorem box12271_11_gram58_run32_eq : (box12271_11_gram58_run0.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b3)) = box12271_11_gram58_run32 := by decide +kernel

private def box12271_11_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram58_run32.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7))).map Grid.toRows)
private def box12271_11_gram58_run64 : Option (Grid 12) := box12271_11_gram58_run64Rows.map Grid.ofRows
private theorem box12271_11_gram58_run64_eq : (box12271_11_gram58_run32.bind (run row12271Orientation.signs 32 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7)) = box12271_11_gram58_run64 := by decide +kernel

private def box12271_11_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram58_run64.bind (run row12271Orientation.signs 1 0x3190))).map Grid.toRows)
private def box12271_11_gram58_run96 : Option (Grid 12) := box12271_11_gram58_run96Rows.map Grid.ofRows
private theorem box12271_11_gram58_run96_eq : (box12271_11_gram58_run64.bind (run row12271Orientation.signs 1 0x3190)) = box12271_11_gram58_run96 := by decide +kernel

private theorem box12271_11_gram58_run : box12271_11_gram26_right.bind (run row12271Orientation.signs 97 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b39783a183867390319170b31093b8a3b793b763b7b386b0868673903191708170b31070b993b893b763b7b08697808670b31070b997b890b860b890b687b0b120) = box12271_11_gram58_run96 :=
  run_from_eq row12271Orientation.signs 32 65 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b39783a183867390319170b31093b8a3b793b763b7b386b0868673903191708170b31070b993b893b763b7b08697808670b31070b997b890b860b890b687b0b120 box12271_11_gram58_run0_eq (run_from_eq row12271Orientation.signs 32 33 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b3 box12271_11_gram58_run32_eq (run_from_eq row12271Orientation.signs 32 1 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7 box12271_11_gram58_run64_eq (box12271_11_gram58_run96_eq)))

def box12271_11_gram58 : Tree 12 := .close 97 0x319093709710931070b991a4a9b3a183718390318790b980978091708170b310931070b993b8b098a3b793b791a4a18390318790978091708170b31070b9b098a9b7a3b7b38691a49783a18390319170817070b993b8a9b7a3b793b763b7b38691a49783a183903191708170b31070b993b8a9b7a3b793b763b7b386b08691a4a9b39783a183867390319170b31093b8a3b793b763b7b386b0868673903191708170b31070b993b893b763b7b08697808670b31070b997b890b860b890b687b0b120
private theorem box12271_11_gram58_checked : box12271_11_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram58_run (by decide +kernel)

def box12271_11_gram26 : Tree 12 := .split 1 0x90b8 0 11 (113118370431797) box12271_11_gram27 box12271_11_gram58
theorem box12271_11_gram26_checked : box12271_11_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram26_run box12271_11_gram26_left_eq box12271_11_gram26_right_eq box12271_11_gram27_checked box12271_11_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
