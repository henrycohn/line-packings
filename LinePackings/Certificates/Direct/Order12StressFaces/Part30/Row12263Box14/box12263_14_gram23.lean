module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box14.Bounds

/-! # Gram checks for row 12263 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_14_gram23_run : box12263_14_gram22_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram22_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram22_left

private def box12263_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram22_left 0 0 6 8 (-73916127129659) false).map Grid.toRows)
private def box12263_14_gram23_left : Option (Grid 12) := box12263_14_gram23_leftRows.map Grid.ofRows
private theorem box12263_14_gram23_left_eq : splitChild? row12263Orientation.signs box12263_14_gram22_left 0 0 6 8 (-73916127129659) false = box12263_14_gram23_left := by decide +kernel

private def box12263_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram22_left 0 0 6 8 (-73916127129659) true).map Grid.toRows)
private def box12263_14_gram23_right : Option (Grid 12) := box12263_14_gram23_rightRows.map Grid.ofRows
private theorem box12263_14_gram23_right_eq : splitChild? row12263Orientation.signs box12263_14_gram22_left 0 0 6 8 (-73916127129659) true = box12263_14_gram23_right := by decide +kernel

private theorem box12263_14_gram24_run : box12263_14_gram23_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram23_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram23_left

private def box12263_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram23_left 0 0 8 11 (-164191656871557) false).map Grid.toRows)
private def box12263_14_gram24_left : Option (Grid 12) := box12263_14_gram24_leftRows.map Grid.ofRows
private theorem box12263_14_gram24_left_eq : splitChild? row12263Orientation.signs box12263_14_gram23_left 0 0 8 11 (-164191656871557) false = box12263_14_gram24_left := by decide +kernel

private def box12263_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram23_left 0 0 8 11 (-164191656871557) true).map Grid.toRows)
private def box12263_14_gram24_right : Option (Grid 12) := box12263_14_gram24_rightRows.map Grid.ofRows
private theorem box12263_14_gram24_right_eq : splitChild? row12263Orientation.signs box12263_14_gram23_left 0 0 8 11 (-164191656871557) true = box12263_14_gram24_right := by decide +kernel

private theorem box12263_14_gram25_run : box12263_14_gram24_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram24_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram24_left

private def box12263_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram24_left 0 0 6 8 (-96485009565134) false).map Grid.toRows)
private def box12263_14_gram25_left : Option (Grid 12) := box12263_14_gram25_leftRows.map Grid.ofRows
private theorem box12263_14_gram25_left_eq : splitChild? row12263Orientation.signs box12263_14_gram24_left 0 0 6 8 (-96485009565134) false = box12263_14_gram25_left := by decide +kernel

private def box12263_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram24_left 0 0 6 8 (-96485009565134) true).map Grid.toRows)
private def box12263_14_gram25_right : Option (Grid 12) := box12263_14_gram25_rightRows.map Grid.ofRows
private theorem box12263_14_gram25_right_eq : splitChild? row12263Orientation.signs box12263_14_gram24_left 0 0 6 8 (-96485009565134) true = box12263_14_gram25_right := by decide +kernel

private theorem box12263_14_gram26_run : box12263_14_gram25_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram25_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram25_left

private def box12263_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram25_left 0 0 8 11 (-186760539307032) false).map Grid.toRows)
private def box12263_14_gram26_left : Option (Grid 12) := box12263_14_gram26_leftRows.map Grid.ofRows
private theorem box12263_14_gram26_left_eq : splitChild? row12263Orientation.signs box12263_14_gram25_left 0 0 8 11 (-186760539307032) false = box12263_14_gram26_left := by decide +kernel

private def box12263_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram25_left 0 0 8 11 (-186760539307032) true).map Grid.toRows)
private def box12263_14_gram26_right : Option (Grid 12) := box12263_14_gram26_rightRows.map Grid.ofRows
private theorem box12263_14_gram26_right_eq : splitChild? row12263Orientation.signs box12263_14_gram25_left 0 0 8 11 (-186760539307032) true = box12263_14_gram26_right := by decide +kernel

private def box12263_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram26_left.bind (run row12263Orientation.signs 11 0xa27675b872b682b5b2857296928682b5b28587b682b6))).map Grid.toRows)
private def box12263_14_gram27_run0 : Option (Grid 12) := box12263_14_gram27_run0Rows.map Grid.ofRows
private theorem box12263_14_gram27_run0_eq : (box12263_14_gram26_left.bind (run row12263Orientation.signs 11 0xa27675b872b682b5b2857296928682b5b28587b682b6)) = box12263_14_gram27_run0 := by decide +kernel

private theorem box12263_14_gram27_run : box12263_14_gram26_left.bind (run row12263Orientation.signs 11 0xa27675b872b682b5b2857296928682b5b28587b682b6) = box12263_14_gram27_run0 :=
  box12263_14_gram27_run0_eq

private def box12263_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram27_run0 0 0 6 8 (-107769450782871) false).map Grid.toRows)
private def box12263_14_gram27_left : Option (Grid 12) := box12263_14_gram27_leftRows.map Grid.ofRows
private theorem box12263_14_gram27_left_eq : splitChild? row12263Orientation.signs box12263_14_gram27_run0 0 0 6 8 (-107769450782871) false = box12263_14_gram27_left := by decide +kernel

private def box12263_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram27_run0 0 0 6 8 (-107769450782871) true).map Grid.toRows)
private def box12263_14_gram27_right : Option (Grid 12) := box12263_14_gram27_rightRows.map Grid.ofRows
private theorem box12263_14_gram27_right_eq : splitChild? row12263Orientation.signs box12263_14_gram27_run0 0 0 6 8 (-107769450782871) true = box12263_14_gram27_right := by decide +kernel

private def box12263_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram27_left.bind (run row12263Orientation.signs 15 0x3120219772b6b28591a47194a1838173a8639172a962a8b687b682b69286))).map Grid.toRows)
private def box12263_14_gram28_run0 : Option (Grid 12) := box12263_14_gram28_run0Rows.map Grid.ofRows
private theorem box12263_14_gram28_run0_eq : (box12263_14_gram27_left.bind (run row12263Orientation.signs 15 0x3120219772b6b28591a47194a1838173a8639172a962a8b687b682b69286)) = box12263_14_gram28_run0 := by decide +kernel

private theorem box12263_14_gram28_run : box12263_14_gram27_left.bind (run row12263Orientation.signs 15 0x3120219772b6b28591a47194a1838173a8639172a962a8b687b682b69286) = box12263_14_gram28_run0 :=
  box12263_14_gram28_run0_eq

def box12263_14_gram28 : Tree 12 := .close 15 0x3120219772b6b28591a47194a1838173a8639172a962a8b687b682b69286
private theorem box12263_14_gram28_checked : box12263_14_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram28_run (by decide +kernel)

private def box12263_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram27_right.bind (run row12263Orientation.signs 18 0x219772b6b28571949174917221303210219791a4a1838173a962a8b7a8b687b6928687b5))).map Grid.toRows)
private def box12263_14_gram29_run0 : Option (Grid 12) := box12263_14_gram29_run0Rows.map Grid.ofRows
private theorem box12263_14_gram29_run0_eq : (box12263_14_gram27_right.bind (run row12263Orientation.signs 18 0x219772b6b28571949174917221303210219791a4a1838173a962a8b7a8b687b6928687b5)) = box12263_14_gram29_run0 := by decide +kernel

private theorem box12263_14_gram29_run : box12263_14_gram27_right.bind (run row12263Orientation.signs 18 0x219772b6b28571949174917221303210219791a4a1838173a962a8b7a8b687b6928687b5) = box12263_14_gram29_run0 :=
  box12263_14_gram29_run0_eq

def box12263_14_gram29 : Tree 12 := .close 18 0x219772b6b28571949174917221303210219791a4a1838173a962a8b7a8b687b6928687b5
private theorem box12263_14_gram29_checked : box12263_14_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram29_run (by decide +kernel)

def box12263_14_gram27 : Tree 12 := .split 11 0xa27675b872b682b5b2857296928682b5b28587b682b6 6 8 (-107769450782871) box12263_14_gram28 box12263_14_gram29
private theorem box12263_14_gram27_checked : box12263_14_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram27_run box12263_14_gram27_left_eq box12263_14_gram27_right_eq box12263_14_gram28_checked box12263_14_gram29_checked

private def box12263_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_14_gram30_run0 : Option (Grid 12) := box12263_14_gram30_run0Rows.map Grid.ofRows
private theorem box12263_14_gram30_run0_eq : (box12263_14_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_14_gram30_run0 := by decide +kernel

private theorem box12263_14_gram30_run : box12263_14_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_14_gram30_run0 :=
  box12263_14_gram30_run0_eq

private def box12263_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram30_run0 0 0 8 11 (-175476098089295) false).map Grid.toRows)
private def box12263_14_gram30_left : Option (Grid 12) := box12263_14_gram30_leftRows.map Grid.ofRows
private theorem box12263_14_gram30_left_eq : splitChild? row12263Orientation.signs box12263_14_gram30_run0 0 0 8 11 (-175476098089295) false = box12263_14_gram30_left := by decide +kernel

private def box12263_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram30_run0 0 0 8 11 (-175476098089295) true).map Grid.toRows)
private def box12263_14_gram30_right : Option (Grid 12) := box12263_14_gram30_rightRows.map Grid.ofRows
private theorem box12263_14_gram30_right_eq : splitChild? row12263Orientation.signs box12263_14_gram30_run0 0 0 8 11 (-175476098089295) true = box12263_14_gram30_right := by decide +kernel

private def box12263_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram30_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12263_14_gram31_run0 : Option (Grid 12) := box12263_14_gram31_run0Rows.map Grid.ofRows
private theorem box12263_14_gram31_run0_eq : (box12263_14_gram30_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6)) = box12263_14_gram31_run0 := by decide +kernel

private theorem box12263_14_gram31_run : box12263_14_gram30_left.bind (run row12263Orientation.signs 3 0x82b5b28582b6) = box12263_14_gram31_run0 :=
  box12263_14_gram31_run0_eq

private def box12263_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram31_run0 0 0 6 8 (-107769450782871) false).map Grid.toRows)
private def box12263_14_gram31_left : Option (Grid 12) := box12263_14_gram31_leftRows.map Grid.ofRows
private theorem box12263_14_gram31_left_eq : splitChild? row12263Orientation.signs box12263_14_gram31_run0 0 0 6 8 (-107769450782871) false = box12263_14_gram31_left := by decide +kernel

private def box12263_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram31_run0 0 0 6 8 (-107769450782871) true).map Grid.toRows)
private def box12263_14_gram31_right : Option (Grid 12) := box12263_14_gram31_rightRows.map Grid.ofRows
private theorem box12263_14_gram31_right_eq : splitChild? row12263Orientation.signs box12263_14_gram31_run0 0 0 6 8 (-107769450782871) true = box12263_14_gram31_right := by decide +kernel

private def box12263_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram31_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9a697a6a986928682b5b28591a4b183a1838173a982a3b7b387a8b687b682b6b9869286))).map Grid.toRows)
private def box12263_14_gram32_run0 : Option (Grid 12) := box12263_14_gram32_run0Rows.map Grid.ofRows
private theorem box12263_14_gram32_run0_eq : (box12263_14_gram31_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9a697a6a986928682b5b28591a4b183a1838173a982a3b7b387a8b687b682b6b9869286)) = box12263_14_gram32_run0 := by decide +kernel

private theorem box12263_14_gram32_run : box12263_14_gram31_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9a697a6a986928682b5b28591a4b183a1838173a982a3b7b387a8b687b682b6b9869286) = box12263_14_gram32_run0 :=
  box12263_14_gram32_run0_eq

def box12263_14_gram32 : Tree 12 := .close 21 0x312021b9b197b9a697a6a986928682b5b28591a4b183a1838173a982a3b7b387a8b687b682b6b9869286
private theorem box12263_14_gram32_checked : box12263_14_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram32_run (by decide +kernel)

private def box12263_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram31_right.bind (run row12263Orientation.signs 20 0x312032a8219772b697a67296a9869286b285826591a4a1838173a98265b8a3b7b387a8b687b69286))).map Grid.toRows)
private def box12263_14_gram33_run0 : Option (Grid 12) := box12263_14_gram33_run0Rows.map Grid.ofRows
private theorem box12263_14_gram33_run0_eq : (box12263_14_gram31_right.bind (run row12263Orientation.signs 20 0x312032a8219772b697a67296a9869286b285826591a4a1838173a98265b8a3b7b387a8b687b69286)) = box12263_14_gram33_run0 := by decide +kernel

private theorem box12263_14_gram33_run : box12263_14_gram31_right.bind (run row12263Orientation.signs 20 0x312032a8219772b697a67296a9869286b285826591a4a1838173a98265b8a3b7b387a8b687b69286) = box12263_14_gram33_run0 :=
  box12263_14_gram33_run0_eq

def box12263_14_gram33 : Tree 12 := .close 20 0x312032a8219772b697a67296a9869286b285826591a4a1838173a98265b8a3b7b387a8b687b69286
private theorem box12263_14_gram33_checked : box12263_14_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram33_run (by decide +kernel)

def box12263_14_gram31 : Tree 12 := .split 3 0x82b5b28582b6 6 8 (-107769450782871) box12263_14_gram32 box12263_14_gram33
private theorem box12263_14_gram31_checked : box12263_14_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram31_run box12263_14_gram31_left_eq box12263_14_gram31_right_eq box12263_14_gram32_checked box12263_14_gram33_checked

private def box12263_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram30_right.bind (run row12263Orientation.signs 4 0xb183817365b8b387))).map Grid.toRows)
private def box12263_14_gram34_run0 : Option (Grid 12) := box12263_14_gram34_run0Rows.map Grid.ofRows
private theorem box12263_14_gram34_run0_eq : (box12263_14_gram30_right.bind (run row12263Orientation.signs 4 0xb183817365b8b387)) = box12263_14_gram34_run0 := by decide +kernel

private theorem box12263_14_gram34_run : box12263_14_gram30_right.bind (run row12263Orientation.signs 4 0xb183817365b8b387) = box12263_14_gram34_run0 :=
  box12263_14_gram34_run0_eq

private def box12263_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram34_run0 0 0 6 8 (-107769450782871) false).map Grid.toRows)
private def box12263_14_gram34_left : Option (Grid 12) := box12263_14_gram34_leftRows.map Grid.ofRows
private theorem box12263_14_gram34_left_eq : splitChild? row12263Orientation.signs box12263_14_gram34_run0 0 0 6 8 (-107769450782871) false = box12263_14_gram34_left := by decide +kernel

private def box12263_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram34_run0 0 0 6 8 (-107769450782871) true).map Grid.toRows)
private def box12263_14_gram34_right : Option (Grid 12) := box12263_14_gram34_rightRows.map Grid.ofRows
private theorem box12263_14_gram34_right_eq : splitChild? row12263Orientation.signs box12263_14_gram34_run0 0 0 6 8 (-107769450782871) true = box12263_14_gram34_right := by decide +kernel

private def box12263_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram34_left.bind (run row12263Orientation.signs 26 0x312021b932a8b19797b691b6b9869286b985b285826591a4b183a1838173617365b8a3b763b761b7b387b187a8b687b682b69586))).map Grid.toRows)
private def box12263_14_gram35_run0 : Option (Grid 12) := box12263_14_gram35_run0Rows.map Grid.ofRows
private theorem box12263_14_gram35_run0_eq : (box12263_14_gram34_left.bind (run row12263Orientation.signs 26 0x312021b932a8b19797b691b6b9869286b985b285826591a4b183a1838173617365b8a3b763b761b7b387b187a8b687b682b69586)) = box12263_14_gram35_run0 := by decide +kernel

private theorem box12263_14_gram35_run : box12263_14_gram34_left.bind (run row12263Orientation.signs 26 0x312021b932a8b19797b691b6b9869286b985b285826591a4b183a1838173617365b8a3b763b761b7b387b187a8b687b682b69586) = box12263_14_gram35_run0 :=
  box12263_14_gram35_run0_eq

def box12263_14_gram35 : Tree 12 := .close 26 0x312021b932a8b19797b691b6b9869286b985b285826591a4b183a1838173617365b8a3b763b761b7b387b187a8b687b682b69586
private theorem box12263_14_gram35_checked : box12263_14_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram35_run (by decide +kernel)

private def box12263_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram34_right.bind (run row12263Orientation.signs 21 0x312021b932a8b197b9a6a986b2869286826591a4b183a1838173a98265b8a3b7b387a8b687b692868265))).map Grid.toRows)
private def box12263_14_gram36_run0 : Option (Grid 12) := box12263_14_gram36_run0Rows.map Grid.ofRows
private theorem box12263_14_gram36_run0_eq : (box12263_14_gram34_right.bind (run row12263Orientation.signs 21 0x312021b932a8b197b9a6a986b2869286826591a4b183a1838173a98265b8a3b7b387a8b687b692868265)) = box12263_14_gram36_run0 := by decide +kernel

private theorem box12263_14_gram36_run : box12263_14_gram34_right.bind (run row12263Orientation.signs 21 0x312021b932a8b197b9a6a986b2869286826591a4b183a1838173a98265b8a3b7b387a8b687b692868265) = box12263_14_gram36_run0 :=
  box12263_14_gram36_run0_eq

def box12263_14_gram36 : Tree 12 := .close 21 0x312021b932a8b197b9a6a986b2869286826591a4b183a1838173a98265b8a3b7b387a8b687b692868265
private theorem box12263_14_gram36_checked : box12263_14_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram36_run (by decide +kernel)

def box12263_14_gram34 : Tree 12 := .split 4 0xb183817365b8b387 6 8 (-107769450782871) box12263_14_gram35 box12263_14_gram36
private theorem box12263_14_gram34_checked : box12263_14_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram34_run box12263_14_gram34_left_eq box12263_14_gram34_right_eq box12263_14_gram35_checked box12263_14_gram36_checked

def box12263_14_gram30 : Tree 12 := .split 2 0xa8b787b6 8 11 (-175476098089295) box12263_14_gram31 box12263_14_gram34
private theorem box12263_14_gram30_checked : box12263_14_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram30_run box12263_14_gram30_left_eq box12263_14_gram30_right_eq box12263_14_gram31_checked box12263_14_gram34_checked

def box12263_14_gram26 : Tree 12 := .split 0 0x0 8 11 (-186760539307032) box12263_14_gram27 box12263_14_gram30
private theorem box12263_14_gram26_checked : box12263_14_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram26_run box12263_14_gram26_left_eq box12263_14_gram26_right_eq box12263_14_gram27_checked box12263_14_gram30_checked

private theorem box12263_14_gram37_run : box12263_14_gram25_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram25_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram25_right

private def box12263_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram25_right 0 0 8 11 (-186760539307032) false).map Grid.toRows)
private def box12263_14_gram37_left : Option (Grid 12) := box12263_14_gram37_leftRows.map Grid.ofRows
private theorem box12263_14_gram37_left_eq : splitChild? row12263Orientation.signs box12263_14_gram25_right 0 0 8 11 (-186760539307032) false = box12263_14_gram37_left := by decide +kernel

private def box12263_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram25_right 0 0 8 11 (-186760539307032) true).map Grid.toRows)
private def box12263_14_gram37_right : Option (Grid 12) := box12263_14_gram37_rightRows.map Grid.ofRows
private theorem box12263_14_gram37_right_eq : splitChild? row12263Orientation.signs box12263_14_gram25_right 0 0 8 11 (-186760539307032) true = box12263_14_gram37_right := by decide +kernel

private def box12263_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram37_left.bind (run row12263Orientation.signs 2 0x75b665b8))).map Grid.toRows)
private def box12263_14_gram38_run0 : Option (Grid 12) := box12263_14_gram38_run0Rows.map Grid.ofRows
private theorem box12263_14_gram38_run0_eq : (box12263_14_gram37_left.bind (run row12263Orientation.signs 2 0x75b665b8)) = box12263_14_gram38_run0 := by decide +kernel

private theorem box12263_14_gram38_run : box12263_14_gram37_left.bind (run row12263Orientation.signs 2 0x75b665b8) = box12263_14_gram38_run0 :=
  box12263_14_gram38_run0_eq

private def box12263_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram38_run0 0 0 6 8 (-85200568347397) false).map Grid.toRows)
private def box12263_14_gram38_left : Option (Grid 12) := box12263_14_gram38_leftRows.map Grid.ofRows
private theorem box12263_14_gram38_left_eq : splitChild? row12263Orientation.signs box12263_14_gram38_run0 0 0 6 8 (-85200568347397) false = box12263_14_gram38_left := by decide +kernel

private def box12263_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram38_run0 0 0 6 8 (-85200568347397) true).map Grid.toRows)
private def box12263_14_gram38_right : Option (Grid 12) := box12263_14_gram38_rightRows.map Grid.ofRows
private theorem box12263_14_gram38_right_eq : splitChild? row12263Orientation.signs box12263_14_gram38_run0 0 0 6 8 (-85200568347397) true = box12263_14_gram38_right := by decide +kernel

private def box12263_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5))).map Grid.toRows)
private def box12263_14_gram39_run0 : Option (Grid 12) := box12263_14_gram39_run0Rows.map Grid.ofRows
private theorem box12263_14_gram39_run0_eq : (box12263_14_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5)) = box12263_14_gram39_run0 := by decide +kernel

private theorem box12263_14_gram39_run : box12263_14_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5) = box12263_14_gram39_run0 :=
  box12263_14_gram39_run0_eq

private def box12263_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram39_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram39_left : Option (Grid 12) := box12263_14_gram39_leftRows.map Grid.ofRows
private theorem box12263_14_gram39_left_eq : splitChild? row12263Orientation.signs box12263_14_gram39_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram39_left := by decide +kernel

private def box12263_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram39_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram39_right : Option (Grid 12) := box12263_14_gram39_rightRows.map Grid.ofRows
private theorem box12263_14_gram39_right_eq : splitChild? row12263Orientation.signs box12263_14_gram39_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram39_right := by decide +kernel

private def box12263_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram39_left.bind (run row12263Orientation.signs 22 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b692b682b6b98682b5b285))).map Grid.toRows)
private def box12263_14_gram40_run0 : Option (Grid 12) := box12263_14_gram40_run0Rows.map Grid.ofRows
private theorem box12263_14_gram40_run0_eq : (box12263_14_gram39_left.bind (run row12263Orientation.signs 22 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b692b682b6b98682b5b285)) = box12263_14_gram40_run0 := by decide +kernel

private theorem box12263_14_gram40_run : box12263_14_gram39_left.bind (run row12263Orientation.signs 22 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b692b682b6b98682b5b285) = box12263_14_gram40_run0 :=
  box12263_14_gram40_run0_eq

def box12263_14_gram40 : Tree 12 := .close 22 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a3b7b387a8b687b692b682b6b98682b5b285
private theorem box12263_14_gram40_checked : box12263_14_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram40_run (by decide +kernel)

private def box12263_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram39_right.bind (run row12263Orientation.signs 15 0x21979174213032a872969286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_14_gram41_run0 : Option (Grid 12) := box12263_14_gram41_run0Rows.map Grid.ofRows
private theorem box12263_14_gram41_run0_eq : (box12263_14_gram39_right.bind (run row12263Orientation.signs 15 0x21979174213032a872969286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_14_gram41_run0 := by decide +kernel

private theorem box12263_14_gram41_run : box12263_14_gram39_right.bind (run row12263Orientation.signs 15 0x21979174213032a872969286826591a4a183817365b8a3b7b387a8b687b6) = box12263_14_gram41_run0 :=
  box12263_14_gram41_run0_eq

def box12263_14_gram41 : Tree 12 := .close 15 0x21979174213032a872969286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_14_gram41_checked : box12263_14_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram41_run (by decide +kernel)

def box12263_14_gram39 : Tree 12 := .split 4 0xa8b787b682b687b5 8 11 (-198044980524769) box12263_14_gram40 box12263_14_gram41
private theorem box12263_14_gram39_checked : box12263_14_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram39_run box12263_14_gram39_left_eq box12263_14_gram39_right_eq box12263_14_gram40_checked box12263_14_gram41_checked

private def box12263_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5))).map Grid.toRows)
private def box12263_14_gram42_run0 : Option (Grid 12) := box12263_14_gram42_run0Rows.map Grid.ofRows
private theorem box12263_14_gram42_run0_eq : (box12263_14_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5)) = box12263_14_gram42_run0 := by decide +kernel

private theorem box12263_14_gram42_run : box12263_14_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5) = box12263_14_gram42_run0 :=
  box12263_14_gram42_run0_eq

private def box12263_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram42_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram42_left : Option (Grid 12) := box12263_14_gram42_leftRows.map Grid.ofRows
private theorem box12263_14_gram42_left_eq : splitChild? row12263Orientation.signs box12263_14_gram42_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram42_left := by decide +kernel

private def box12263_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram42_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram42_right : Option (Grid 12) := box12263_14_gram42_rightRows.map Grid.ofRows
private theorem box12263_14_gram42_right_eq : splitChild? row12263Orientation.signs box12263_14_gram42_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram42_right := by decide +kernel

private def box12263_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram42_left.bind (run row12263Orientation.signs 14 0x31202197917432a89286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_14_gram43_run0 : Option (Grid 12) := box12263_14_gram43_run0Rows.map Grid.ofRows
private theorem box12263_14_gram43_run0_eq : (box12263_14_gram42_left.bind (run row12263Orientation.signs 14 0x31202197917432a89286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_14_gram43_run0 := by decide +kernel

private theorem box12263_14_gram43_run : box12263_14_gram42_left.bind (run row12263Orientation.signs 14 0x31202197917432a89286826591a4a183817365b8a3b7b387a8b687b6) = box12263_14_gram43_run0 :=
  box12263_14_gram43_run0_eq

def box12263_14_gram43 : Tree 12 := .close 14 0x31202197917432a89286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_14_gram43_checked : box12263_14_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram43_run (by decide +kernel)

private def box12263_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram42_right.bind (run row12263Orientation.signs 14 0x21979174213032a89286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_14_gram44_run0 : Option (Grid 12) := box12263_14_gram44_run0Rows.map Grid.ofRows
private theorem box12263_14_gram44_run0_eq : (box12263_14_gram42_right.bind (run row12263Orientation.signs 14 0x21979174213032a89286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_14_gram44_run0 := by decide +kernel

private theorem box12263_14_gram44_run : box12263_14_gram42_right.bind (run row12263Orientation.signs 14 0x21979174213032a89286826591a4a183817365b8a3b7b387a8b687b6) = box12263_14_gram44_run0 :=
  box12263_14_gram44_run0_eq

def box12263_14_gram44 : Tree 12 := .close 14 0x21979174213032a89286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_14_gram44_checked : box12263_14_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram44_run (by decide +kernel)

def box12263_14_gram42 : Tree 12 := .split 3 0xa8b787b687b5 8 11 (-198044980524769) box12263_14_gram43 box12263_14_gram44
private theorem box12263_14_gram42_checked : box12263_14_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram42_run box12263_14_gram42_left_eq box12263_14_gram42_right_eq box12263_14_gram43_checked box12263_14_gram44_checked

def box12263_14_gram38 : Tree 12 := .split 2 0x75b665b8 6 8 (-85200568347397) box12263_14_gram39 box12263_14_gram42
private theorem box12263_14_gram38_checked : box12263_14_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram38_run box12263_14_gram38_left_eq box12263_14_gram38_right_eq box12263_14_gram39_checked box12263_14_gram42_checked

private theorem box12263_14_gram45_run : box12263_14_gram37_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram37_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram37_right

private def box12263_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram37_right 0 0 6 8 (-85200568347397) false).map Grid.toRows)
private def box12263_14_gram45_left : Option (Grid 12) := box12263_14_gram45_leftRows.map Grid.ofRows
private theorem box12263_14_gram45_left_eq : splitChild? row12263Orientation.signs box12263_14_gram37_right 0 0 6 8 (-85200568347397) false = box12263_14_gram45_left := by decide +kernel

private def box12263_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram37_right 0 0 6 8 (-85200568347397) true).map Grid.toRows)
private def box12263_14_gram45_right : Option (Grid 12) := box12263_14_gram45_rightRows.map Grid.ofRows
private theorem box12263_14_gram45_right_eq : splitChild? row12263Orientation.signs box12263_14_gram37_right 0 0 6 8 (-85200568347397) true = box12263_14_gram45_right := by decide +kernel

private def box12263_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram45_left.bind (run row12263Orientation.signs 25 0x312021b9b197b1866194917464bab49791a464a9a9b797b6b296b986928682b5b985b2969586928682b5b183817365b887b6))).map Grid.toRows)
private def box12263_14_gram46_run0 : Option (Grid 12) := box12263_14_gram46_run0Rows.map Grid.ofRows
private theorem box12263_14_gram46_run0_eq : (box12263_14_gram45_left.bind (run row12263Orientation.signs 25 0x312021b9b197b1866194917464bab49791a464a9a9b797b6b296b986928682b5b985b2969586928682b5b183817365b887b6)) = box12263_14_gram46_run0 := by decide +kernel

private theorem box12263_14_gram46_run : box12263_14_gram45_left.bind (run row12263Orientation.signs 25 0x312021b9b197b1866194917464bab49791a464a9a9b797b6b296b986928682b5b985b2969586928682b5b183817365b887b6) = box12263_14_gram46_run0 :=
  box12263_14_gram46_run0_eq

def box12263_14_gram46 : Tree 12 := .close 25 0x312021b9b197b1866194917464bab49791a464a9a9b797b6b296b986928682b5b985b2969586928682b5b183817365b887b6
private theorem box12263_14_gram46_checked : box12263_14_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram46_run (by decide +kernel)

private def box12263_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram45_right.bind (run row12263Orientation.signs 17 0x972121303210219797a672969174a9b691a4a9b7b9869286b985958682b5b2a565b8))).map Grid.toRows)
private def box12263_14_gram47_run0 : Option (Grid 12) := box12263_14_gram47_run0Rows.map Grid.ofRows
private theorem box12263_14_gram47_run0_eq : (box12263_14_gram45_right.bind (run row12263Orientation.signs 17 0x972121303210219797a672969174a9b691a4a9b7b9869286b985958682b5b2a565b8)) = box12263_14_gram47_run0 := by decide +kernel

private theorem box12263_14_gram47_run : box12263_14_gram45_right.bind (run row12263Orientation.signs 17 0x972121303210219797a672969174a9b691a4a9b7b9869286b985958682b5b2a565b8) = box12263_14_gram47_run0 :=
  box12263_14_gram47_run0_eq

def box12263_14_gram47 : Tree 12 := .close 17 0x972121303210219797a672969174a9b691a4a9b7b9869286b985958682b5b2a565b8
private theorem box12263_14_gram47_checked : box12263_14_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram47_run (by decide +kernel)

def box12263_14_gram45 : Tree 12 := .split 0 0x0 6 8 (-85200568347397) box12263_14_gram46 box12263_14_gram47
private theorem box12263_14_gram45_checked : box12263_14_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram45_run box12263_14_gram45_left_eq box12263_14_gram45_right_eq box12263_14_gram46_checked box12263_14_gram47_checked

def box12263_14_gram37 : Tree 12 := .split 0 0x0 8 11 (-186760539307032) box12263_14_gram38 box12263_14_gram45
private theorem box12263_14_gram37_checked : box12263_14_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram37_run box12263_14_gram37_left_eq box12263_14_gram37_right_eq box12263_14_gram38_checked box12263_14_gram45_checked

def box12263_14_gram25 : Tree 12 := .split 0 0x0 6 8 (-96485009565134) box12263_14_gram26 box12263_14_gram37
private theorem box12263_14_gram25_checked : box12263_14_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram25_run box12263_14_gram25_left_eq box12263_14_gram25_right_eq box12263_14_gram26_checked box12263_14_gram37_checked

private theorem box12263_14_gram48_run : box12263_14_gram24_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram24_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram24_right

private def box12263_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram24_right 0 0 6 8 (-96485009565134) false).map Grid.toRows)
private def box12263_14_gram48_left : Option (Grid 12) := box12263_14_gram48_leftRows.map Grid.ofRows
private theorem box12263_14_gram48_left_eq : splitChild? row12263Orientation.signs box12263_14_gram24_right 0 0 6 8 (-96485009565134) false = box12263_14_gram48_left := by decide +kernel

private def box12263_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram24_right 0 0 6 8 (-96485009565134) true).map Grid.toRows)
private def box12263_14_gram48_right : Option (Grid 12) := box12263_14_gram48_rightRows.map Grid.ofRows
private theorem box12263_14_gram48_right_eq : splitChild? row12263Orientation.signs box12263_14_gram24_right 0 0 6 8 (-96485009565134) true = box12263_14_gram48_right := by decide +kernel

private theorem box12263_14_gram49_run : box12263_14_gram48_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram48_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram48_left

private def box12263_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram48_left 0 0 8 11 (-141622774436083) false).map Grid.toRows)
private def box12263_14_gram49_left : Option (Grid 12) := box12263_14_gram49_leftRows.map Grid.ofRows
private theorem box12263_14_gram49_left_eq : splitChild? row12263Orientation.signs box12263_14_gram48_left 0 0 8 11 (-141622774436083) false = box12263_14_gram49_left := by decide +kernel

private def box12263_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram48_left 0 0 8 11 (-141622774436083) true).map Grid.toRows)
private def box12263_14_gram49_right : Option (Grid 12) := box12263_14_gram49_rightRows.map Grid.ofRows
private theorem box12263_14_gram49_right_eq : splitChild? row12263Orientation.signs box12263_14_gram48_left 0 0 8 11 (-141622774436083) true = box12263_14_gram49_right := by decide +kernel

private def box12263_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6))).map Grid.toRows)
private def box12263_14_gram50_run0 : Option (Grid 12) := box12263_14_gram50_run0Rows.map Grid.ofRows
private theorem box12263_14_gram50_run0_eq : (box12263_14_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6)) = box12263_14_gram50_run0 := by decide +kernel

private theorem box12263_14_gram50_run : box12263_14_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6) = box12263_14_gram50_run0 :=
  box12263_14_gram50_run0_eq

private def box12263_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram50_run0 0 0 6 8 (-107769450782871) false).map Grid.toRows)
private def box12263_14_gram50_left : Option (Grid 12) := box12263_14_gram50_leftRows.map Grid.ofRows
private theorem box12263_14_gram50_left_eq : splitChild? row12263Orientation.signs box12263_14_gram50_run0 0 0 6 8 (-107769450782871) false = box12263_14_gram50_left := by decide +kernel

private def box12263_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram50_run0 0 0 6 8 (-107769450782871) true).map Grid.toRows)
private def box12263_14_gram50_right : Option (Grid 12) := box12263_14_gram50_rightRows.map Grid.ofRows
private theorem box12263_14_gram50_right_eq : splitChild? row12263Orientation.signs box12263_14_gram50_run0 0 0 6 8 (-107769450782871) true = box12263_14_gram50_right := by decide +kernel

private def box12263_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b49797b6b986b9859587b38787b69586))).map Grid.toRows)
private def box12263_14_gram51_run0 : Option (Grid 12) := box12263_14_gram51_run0Rows.map Grid.ofRows
private theorem box12263_14_gram51_run0_eq : (box12263_14_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b49797b6b986b9859587b38787b69586)) = box12263_14_gram51_run0 := by decide +kernel

private theorem box12263_14_gram51_run : box12263_14_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b49797b6b986b9859587b38787b69586) = box12263_14_gram51_run0 :=
  box12263_14_gram51_run0_eq

def box12263_14_gram51 : Tree 12 := .close 13 0x91749183817374ba93b7b49797b6b986b9859587b38787b69586
private theorem box12263_14_gram51_checked : box12263_14_gram51.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram51_run (by decide +kernel)

private def box12263_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram50_right.bind (run row12263Orientation.signs 23 0x217671946194917491838173617374ba64ba93b763b7b497b38797b687b6b8967296b9869286b985826565b89586))).map Grid.toRows)
private def box12263_14_gram52_run0 : Option (Grid 12) := box12263_14_gram52_run0Rows.map Grid.ofRows
private theorem box12263_14_gram52_run0_eq : (box12263_14_gram50_right.bind (run row12263Orientation.signs 23 0x217671946194917491838173617374ba64ba93b763b7b497b38797b687b6b8967296b9869286b985826565b89586)) = box12263_14_gram52_run0 := by decide +kernel

private theorem box12263_14_gram52_run : box12263_14_gram50_right.bind (run row12263Orientation.signs 23 0x217671946194917491838173617374ba64ba93b763b7b497b38797b687b6b8967296b9869286b985826565b89586) = box12263_14_gram52_run0 :=
  box12263_14_gram52_run0_eq

def box12263_14_gram52 : Tree 12 := .close 23 0x217671946194917491838173617374ba64ba93b763b7b497b38797b687b6b8967296b9869286b985826565b89586
private theorem box12263_14_gram52_checked : box12263_14_gram52.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram52_run (by decide +kernel)

def box12263_14_gram50 : Tree 12 := .split 3 0x75b865b887b6 6 8 (-107769450782871) box12263_14_gram51 box12263_14_gram52
private theorem box12263_14_gram50_checked : box12263_14_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram50_run box12263_14_gram50_left_eq box12263_14_gram50_right_eq box12263_14_gram51_checked box12263_14_gram52_checked

private def box12263_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8))).map Grid.toRows)
private def box12263_14_gram53_run0 : Option (Grid 12) := box12263_14_gram53_run0Rows.map Grid.ofRows
private theorem box12263_14_gram53_run0_eq : (box12263_14_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8)) = box12263_14_gram53_run0 := by decide +kernel

private theorem box12263_14_gram53_run : box12263_14_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8) = box12263_14_gram53_run0 :=
  box12263_14_gram53_run0_eq

private def box12263_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram53_run0 0 0 8 11 (-130338333218346) false).map Grid.toRows)
private def box12263_14_gram53_left : Option (Grid 12) := box12263_14_gram53_leftRows.map Grid.ofRows
private theorem box12263_14_gram53_left_eq : splitChild? row12263Orientation.signs box12263_14_gram53_run0 0 0 8 11 (-130338333218346) false = box12263_14_gram53_left := by decide +kernel

private def box12263_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram53_run0 0 0 8 11 (-130338333218346) true).map Grid.toRows)
private def box12263_14_gram53_right : Option (Grid 12) := box12263_14_gram53_rightRows.map Grid.ofRows
private theorem box12263_14_gram53_right_eq : splitChild? row12263Orientation.signs box12263_14_gram53_run0 0 0 8 11 (-130338333218346) true = box12263_14_gram53_right := by decide +kernel

private def box12263_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram53_left.bind (run row12263Orientation.signs 3 0xb896b986b985))).map Grid.toRows)
private def box12263_14_gram54_run0 : Option (Grid 12) := box12263_14_gram54_run0Rows.map Grid.ofRows
private theorem box12263_14_gram54_run0_eq : (box12263_14_gram53_left.bind (run row12263Orientation.signs 3 0xb896b986b985)) = box12263_14_gram54_run0 := by decide +kernel

private theorem box12263_14_gram54_run : box12263_14_gram53_left.bind (run row12263Orientation.signs 3 0xb896b986b985) = box12263_14_gram54_run0 :=
  box12263_14_gram54_run0_eq

def box12263_14_gram54 : Tree 12 := .close 3 0xb896b986b985
private theorem box12263_14_gram54_checked : box12263_14_gram54.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram54_run (by decide +kernel)

private def box12263_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram53_right.bind (run row12263Orientation.signs 2 0xb986b985))).map Grid.toRows)
private def box12263_14_gram55_run0 : Option (Grid 12) := box12263_14_gram55_run0Rows.map Grid.ofRows
private theorem box12263_14_gram55_run0_eq : (box12263_14_gram53_right.bind (run row12263Orientation.signs 2 0xb986b985)) = box12263_14_gram55_run0 := by decide +kernel

private theorem box12263_14_gram55_run : box12263_14_gram53_right.bind (run row12263Orientation.signs 2 0xb986b985) = box12263_14_gram55_run0 :=
  box12263_14_gram55_run0_eq

def box12263_14_gram55 : Tree 12 := .close 2 0xb986b985
private theorem box12263_14_gram55_checked : box12263_14_gram55.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram55_run (by decide +kernel)

def box12263_14_gram53 : Tree 12 := .split 2 0x958665b8 8 11 (-130338333218346) box12263_14_gram54 box12263_14_gram55
private theorem box12263_14_gram53_checked : box12263_14_gram53.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram53_run box12263_14_gram53_left_eq box12263_14_gram53_right_eq box12263_14_gram54_checked box12263_14_gram55_checked

def box12263_14_gram49 : Tree 12 := .split 0 0x0 8 11 (-141622774436083) box12263_14_gram50 box12263_14_gram53
private theorem box12263_14_gram49_checked : box12263_14_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram49_run box12263_14_gram49_left_eq box12263_14_gram49_right_eq box12263_14_gram50_checked box12263_14_gram53_checked

private theorem box12263_14_gram56_run : box12263_14_gram48_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram48_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram48_right

private def box12263_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram48_right 0 0 8 11 (-141622774436083) false).map Grid.toRows)
private def box12263_14_gram56_left : Option (Grid 12) := box12263_14_gram56_leftRows.map Grid.ofRows
private theorem box12263_14_gram56_left_eq : splitChild? row12263Orientation.signs box12263_14_gram48_right 0 0 8 11 (-141622774436083) false = box12263_14_gram56_left := by decide +kernel

private def box12263_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram48_right 0 0 8 11 (-141622774436083) true).map Grid.toRows)
private def box12263_14_gram56_right : Option (Grid 12) := box12263_14_gram56_rightRows.map Grid.ofRows
private theorem box12263_14_gram56_right_eq : splitChild? row12263Orientation.signs box12263_14_gram48_right 0 0 8 11 (-141622774436083) true = box12263_14_gram56_right := by decide +kernel

private def box12263_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8))).map Grid.toRows)
private def box12263_14_gram57_run0 : Option (Grid 12) := box12263_14_gram57_run0Rows.map Grid.ofRows
private theorem box12263_14_gram57_run0_eq : (box12263_14_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8)) = box12263_14_gram57_run0 := by decide +kernel

private theorem box12263_14_gram57_run : box12263_14_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8) = box12263_14_gram57_run0 :=
  box12263_14_gram57_run0_eq

private def box12263_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram57_run0 0 0 6 8 (-85200568347397) false).map Grid.toRows)
private def box12263_14_gram57_left : Option (Grid 12) := box12263_14_gram57_leftRows.map Grid.ofRows
private theorem box12263_14_gram57_left_eq : splitChild? row12263Orientation.signs box12263_14_gram57_run0 0 0 6 8 (-85200568347397) false = box12263_14_gram57_left := by decide +kernel

private def box12263_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram57_run0 0 0 6 8 (-85200568347397) true).map Grid.toRows)
private def box12263_14_gram57_right : Option (Grid 12) := box12263_14_gram57_rightRows.map Grid.ofRows
private theorem box12263_14_gram57_right_eq : splitChild? row12263Orientation.signs box12263_14_gram57_run0 0 0 6 8 (-85200568347397) true = box12263_14_gram57_right := by decide +kernel

private def box12263_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986))).map Grid.toRows)
private def box12263_14_gram58_run0 : Option (Grid 12) := box12263_14_gram58_run0Rows.map Grid.ofRows
private theorem box12263_14_gram58_run0_eq : (box12263_14_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986)) = box12263_14_gram58_run0 := by decide +kernel

private theorem box12263_14_gram58_run : box12263_14_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986) = box12263_14_gram58_run0 :=
  box12263_14_gram58_run0_eq

def box12263_14_gram58 : Tree 12 := .close 10 0x3120219792868265917474ba65b8b49797b6b986
private theorem box12263_14_gram58_checked : box12263_14_gram58.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram58_run (by decide +kernel)

private def box12263_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram57_right.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986))).map Grid.toRows)
private def box12263_14_gram59_run0 : Option (Grid 12) := box12263_14_gram59_run0Rows.map Grid.ofRows
private theorem box12263_14_gram59_run0_eq : (box12263_14_gram57_right.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986)) = box12263_14_gram59_run0 := by decide +kernel

private theorem box12263_14_gram59_run : box12263_14_gram57_right.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986) = box12263_14_gram59_run0 :=
  box12263_14_gram59_run0_eq

def box12263_14_gram59 : Tree 12 := .close 10 0x3120219792868265917474ba65b8b49797b6b986
private theorem box12263_14_gram59_checked : box12263_14_gram59.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram59_run (by decide +kernel)

def box12263_14_gram57 : Tree 12 := .split 3 0xb985958665b8 6 8 (-85200568347397) box12263_14_gram58 box12263_14_gram59
private theorem box12263_14_gram57_checked : box12263_14_gram57.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram57_run box12263_14_gram57_left_eq box12263_14_gram57_right_eq box12263_14_gram58_checked box12263_14_gram59_checked

private def box12263_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram56_right.bind (run row12263Orientation.signs 23 0x219797b672b67296b986b286928682b58265917474ba86b965b8b49797b6b896b296b986b98595869286826565b8))).map Grid.toRows)
private def box12263_14_gram60_run0 : Option (Grid 12) := box12263_14_gram60_run0Rows.map Grid.ofRows
private theorem box12263_14_gram60_run0_eq : (box12263_14_gram56_right.bind (run row12263Orientation.signs 23 0x219797b672b67296b986b286928682b58265917474ba86b965b8b49797b6b896b296b986b98595869286826565b8)) = box12263_14_gram60_run0 := by decide +kernel

private theorem box12263_14_gram60_run : box12263_14_gram56_right.bind (run row12263Orientation.signs 23 0x219797b672b67296b986b286928682b58265917474ba86b965b8b49797b6b896b296b986b98595869286826565b8) = box12263_14_gram60_run0 :=
  box12263_14_gram60_run0_eq

def box12263_14_gram60 : Tree 12 := .close 23 0x219797b672b67296b986b286928682b58265917474ba86b965b8b49797b6b896b296b986b98595869286826565b8
private theorem box12263_14_gram60_checked : box12263_14_gram60.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram60_run (by decide +kernel)

def box12263_14_gram56 : Tree 12 := .split 0 0x0 8 11 (-141622774436083) box12263_14_gram57 box12263_14_gram60
private theorem box12263_14_gram56_checked : box12263_14_gram56.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram56_run box12263_14_gram56_left_eq box12263_14_gram56_right_eq box12263_14_gram57_checked box12263_14_gram60_checked

def box12263_14_gram48 : Tree 12 := .split 0 0x0 6 8 (-96485009565134) box12263_14_gram49 box12263_14_gram56
private theorem box12263_14_gram48_checked : box12263_14_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram48_run box12263_14_gram48_left_eq box12263_14_gram48_right_eq box12263_14_gram49_checked box12263_14_gram56_checked

def box12263_14_gram24 : Tree 12 := .split 0 0x0 8 11 (-164191656871557) box12263_14_gram25 box12263_14_gram48
private theorem box12263_14_gram24_checked : box12263_14_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram24_run box12263_14_gram24_left_eq box12263_14_gram24_right_eq box12263_14_gram25_checked box12263_14_gram48_checked

private theorem box12263_14_gram61_run : box12263_14_gram23_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram23_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram23_right

private def box12263_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram23_right 0 0 8 11 (-164191656871557) false).map Grid.toRows)
private def box12263_14_gram61_left : Option (Grid 12) := box12263_14_gram61_leftRows.map Grid.ofRows
private theorem box12263_14_gram61_left_eq : splitChild? row12263Orientation.signs box12263_14_gram23_right 0 0 8 11 (-164191656871557) false = box12263_14_gram61_left := by decide +kernel

private def box12263_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram23_right 0 0 8 11 (-164191656871557) true).map Grid.toRows)
private def box12263_14_gram61_right : Option (Grid 12) := box12263_14_gram61_rightRows.map Grid.ofRows
private theorem box12263_14_gram61_right_eq : splitChild? row12263Orientation.signs box12263_14_gram23_right 0 0 8 11 (-164191656871557) true = box12263_14_gram61_right := by decide +kernel

private theorem box12263_14_gram62_run : box12263_14_gram61_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram61_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram61_left

private def box12263_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram61_left 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box12263_14_gram62_left : Option (Grid 12) := box12263_14_gram62_leftRows.map Grid.ofRows
private theorem box12263_14_gram62_left_eq : splitChild? row12263Orientation.signs box12263_14_gram61_left 0 0 6 8 (-51347244694185) false = box12263_14_gram62_left := by decide +kernel

private def box12263_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram61_left 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box12263_14_gram62_right : Option (Grid 12) := box12263_14_gram62_rightRows.map Grid.ofRows
private theorem box12263_14_gram62_right_eq : splitChild? row12263Orientation.signs box12263_14_gram61_left 0 0 6 8 (-51347244694185) true = box12263_14_gram62_right := by decide +kernel

private theorem box12263_14_gram63_run : box12263_14_gram62_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram62_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram62_left

private def box12263_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram62_left 0 0 8 11 (-186760539307032) false).map Grid.toRows)
private def box12263_14_gram63_left : Option (Grid 12) := box12263_14_gram63_leftRows.map Grid.ofRows
private theorem box12263_14_gram63_left_eq : splitChild? row12263Orientation.signs box12263_14_gram62_left 0 0 8 11 (-186760539307032) false = box12263_14_gram63_left := by decide +kernel

private def box12263_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram62_left 0 0 8 11 (-186760539307032) true).map Grid.toRows)
private def box12263_14_gram63_right : Option (Grid 12) := box12263_14_gram63_rightRows.map Grid.ofRows
private theorem box12263_14_gram63_right_eq : splitChild? row12263Orientation.signs box12263_14_gram62_left 0 0 8 11 (-186760539307032) true = box12263_14_gram63_right := by decide +kernel

private def box12263_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8))).map Grid.toRows)
private def box12263_14_gram64_run0 : Option (Grid 12) := box12263_14_gram64_run0Rows.map Grid.ofRows
private theorem box12263_14_gram64_run0_eq : (box12263_14_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8)) = box12263_14_gram64_run0 := by decide +kernel

private theorem box12263_14_gram64_run : box12263_14_gram63_left.bind (run row12263Orientation.signs 3 0x87b575b665b8) = box12263_14_gram64_run0 :=
  box12263_14_gram64_run0_eq

private def box12263_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram64_run0 0 0 6 8 (-62631685911922) false).map Grid.toRows)
private def box12263_14_gram64_left : Option (Grid 12) := box12263_14_gram64_leftRows.map Grid.ofRows
private theorem box12263_14_gram64_left_eq : splitChild? row12263Orientation.signs box12263_14_gram64_run0 0 0 6 8 (-62631685911922) false = box12263_14_gram64_left := by decide +kernel

private def box12263_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram64_run0 0 0 6 8 (-62631685911922) true).map Grid.toRows)
private def box12263_14_gram64_right : Option (Grid 12) := box12263_14_gram64_rightRows.map Grid.ofRows
private theorem box12263_14_gram64_right_eq : splitChild? row12263Orientation.signs box12263_14_gram64_run0 0 0 6 8 (-62631685911922) true = box12263_14_gram64_right := by decide +kernel

private def box12263_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_14_gram65_run0 : Option (Grid 12) := box12263_14_gram65_run0Rows.map Grid.ofRows
private theorem box12263_14_gram65_run0_eq : (box12263_14_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_14_gram65_run0 := by decide +kernel

private theorem box12263_14_gram65_run : box12263_14_gram64_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_14_gram65_run0 :=
  box12263_14_gram65_run0_eq

private def box12263_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram65_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram65_left : Option (Grid 12) := box12263_14_gram65_leftRows.map Grid.ofRows
private theorem box12263_14_gram65_left_eq : splitChild? row12263Orientation.signs box12263_14_gram65_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram65_left := by decide +kernel

private def box12263_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram65_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram65_right : Option (Grid 12) := box12263_14_gram65_rightRows.map Grid.ofRows
private theorem box12263_14_gram65_right_eq : splitChild? row12263Orientation.signs box12263_14_gram65_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram65_right := by decide +kernel

private def box12263_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram65_left.bind (run row12263Orientation.signs 19 0x219792867194917482a391722130321097b6b986b985213072a832a895869286826565b8a8b6))).map Grid.toRows)
private def box12263_14_gram66_run0 : Option (Grid 12) := box12263_14_gram66_run0Rows.map Grid.ofRows
private theorem box12263_14_gram66_run0_eq : (box12263_14_gram65_left.bind (run row12263Orientation.signs 19 0x219792867194917482a391722130321097b6b986b985213072a832a895869286826565b8a8b6)) = box12263_14_gram66_run0 := by decide +kernel

private theorem box12263_14_gram66_run : box12263_14_gram65_left.bind (run row12263Orientation.signs 19 0x219792867194917482a391722130321097b6b986b985213072a832a895869286826565b8a8b6) = box12263_14_gram66_run0 :=
  box12263_14_gram66_run0_eq

def box12263_14_gram66 : Tree 12 := .close 19 0x219792867194917482a391722130321097b6b986b985213072a832a895869286826565b8a8b6
private theorem box12263_14_gram66_checked : box12263_14_gram66.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram66_run (by decide +kernel)

private def box12263_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram65_right.bind (run row12263Orientation.signs 26 0x972121303210219797b6b986b98591a47194a18381a2a9829172213032a872969586a28692868265a18365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_14_gram67_run0 : Option (Grid 12) := box12263_14_gram67_run0Rows.map Grid.ofRows
private theorem box12263_14_gram67_run0_eq : (box12263_14_gram65_right.bind (run row12263Orientation.signs 26 0x972121303210219797b6b986b98591a47194a18381a2a9829172213032a872969586a28692868265a18365b8a3b7b387a8b687b6)) = box12263_14_gram67_run0 := by decide +kernel

private theorem box12263_14_gram67_run : box12263_14_gram65_right.bind (run row12263Orientation.signs 26 0x972121303210219797b6b986b98591a47194a18381a2a9829172213032a872969586a28692868265a18365b8a3b7b387a8b687b6) = box12263_14_gram67_run0 :=
  box12263_14_gram67_run0_eq

def box12263_14_gram67 : Tree 12 := .close 26 0x972121303210219797b6b986b98591a47194a18381a2a9829172213032a872969586a28692868265a18365b8a3b7b387a8b687b6
private theorem box12263_14_gram67_checked : box12263_14_gram67.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram67_run (by decide +kernel)

def box12263_14_gram65 : Tree 12 := .split 2 0xa8b787b6 8 11 (-198044980524769) box12263_14_gram66 box12263_14_gram67
private theorem box12263_14_gram65_checked : box12263_14_gram65.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram65_run box12263_14_gram65_left_eq box12263_14_gram65_right_eq box12263_14_gram66_checked box12263_14_gram67_checked

private def box12263_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram64_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8))).map Grid.toRows)
private def box12263_14_gram68_run0 : Option (Grid 12) := box12263_14_gram68_run0Rows.map Grid.ofRows
private theorem box12263_14_gram68_run0_eq : (box12263_14_gram64_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8)) = box12263_14_gram68_run0 := by decide +kernel

private theorem box12263_14_gram68_run : box12263_14_gram64_right.bind (run row12263Orientation.signs 6 0xa8b787b687b575b6958665b8) = box12263_14_gram68_run0 :=
  box12263_14_gram68_run0_eq

private def box12263_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram68_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram68_left : Option (Grid 12) := box12263_14_gram68_leftRows.map Grid.ofRows
private theorem box12263_14_gram68_left_eq : splitChild? row12263Orientation.signs box12263_14_gram68_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram68_left := by decide +kernel

private def box12263_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram68_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram68_right : Option (Grid 12) := box12263_14_gram68_rightRows.map Grid.ofRows
private theorem box12263_14_gram68_right_eq : splitChild? row12263Orientation.signs box12263_14_gram68_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram68_right := by decide +kernel

private def box12263_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram68_left.bind (run row12263Orientation.signs 23 0x97212130321072ba32a882b6b28591a482a39172a13221303210213032a8a2869286826565b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_14_gram69_run0 : Option (Grid 12) := box12263_14_gram69_run0Rows.map Grid.ofRows
private theorem box12263_14_gram69_run0_eq : (box12263_14_gram68_left.bind (run row12263Orientation.signs 23 0x97212130321072ba32a882b6b28591a482a39172a13221303210213032a8a2869286826565b8a3b7b387a8b687b6)) = box12263_14_gram69_run0 := by decide +kernel

private theorem box12263_14_gram69_run : box12263_14_gram68_left.bind (run row12263Orientation.signs 23 0x97212130321072ba32a882b6b28591a482a39172a13221303210213032a8a2869286826565b8a3b7b387a8b687b6) = box12263_14_gram69_run0 :=
  box12263_14_gram69_run0_eq

def box12263_14_gram69 : Tree 12 := .close 23 0x97212130321072ba32a882b6b28591a482a39172a13221303210213032a8a2869286826565b8a3b7b387a8b687b6
private theorem box12263_14_gram69_checked : box12263_14_gram69.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram69_run (by decide +kernel)

private def box12263_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram68_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985))).map Grid.toRows)
private def box12263_14_gram70_run0 : Option (Grid 12) := box12263_14_gram70_run0Rows.map Grid.ofRows
private theorem box12263_14_gram70_run0_eq : (box12263_14_gram68_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985)) = box12263_14_gram70_run0 := by decide +kernel

private theorem box12263_14_gram70_run : box12263_14_gram68_right.bind (run row12263Orientation.signs 11 0x321032a8219792868265917465b8a8b697b6b986b985) = box12263_14_gram70_run0 :=
  box12263_14_gram70_run0_eq

def box12263_14_gram70 : Tree 12 := .close 11 0x321032a8219792868265917465b8a8b697b6b986b985
private theorem box12263_14_gram70_checked : box12263_14_gram70.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram70_run (by decide +kernel)

def box12263_14_gram68 : Tree 12 := .split 6 0xa8b787b687b575b6958665b8 8 11 (-198044980524769) box12263_14_gram69 box12263_14_gram70
private theorem box12263_14_gram68_checked : box12263_14_gram68.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram68_run box12263_14_gram68_left_eq box12263_14_gram68_right_eq box12263_14_gram69_checked box12263_14_gram70_checked

def box12263_14_gram64 : Tree 12 := .split 3 0x87b575b665b8 6 8 (-62631685911922) box12263_14_gram65 box12263_14_gram68
private theorem box12263_14_gram64_checked : box12263_14_gram64.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram64_run box12263_14_gram64_left_eq box12263_14_gram64_right_eq box12263_14_gram65_checked box12263_14_gram68_checked

private def box12263_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram63_right.bind (run row12263Orientation.signs 6 0x958665a775b865b8a8b787b6))).map Grid.toRows)
private def box12263_14_gram71_run0 : Option (Grid 12) := box12263_14_gram71_run0Rows.map Grid.ofRows
private theorem box12263_14_gram71_run0_eq : (box12263_14_gram63_right.bind (run row12263Orientation.signs 6 0x958665a775b865b8a8b787b6)) = box12263_14_gram71_run0 := by decide +kernel

private theorem box12263_14_gram71_run : box12263_14_gram63_right.bind (run row12263Orientation.signs 6 0x958665a775b865b8a8b787b6) = box12263_14_gram71_run0 :=
  box12263_14_gram71_run0_eq

private def box12263_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram71_run0 0 0 8 11 (-175476098089295) false).map Grid.toRows)
private def box12263_14_gram71_left : Option (Grid 12) := box12263_14_gram71_leftRows.map Grid.ofRows
private theorem box12263_14_gram71_left_eq : splitChild? row12263Orientation.signs box12263_14_gram71_run0 0 0 8 11 (-175476098089295) false = box12263_14_gram71_left := by decide +kernel

private def box12263_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram71_run0 0 0 8 11 (-175476098089295) true).map Grid.toRows)
private def box12263_14_gram71_right : Option (Grid 12) := box12263_14_gram71_rightRows.map Grid.ofRows
private theorem box12263_14_gram71_right_eq : splitChild? row12263Orientation.signs box12263_14_gram71_run0 0 0 8 11 (-175476098089295) true = box12263_14_gram71_right := by decide +kernel

private def box12263_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram71_left.bind (run row12263Orientation.signs 15 0x9721213032109174213091a4a1323210213032a8a2869286826565b8a8b6))).map Grid.toRows)
private def box12263_14_gram72_run0 : Option (Grid 12) := box12263_14_gram72_run0Rows.map Grid.ofRows
private theorem box12263_14_gram72_run0_eq : (box12263_14_gram71_left.bind (run row12263Orientation.signs 15 0x9721213032109174213091a4a1323210213032a8a2869286826565b8a8b6)) = box12263_14_gram72_run0 := by decide +kernel

private theorem box12263_14_gram72_run : box12263_14_gram71_left.bind (run row12263Orientation.signs 15 0x9721213032109174213091a4a1323210213032a8a2869286826565b8a8b6) = box12263_14_gram72_run0 :=
  box12263_14_gram72_run0_eq

def box12263_14_gram72 : Tree 12 := .close 15 0x9721213032109174213091a4a1323210213032a8a2869286826565b8a8b6
private theorem box12263_14_gram72_checked : box12263_14_gram72.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram72_run (by decide +kernel)

private def box12263_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram71_right.bind (run row12263Orientation.signs 13 0x312021977296917432a89286826591a465b8a9b7a8b6b986b985))).map Grid.toRows)
private def box12263_14_gram73_run0 : Option (Grid 12) := box12263_14_gram73_run0Rows.map Grid.ofRows
private theorem box12263_14_gram73_run0_eq : (box12263_14_gram71_right.bind (run row12263Orientation.signs 13 0x312021977296917432a89286826591a465b8a9b7a8b6b986b985)) = box12263_14_gram73_run0 := by decide +kernel

private theorem box12263_14_gram73_run : box12263_14_gram71_right.bind (run row12263Orientation.signs 13 0x312021977296917432a89286826591a465b8a9b7a8b6b986b985) = box12263_14_gram73_run0 :=
  box12263_14_gram73_run0_eq

def box12263_14_gram73 : Tree 12 := .close 13 0x312021977296917432a89286826591a465b8a9b7a8b6b986b985
private theorem box12263_14_gram73_checked : box12263_14_gram73.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram73_run (by decide +kernel)

def box12263_14_gram71 : Tree 12 := .split 6 0x958665a775b865b8a8b787b6 8 11 (-175476098089295) box12263_14_gram72 box12263_14_gram73
private theorem box12263_14_gram71_checked : box12263_14_gram71.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram71_run box12263_14_gram71_left_eq box12263_14_gram71_right_eq box12263_14_gram72_checked box12263_14_gram73_checked

def box12263_14_gram63 : Tree 12 := .split 0 0x0 8 11 (-186760539307032) box12263_14_gram64 box12263_14_gram71
private theorem box12263_14_gram63_checked : box12263_14_gram63.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram63_run box12263_14_gram63_left_eq box12263_14_gram63_right_eq box12263_14_gram64_checked box12263_14_gram71_checked

private theorem box12263_14_gram74_run : box12263_14_gram62_right.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram62_right :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram62_right

private def box12263_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram62_right 0 0 8 11 (-186760539307032) false).map Grid.toRows)
private def box12263_14_gram74_left : Option (Grid 12) := box12263_14_gram74_leftRows.map Grid.ofRows
private theorem box12263_14_gram74_left_eq : splitChild? row12263Orientation.signs box12263_14_gram62_right 0 0 8 11 (-186760539307032) false = box12263_14_gram74_left := by decide +kernel

private def box12263_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram62_right 0 0 8 11 (-186760539307032) true).map Grid.toRows)
private def box12263_14_gram74_right : Option (Grid 12) := box12263_14_gram74_rightRows.map Grid.ofRows
private theorem box12263_14_gram74_right_eq : splitChild? row12263Orientation.signs box12263_14_gram62_right 0 0 8 11 (-186760539307032) true = box12263_14_gram74_right := by decide +kernel

private theorem box12263_14_gram75_run : box12263_14_gram74_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram74_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram74_left

private def box12263_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram74_left 0 0 6 8 (-40062803476448) false).map Grid.toRows)
private def box12263_14_gram75_left : Option (Grid 12) := box12263_14_gram75_leftRows.map Grid.ofRows
private theorem box12263_14_gram75_left_eq : splitChild? row12263Orientation.signs box12263_14_gram74_left 0 0 6 8 (-40062803476448) false = box12263_14_gram75_left := by decide +kernel

private def box12263_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram74_left 0 0 6 8 (-40062803476448) true).map Grid.toRows)
private def box12263_14_gram75_right : Option (Grid 12) := box12263_14_gram75_rightRows.map Grid.ofRows
private theorem box12263_14_gram75_right_eq : splitChild? row12263Orientation.signs box12263_14_gram74_left 0 0 6 8 (-40062803476448) true = box12263_14_gram75_right := by decide +kernel

private def box12263_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram75_left.bind (run row12263Orientation.signs 3 0x75b6958665b8))).map Grid.toRows)
private def box12263_14_gram76_run0 : Option (Grid 12) := box12263_14_gram76_run0Rows.map Grid.ofRows
private theorem box12263_14_gram76_run0_eq : (box12263_14_gram75_left.bind (run row12263Orientation.signs 3 0x75b6958665b8)) = box12263_14_gram76_run0 := by decide +kernel

private theorem box12263_14_gram76_run : box12263_14_gram75_left.bind (run row12263Orientation.signs 3 0x75b6958665b8) = box12263_14_gram76_run0 :=
  box12263_14_gram76_run0_eq

private def box12263_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram76_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram76_left : Option (Grid 12) := box12263_14_gram76_leftRows.map Grid.ofRows
private theorem box12263_14_gram76_left_eq : splitChild? row12263Orientation.signs box12263_14_gram76_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram76_left := by decide +kernel

private def box12263_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram76_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram76_right : Option (Grid 12) := box12263_14_gram76_rightRows.map Grid.ofRows
private theorem box12263_14_gram76_right_eq : splitChild? row12263Orientation.signs box12263_14_gram76_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram76_right := by decide +kernel

private def box12263_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram76_left.bind (run row12263Orientation.signs 18 0x312032a882b6a286b28582a33210a286213032a8a8b6826565b8a8b7a3b7b38787b687b5))).map Grid.toRows)
private def box12263_14_gram77_run0 : Option (Grid 12) := box12263_14_gram77_run0Rows.map Grid.ofRows
private theorem box12263_14_gram77_run0_eq : (box12263_14_gram76_left.bind (run row12263Orientation.signs 18 0x312032a882b6a286b28582a33210a286213032a8a8b6826565b8a8b7a3b7b38787b687b5)) = box12263_14_gram77_run0 := by decide +kernel

private theorem box12263_14_gram77_run : box12263_14_gram76_left.bind (run row12263Orientation.signs 18 0x312032a882b6a286b28582a33210a286213032a8a8b6826565b8a8b7a3b7b38787b687b5) = box12263_14_gram77_run0 :=
  box12263_14_gram77_run0_eq

def box12263_14_gram77 : Tree 12 := .close 18 0x312032a882b6a286b28582a33210a286213032a8a8b6826565b8a8b7a3b7b38787b687b5
private theorem box12263_14_gram77_checked : box12263_14_gram77.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram77_run (by decide +kernel)

private def box12263_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram76_right.bind (run row12263Orientation.signs 13 0x312032a82197a8b692868265917465b8a8b797b687b6b986b985))).map Grid.toRows)
private def box12263_14_gram78_run0 : Option (Grid 12) := box12263_14_gram78_run0Rows.map Grid.ofRows
private theorem box12263_14_gram78_run0_eq : (box12263_14_gram76_right.bind (run row12263Orientation.signs 13 0x312032a82197a8b692868265917465b8a8b797b687b6b986b985)) = box12263_14_gram78_run0 := by decide +kernel

private theorem box12263_14_gram78_run : box12263_14_gram76_right.bind (run row12263Orientation.signs 13 0x312032a82197a8b692868265917465b8a8b797b687b6b986b985) = box12263_14_gram78_run0 :=
  box12263_14_gram78_run0_eq

def box12263_14_gram78 : Tree 12 := .close 13 0x312032a82197a8b692868265917465b8a8b797b687b6b986b985
private theorem box12263_14_gram78_checked : box12263_14_gram78.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram78_run (by decide +kernel)

def box12263_14_gram76 : Tree 12 := .split 3 0x75b6958665b8 8 11 (-198044980524769) box12263_14_gram77 box12263_14_gram78
private theorem box12263_14_gram76_checked : box12263_14_gram76.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram76_run box12263_14_gram76_left_eq box12263_14_gram76_right_eq box12263_14_gram77_checked box12263_14_gram78_checked

private def box12263_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram75_right.bind (run row12263Orientation.signs 10 0xa8b7879697b6b98575b6958665b8659887b6b986))).map Grid.toRows)
private def box12263_14_gram79_run0 : Option (Grid 12) := box12263_14_gram79_run0Rows.map Grid.ofRows
private theorem box12263_14_gram79_run0_eq : (box12263_14_gram75_right.bind (run row12263Orientation.signs 10 0xa8b7879697b6b98575b6958665b8659887b6b986)) = box12263_14_gram79_run0 := by decide +kernel

private theorem box12263_14_gram79_run : box12263_14_gram75_right.bind (run row12263Orientation.signs 10 0xa8b7879697b6b98575b6958665b8659887b6b986) = box12263_14_gram79_run0 :=
  box12263_14_gram79_run0_eq

private def box12263_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram79_run0 0 0 8 11 (-198044980524769) false).map Grid.toRows)
private def box12263_14_gram79_left : Option (Grid 12) := box12263_14_gram79_leftRows.map Grid.ofRows
private theorem box12263_14_gram79_left_eq : splitChild? row12263Orientation.signs box12263_14_gram79_run0 0 0 8 11 (-198044980524769) false = box12263_14_gram79_left := by decide +kernel

private def box12263_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram79_run0 0 0 8 11 (-198044980524769) true).map Grid.toRows)
private def box12263_14_gram79_right : Option (Grid 12) := box12263_14_gram79_rightRows.map Grid.ofRows
private theorem box12263_14_gram79_right_eq : splitChild? row12263Orientation.signs box12263_14_gram79_run0 0 0 8 11 (-198044980524769) true = box12263_14_gram79_right := by decide +kernel

private def box12263_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram79_left.bind (run row12263Orientation.signs 30 0x219797b692b672b6b296b276b98591747192956272919271213072a832a8a3b772b6b386b286a2868265917465b863a8b387a8b697b687b6b98687b5))).map Grid.toRows)
private def box12263_14_gram80_run0 : Option (Grid 12) := box12263_14_gram80_run0Rows.map Grid.ofRows
private theorem box12263_14_gram80_run0_eq : (box12263_14_gram79_left.bind (run row12263Orientation.signs 30 0x219797b692b672b6b296b276b98591747192956272919271213072a832a8a3b772b6b386b286a2868265917465b863a8b387a8b697b687b6b98687b5)) = box12263_14_gram80_run0 := by decide +kernel

private theorem box12263_14_gram80_run : box12263_14_gram79_left.bind (run row12263Orientation.signs 30 0x219797b692b672b6b296b276b98591747192956272919271213072a832a8a3b772b6b386b286a2868265917465b863a8b387a8b697b687b6b98687b5) = box12263_14_gram80_run0 :=
  box12263_14_gram80_run0_eq

def box12263_14_gram80 : Tree 12 := .close 30 0x219797b692b672b6b296b276b98591747192956272919271213072a832a8a3b772b6b386b286a2868265917465b863a8b387a8b697b687b6b98687b5
private theorem box12263_14_gram80_checked : box12263_14_gram80.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram80_run (by decide +kernel)

private def box12263_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram79_right.bind (run row12263Orientation.signs 12 0x719272919271213032a872b6b286a2868265917465b8a8b6))).map Grid.toRows)
private def box12263_14_gram81_run0 : Option (Grid 12) := box12263_14_gram81_run0Rows.map Grid.ofRows
private theorem box12263_14_gram81_run0_eq : (box12263_14_gram79_right.bind (run row12263Orientation.signs 12 0x719272919271213032a872b6b286a2868265917465b8a8b6)) = box12263_14_gram81_run0 := by decide +kernel

private theorem box12263_14_gram81_run : box12263_14_gram79_right.bind (run row12263Orientation.signs 12 0x719272919271213032a872b6b286a2868265917465b8a8b6) = box12263_14_gram81_run0 :=
  box12263_14_gram81_run0_eq

def box12263_14_gram81 : Tree 12 := .close 12 0x719272919271213032a872b6b286a2868265917465b8a8b6
private theorem box12263_14_gram81_checked : box12263_14_gram81.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram81_run (by decide +kernel)

def box12263_14_gram79 : Tree 12 := .split 10 0xa8b7879697b6b98575b6958665b8659887b6b986 8 11 (-198044980524769) box12263_14_gram80 box12263_14_gram81
private theorem box12263_14_gram79_checked : box12263_14_gram79.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram79_run box12263_14_gram79_left_eq box12263_14_gram79_right_eq box12263_14_gram80_checked box12263_14_gram81_checked

def box12263_14_gram75 : Tree 12 := .split 0 0x0 6 8 (-40062803476448) box12263_14_gram76 box12263_14_gram79
private theorem box12263_14_gram75_checked : box12263_14_gram75.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram75_run box12263_14_gram75_left_eq box12263_14_gram75_right_eq box12263_14_gram76_checked box12263_14_gram79_checked

private def box12263_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram74_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6))).map Grid.toRows)
private def box12263_14_gram82_run0 : Option (Grid 12) := box12263_14_gram82_run0Rows.map Grid.ofRows
private theorem box12263_14_gram82_run0_eq : (box12263_14_gram74_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6)) = box12263_14_gram82_run0 := by decide +kernel

private theorem box12263_14_gram82_run : box12263_14_gram74_right.bind (run row12263Orientation.signs 6 0xa9b7b985958665b8a8b787b6) = box12263_14_gram82_run0 :=
  box12263_14_gram82_run0_eq

private def box12263_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram82_run0 0 0 6 8 (-40062803476448) false).map Grid.toRows)
private def box12263_14_gram82_left : Option (Grid 12) := box12263_14_gram82_leftRows.map Grid.ofRows
private theorem box12263_14_gram82_left_eq : splitChild? row12263Orientation.signs box12263_14_gram82_run0 0 0 6 8 (-40062803476448) false = box12263_14_gram82_left := by decide +kernel

private def box12263_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram82_run0 0 0 6 8 (-40062803476448) true).map Grid.toRows)
private def box12263_14_gram82_right : Option (Grid 12) := box12263_14_gram82_rightRows.map Grid.ofRows
private theorem box12263_14_gram82_right_eq : splitChild? row12263Orientation.signs box12263_14_gram82_run0 0 0 6 8 (-40062803476448) true = box12263_14_gram82_right := by decide +kernel

private def box12263_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram82_left.bind (run row12263Orientation.signs 20 0x321032a8219772b6a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b697b6b986))).map Grid.toRows)
private def box12263_14_gram83_run0 : Option (Grid 12) := box12263_14_gram83_run0Rows.map Grid.ofRows
private theorem box12263_14_gram83_run0_eq : (box12263_14_gram82_left.bind (run row12263Orientation.signs 20 0x321032a8219772b6a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b697b6b986)) = box12263_14_gram83_run0 := by decide +kernel

private theorem box12263_14_gram83_run : box12263_14_gram82_left.bind (run row12263Orientation.signs 20 0x321032a8219772b6a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b697b6b986) = box12263_14_gram83_run0 :=
  box12263_14_gram83_run0_eq

def box12263_14_gram83 : Tree 12 := .close 20 0x321032a8219772b6a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b697b6b986
private theorem box12263_14_gram83_checked : box12263_14_gram83.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram83_run (by decide +kernel)

private def box12263_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram82_right.bind (run row12263Orientation.signs 21 0x321032a8219772b697a6b286a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b6b986))).map Grid.toRows)
private def box12263_14_gram84_run0 : Option (Grid 12) := box12263_14_gram84_run0Rows.map Grid.ofRows
private theorem box12263_14_gram84_run0_eq : (box12263_14_gram82_right.bind (run row12263Orientation.signs 21 0x321032a8219772b697a6b286a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b6b986)) = box12263_14_gram84_run0 := by decide +kernel

private theorem box12263_14_gram84_run : box12263_14_gram82_right.bind (run row12263Orientation.signs 21 0x321032a8219772b697a6b286a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b6b986) = box12263_14_gram84_run0 :=
  box12263_14_gram84_run0_eq

def box12263_14_gram84 : Tree 12 := .close 21 0x321032a8219772b697a6b286a286928682b5b2a59174213032a8b286826591a465b865a8a9b6a8b6b986
private theorem box12263_14_gram84_checked : box12263_14_gram84.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram84_run (by decide +kernel)

def box12263_14_gram82 : Tree 12 := .split 6 0xa9b7b985958665b8a8b787b6 6 8 (-40062803476448) box12263_14_gram83 box12263_14_gram84
private theorem box12263_14_gram82_checked : box12263_14_gram82.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram82_run box12263_14_gram82_left_eq box12263_14_gram82_right_eq box12263_14_gram83_checked box12263_14_gram84_checked

def box12263_14_gram74 : Tree 12 := .split 0 0x0 8 11 (-186760539307032) box12263_14_gram75 box12263_14_gram82
private theorem box12263_14_gram74_checked : box12263_14_gram74.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram74_run box12263_14_gram74_left_eq box12263_14_gram74_right_eq box12263_14_gram75_checked box12263_14_gram82_checked

def box12263_14_gram62 : Tree 12 := .split 0 0x0 6 8 (-51347244694185) box12263_14_gram63 box12263_14_gram74
private theorem box12263_14_gram62_checked : box12263_14_gram62.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram62_run box12263_14_gram62_left_eq box12263_14_gram62_right_eq box12263_14_gram63_checked box12263_14_gram74_checked

private def box12263_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_14_gram85_run0 : Option (Grid 12) := box12263_14_gram85_run0Rows.map Grid.ofRows
private theorem box12263_14_gram85_run0_eq : (box12263_14_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_14_gram85_run0 := by decide +kernel

private theorem box12263_14_gram85_run : box12263_14_gram61_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_14_gram85_run0 :=
  box12263_14_gram85_run0_eq

private def box12263_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram85_run0 0 0 6 8 (-51347244694185) false).map Grid.toRows)
private def box12263_14_gram85_left : Option (Grid 12) := box12263_14_gram85_leftRows.map Grid.ofRows
private theorem box12263_14_gram85_left_eq : splitChild? row12263Orientation.signs box12263_14_gram85_run0 0 0 6 8 (-51347244694185) false = box12263_14_gram85_left := by decide +kernel

private def box12263_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram85_run0 0 0 6 8 (-51347244694185) true).map Grid.toRows)
private def box12263_14_gram85_right : Option (Grid 12) := box12263_14_gram85_rightRows.map Grid.ofRows
private theorem box12263_14_gram85_right_eq : splitChild? row12263Orientation.signs box12263_14_gram85_run0 0 0 6 8 (-51347244694185) true = box12263_14_gram85_right := by decide +kernel

private theorem box12263_14_gram86_run : box12263_14_gram85_left.bind (run row12263Orientation.signs 0 0x0) = box12263_14_gram85_left :=
  run_from_zero row12263Orientation.signs 0 box12263_14_gram85_left

private def box12263_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram85_left 0 0 8 11 (-141622774436083) false).map Grid.toRows)
private def box12263_14_gram86_left : Option (Grid 12) := box12263_14_gram86_leftRows.map Grid.ofRows
private theorem box12263_14_gram86_left_eq : splitChild? row12263Orientation.signs box12263_14_gram85_left 0 0 8 11 (-141622774436083) false = box12263_14_gram86_left := by decide +kernel

private def box12263_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram85_left 0 0 8 11 (-141622774436083) true).map Grid.toRows)
private def box12263_14_gram86_right : Option (Grid 12) := box12263_14_gram86_rightRows.map Grid.ofRows
private theorem box12263_14_gram86_right_eq : splitChild? row12263Orientation.signs box12263_14_gram85_left 0 0 8 11 (-141622774436083) true = box12263_14_gram86_right := by decide +kernel

private def box12263_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram86_left.bind (run row12263Orientation.signs 30 0xb28682b5b28582a33210219772b6b296927121303210219772b6b2969174927197a69174a9b691a4a9b797b6b986b98595869286826565b865a8a8b6))).map Grid.toRows)
private def box12263_14_gram87_run0 : Option (Grid 12) := box12263_14_gram87_run0Rows.map Grid.ofRows
private theorem box12263_14_gram87_run0_eq : (box12263_14_gram86_left.bind (run row12263Orientation.signs 30 0xb28682b5b28582a33210219772b6b296927121303210219772b6b2969174927197a69174a9b691a4a9b797b6b986b98595869286826565b865a8a8b6)) = box12263_14_gram87_run0 := by decide +kernel

private theorem box12263_14_gram87_run : box12263_14_gram86_left.bind (run row12263Orientation.signs 30 0xb28682b5b28582a33210219772b6b296927121303210219772b6b2969174927197a69174a9b691a4a9b797b6b986b98595869286826565b865a8a8b6) = box12263_14_gram87_run0 :=
  box12263_14_gram87_run0_eq

def box12263_14_gram87 : Tree 12 := .close 30 0xb28682b5b28582a33210219772b6b296927121303210219772b6b2969174927197a69174a9b691a4a9b797b6b986b98595869286826565b865a8a8b6
private theorem box12263_14_gram87_checked : box12263_14_gram87.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram87_run (by decide +kernel)

private def box12263_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram86_right.bind (run row12263Orientation.signs 26 0x972121303210219772b6928682b5917474bab497b28682b574bab49797b6b986b28682b5b2a5b985a5869586826565b865a8a8b6))).map Grid.toRows)
private def box12263_14_gram88_run0 : Option (Grid 12) := box12263_14_gram88_run0Rows.map Grid.ofRows
private theorem box12263_14_gram88_run0_eq : (box12263_14_gram86_right.bind (run row12263Orientation.signs 26 0x972121303210219772b6928682b5917474bab497b28682b574bab49797b6b986b28682b5b2a5b985a5869586826565b865a8a8b6)) = box12263_14_gram88_run0 := by decide +kernel

private theorem box12263_14_gram88_run : box12263_14_gram86_right.bind (run row12263Orientation.signs 26 0x972121303210219772b6928682b5917474bab497b28682b574bab49797b6b986b28682b5b2a5b985a5869586826565b865a8a8b6) = box12263_14_gram88_run0 :=
  box12263_14_gram88_run0_eq

def box12263_14_gram88 : Tree 12 := .close 26 0x972121303210219772b6928682b5917474bab497b28682b574bab49797b6b986b28682b5b2a5b985a5869586826565b865a8a8b6
private theorem box12263_14_gram88_checked : box12263_14_gram88.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram88_run (by decide +kernel)

def box12263_14_gram86 : Tree 12 := .split 0 0x0 8 11 (-141622774436083) box12263_14_gram87 box12263_14_gram88
private theorem box12263_14_gram86_checked : box12263_14_gram86.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram86_run box12263_14_gram86_left_eq box12263_14_gram86_right_eq box12263_14_gram87_checked box12263_14_gram88_checked

private def box12263_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6))).map Grid.toRows)
private def box12263_14_gram89_run0 : Option (Grid 12) := box12263_14_gram89_run0Rows.map Grid.ofRows
private theorem box12263_14_gram89_run0_eq : (box12263_14_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6)) = box12263_14_gram89_run0 := by decide +kernel

private theorem box12263_14_gram89_run : box12263_14_gram85_right.bind (run row12263Orientation.signs 7 0xa9b7b985a586958665b865a8a8b6) = box12263_14_gram89_run0 :=
  box12263_14_gram89_run0_eq

private def box12263_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram89_run0 0 0 8 11 (-141622774436083) false).map Grid.toRows)
private def box12263_14_gram89_left : Option (Grid 12) := box12263_14_gram89_leftRows.map Grid.ofRows
private theorem box12263_14_gram89_left_eq : splitChild? row12263Orientation.signs box12263_14_gram89_run0 0 0 8 11 (-141622774436083) false = box12263_14_gram89_left := by decide +kernel

private def box12263_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_14_gram89_run0 0 0 8 11 (-141622774436083) true).map Grid.toRows)
private def box12263_14_gram89_right : Option (Grid 12) := box12263_14_gram89_rightRows.map Grid.ofRows
private theorem box12263_14_gram89_right_eq : splitChild? row12263Orientation.signs box12263_14_gram89_run0 0 0 8 11 (-141622774436083) true = box12263_14_gram89_right := by decide +kernel

private def box12263_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram89_left.bind (run row12263Orientation.signs 32 0x219792b672b6b2969286b27682b5b985729192712130321032a872b6b286a28682b59174213032a897a69586b286a286826591a465b865a8a9b6a8b6b986b985))).map Grid.toRows)
private def box12263_14_gram90_run0 : Option (Grid 12) := box12263_14_gram90_run0Rows.map Grid.ofRows
private theorem box12263_14_gram90_run0_eq : (box12263_14_gram89_left.bind (run row12263Orientation.signs 32 0x219792b672b6b2969286b27682b5b985729192712130321032a872b6b286a28682b59174213032a897a69586b286a286826591a465b865a8a9b6a8b6b986b985)) = box12263_14_gram90_run0 := by decide +kernel

private theorem box12263_14_gram90_run : box12263_14_gram89_left.bind (run row12263Orientation.signs 32 0x219792b672b6b2969286b27682b5b985729192712130321032a872b6b286a28682b59174213032a897a69586b286a286826591a465b865a8a9b6a8b6b986b985) = box12263_14_gram90_run0 :=
  box12263_14_gram90_run0_eq

def box12263_14_gram90 : Tree 12 := .close 32 0x219792b672b6b2969286b27682b5b985729192712130321032a872b6b286a28682b59174213032a897a69586b286a286826591a465b865a8a9b6a8b6b986b985
private theorem box12263_14_gram90_checked : box12263_14_gram90.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box12263_14_gram90_run (by decide +kernel)

private def box12263_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_14_gram89_right.bind (run row12263Orientation.signs 25 0x91727291927197212130321032a8219772b6b286a286928682b5917497a6b28682b5b2a5826591a465b865a8a9b6a8b6b985))).map Grid.toRows)
private def box12263_14_gram91_run0 : Option (Grid 12) := box12263_14_gram91_run0Rows.map Grid.ofRows
private theorem box12263_14_gram91_run0_eq : (box12263_14_gram89_right.bind (run row12263Orientation.signs 25 0x91727291927197212130321032a8219772b6b286a286928682b5917497a6b28682b5b2a5826591a465b865a8a9b6a8b6b985)) = box12263_14_gram91_run0 := by decide +kernel

private theorem box12263_14_gram91_run : box12263_14_gram89_right.bind (run row12263Orientation.signs 25 0x91727291927197212130321032a8219772b6b286a286928682b5917497a6b28682b5b2a5826591a465b865a8a9b6a8b6b985) = box12263_14_gram91_run0 :=
  box12263_14_gram91_run0_eq

def box12263_14_gram91 : Tree 12 := .close 25 0x91727291927197212130321032a8219772b6b286a286928682b5917497a6b28682b5b2a5826591a465b865a8a9b6a8b6b985
private theorem box12263_14_gram91_checked : box12263_14_gram91.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box12263_14_gram91_run (by decide +kernel)

def box12263_14_gram89 : Tree 12 := .split 7 0xa9b7b985a586958665b865a8a8b6 8 11 (-141622774436083) box12263_14_gram90 box12263_14_gram91
private theorem box12263_14_gram89_checked : box12263_14_gram89.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram89_run box12263_14_gram89_left_eq box12263_14_gram89_right_eq box12263_14_gram90_checked box12263_14_gram91_checked

def box12263_14_gram85 : Tree 12 := .split 2 0xa8b787b6 6 8 (-51347244694185) box12263_14_gram86 box12263_14_gram89
private theorem box12263_14_gram85_checked : box12263_14_gram85.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram85_run box12263_14_gram85_left_eq box12263_14_gram85_right_eq box12263_14_gram86_checked box12263_14_gram89_checked

def box12263_14_gram61 : Tree 12 := .split 0 0x0 8 11 (-164191656871557) box12263_14_gram62 box12263_14_gram85
private theorem box12263_14_gram61_checked : box12263_14_gram61.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12263_14_gram61_run box12263_14_gram61_left_eq box12263_14_gram61_right_eq box12263_14_gram62_checked box12263_14_gram85_checked

def box12263_14_gram23 : Tree 12 := .split 0 0x0 6 8 (-73916127129659) box12263_14_gram24 box12263_14_gram61
theorem box12263_14_gram23_checked : box12263_14_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_14_gram23_run box12263_14_gram23_left_eq box12263_14_gram23_right_eq box12263_14_gram24_checked box12263_14_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
