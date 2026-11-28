module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_15_gram24_run : box12263_15_gram23_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram23_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram23_left

private def box12263_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram23_left 0 0 8 11 (-164743236225480) false).map Grid.toRows)
private def box12263_15_gram24_left : Option (Grid 12) := box12263_15_gram24_leftRows.map Grid.ofRows
private theorem box12263_15_gram24_left_eq : splitChild? row12263Orientation.signs box12263_15_gram23_left 0 0 8 11 (-164743236225480) false = box12263_15_gram24_left := by decide +kernel

private def box12263_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram23_left 0 0 8 11 (-164743236225480) true).map Grid.toRows)
private def box12263_15_gram24_right : Option (Grid 12) := box12263_15_gram24_rightRows.map Grid.ofRows
private theorem box12263_15_gram24_right_eq : splitChild? row12263Orientation.signs box12263_15_gram23_left 0 0 8 11 (-164743236225480) true = box12263_15_gram24_right := by decide +kernel

private def box12263_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram24_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_15_gram25_run0 : Option (Grid 12) := box12263_15_gram25_run0Rows.map Grid.ofRows
private theorem box12263_15_gram25_run0_eq : (box12263_15_gram24_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_15_gram25_run0 := by decide +kernel

private theorem box12263_15_gram25_run : box12263_15_gram24_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_15_gram25_run0 :=
  box12263_15_gram25_run0_eq

private def box12263_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram25_run0 0 0 6 8 (-97309804089542) false).map Grid.toRows)
private def box12263_15_gram25_left : Option (Grid 12) := box12263_15_gram25_leftRows.map Grid.ofRows
private theorem box12263_15_gram25_left_eq : splitChild? row12263Orientation.signs box12263_15_gram25_run0 0 0 6 8 (-97309804089542) false = box12263_15_gram25_left := by decide +kernel

private def box12263_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram25_run0 0 0 6 8 (-97309804089542) true).map Grid.toRows)
private def box12263_15_gram25_right : Option (Grid 12) := box12263_15_gram25_rightRows.map Grid.ofRows
private theorem box12263_15_gram25_right_eq : splitChild? row12263Orientation.signs box12263_15_gram25_run0 0 0 6 8 (-97309804089542) true = box12263_15_gram25_right := by decide +kernel

private def box12263_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram25_left.bind (run row12263Orientation.signs 6 0x82b5638787b6b29642969286))).map Grid.toRows)
private def box12263_15_gram26_run0 : Option (Grid 12) := box12263_15_gram26_run0Rows.map Grid.ofRows
private theorem box12263_15_gram26_run0_eq : (box12263_15_gram25_left.bind (run row12263Orientation.signs 6 0x82b5638787b6b29642969286)) = box12263_15_gram26_run0 := by decide +kernel

private theorem box12263_15_gram26_run : box12263_15_gram25_left.bind (run row12263Orientation.signs 6 0x82b5638787b6b29642969286) = box12263_15_gram26_run0 :=
  box12263_15_gram26_run0_eq

private def box12263_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram26_run0 0 0 8 11 (-187221046937460) false).map Grid.toRows)
private def box12263_15_gram26_left : Option (Grid 12) := box12263_15_gram26_leftRows.map Grid.ofRows
private theorem box12263_15_gram26_left_eq : splitChild? row12263Orientation.signs box12263_15_gram26_run0 0 0 8 11 (-187221046937460) false = box12263_15_gram26_left := by decide +kernel

private def box12263_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram26_run0 0 0 8 11 (-187221046937460) true).map Grid.toRows)
private def box12263_15_gram26_right : Option (Grid 12) := box12263_15_gram26_rightRows.map Grid.ofRows
private theorem box12263_15_gram26_right_eq : splitChild? row12263Orientation.signs box12263_15_gram26_run0 0 0 8 11 (-187221046937460) true = box12263_15_gram26_right := by decide +kernel

private def box12263_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram26_left.bind (run row12263Orientation.signs 15 0xa962a27672b6b2857296928682b5b285a86363b7a8b692b682b6b986b386))).map Grid.toRows)
private def box12263_15_gram27_run0 : Option (Grid 12) := box12263_15_gram27_run0Rows.map Grid.ofRows
private theorem box12263_15_gram27_run0_eq : (box12263_15_gram26_left.bind (run row12263Orientation.signs 15 0xa962a27672b6b2857296928682b5b285a86363b7a8b692b682b6b986b386)) = box12263_15_gram27_run0 := by decide +kernel

private theorem box12263_15_gram27_run : box12263_15_gram26_left.bind (run row12263Orientation.signs 15 0xa962a27672b6b2857296928682b5b285a86363b7a8b692b682b6b986b386) = box12263_15_gram27_run0 :=
  box12263_15_gram27_run0_eq

private def box12263_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram27_run0 0 0 6 8 (-108548709445532) false).map Grid.toRows)
private def box12263_15_gram27_left : Option (Grid 12) := box12263_15_gram27_leftRows.map Grid.ofRows
private theorem box12263_15_gram27_left_eq : splitChild? row12263Orientation.signs box12263_15_gram27_run0 0 0 6 8 (-108548709445532) false = box12263_15_gram27_left := by decide +kernel

private def box12263_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram27_run0 0 0 6 8 (-108548709445532) true).map Grid.toRows)
private def box12263_15_gram27_right : Option (Grid 12) := box12263_15_gram27_rightRows.map Grid.ofRows
private theorem box12263_15_gram27_right_eq : splitChild? row12263Orientation.signs box12263_15_gram27_run0 0 0 6 8 (-108548709445532) true = box12263_15_gram27_right := by decide +kernel

private def box12263_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram27_left.bind (run row12263Orientation.signs 21 0x61b7b1a761a7b19791a4a1947194b183a183817361739172b96263b787b692b6b986a986b3869286a863))).map Grid.toRows)
private def box12263_15_gram28_run0 : Option (Grid 12) := box12263_15_gram28_run0Rows.map Grid.ofRows
private theorem box12263_15_gram28_run0_eq : (box12263_15_gram27_left.bind (run row12263Orientation.signs 21 0x61b7b1a761a7b19791a4a1947194b183a183817361739172b96263b787b692b6b986a986b3869286a863)) = box12263_15_gram28_run0 := by decide +kernel

private theorem box12263_15_gram28_run : box12263_15_gram27_left.bind (run row12263Orientation.signs 21 0x61b7b1a761a7b19791a4a1947194b183a183817361739172b96263b787b692b6b986a986b3869286a863) = box12263_15_gram28_run0 :=
  box12263_15_gram28_run0_eq

def box12263_15_gram28 : Tree 12 := .close 21 0x61b7b1a761a7b19791a4a1947194b183a183817361739172b96263b787b692b6b986a986b3869286a863
private theorem box12263_15_gram28_checked : box12263_15_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram28_run (by decide +kernel)

private def box12263_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram27_right.bind (run row12263Orientation.signs 18 0x9174917221303210219797a6a98691a47194a18381739172a962a9b6a8b687b6b9869286))).map Grid.toRows)
private def box12263_15_gram29_run0 : Option (Grid 12) := box12263_15_gram29_run0Rows.map Grid.ofRows
private theorem box12263_15_gram29_run0_eq : (box12263_15_gram27_right.bind (run row12263Orientation.signs 18 0x9174917221303210219797a6a98691a47194a18381739172a962a9b6a8b687b6b9869286)) = box12263_15_gram29_run0 := by decide +kernel

private theorem box12263_15_gram29_run : box12263_15_gram27_right.bind (run row12263Orientation.signs 18 0x9174917221303210219797a6a98691a47194a18381739172a962a9b6a8b687b6b9869286) = box12263_15_gram29_run0 :=
  box12263_15_gram29_run0_eq

def box12263_15_gram29 : Tree 12 := .close 18 0x9174917221303210219797a6a98691a47194a18381739172a962a9b6a8b687b6b9869286
private theorem box12263_15_gram29_checked : box12263_15_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram29_run (by decide +kernel)

def box12263_15_gram27 : Tree 12 := .split 15 0xa962a27672b6b2857296928682b5b285a86363b7a8b692b682b6b986b386 6 8 (-108548709445532) box12263_15_gram28 box12263_15_gram29
private theorem box12263_15_gram27_checked : box12263_15_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram27_run box12263_15_gram27_left_eq box12263_15_gram27_right_eq box12263_15_gram28_checked box12263_15_gram29_checked

private def box12263_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram30_run0 : Option (Grid 12) := box12263_15_gram30_run0Rows.map Grid.ofRows
private theorem box12263_15_gram30_run0_eq : (box12263_15_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram30_run0 := by decide +kernel

private theorem box12263_15_gram30_run : box12263_15_gram26_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram30_run0 :=
  box12263_15_gram30_run0_eq

private def box12263_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram30_run0 0 0 8 11 (-175982141581470) false).map Grid.toRows)
private def box12263_15_gram30_left : Option (Grid 12) := box12263_15_gram30_leftRows.map Grid.ofRows
private theorem box12263_15_gram30_left_eq : splitChild? row12263Orientation.signs box12263_15_gram30_run0 0 0 8 11 (-175982141581470) false = box12263_15_gram30_left := by decide +kernel

private def box12263_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram30_run0 0 0 8 11 (-175982141581470) true).map Grid.toRows)
private def box12263_15_gram30_right : Option (Grid 12) := box12263_15_gram30_rightRows.map Grid.ofRows
private theorem box12263_15_gram30_right_eq : splitChild? row12263Orientation.signs box12263_15_gram30_run0 0 0 8 11 (-175982141581470) true = box12263_15_gram30_right := by decide +kernel

private def box12263_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram30_left.bind (run row12263Orientation.signs 4 0xa2b682b5b28582b6))).map Grid.toRows)
private def box12263_15_gram31_run0 : Option (Grid 12) := box12263_15_gram31_run0Rows.map Grid.ofRows
private theorem box12263_15_gram31_run0_eq : (box12263_15_gram30_left.bind (run row12263Orientation.signs 4 0xa2b682b5b28582b6)) = box12263_15_gram31_run0 := by decide +kernel

private theorem box12263_15_gram31_run : box12263_15_gram30_left.bind (run row12263Orientation.signs 4 0xa2b682b5b28582b6) = box12263_15_gram31_run0 :=
  box12263_15_gram31_run0_eq

private def box12263_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram31_run0 0 0 6 8 (-108548709445532) false).map Grid.toRows)
private def box12263_15_gram31_left : Option (Grid 12) := box12263_15_gram31_leftRows.map Grid.ofRows
private theorem box12263_15_gram31_left_eq : splitChild? row12263Orientation.signs box12263_15_gram31_run0 0 0 6 8 (-108548709445532) false = box12263_15_gram31_left := by decide +kernel

private def box12263_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram31_run0 0 0 6 8 (-108548709445532) true).map Grid.toRows)
private def box12263_15_gram31_right : Option (Grid 12) := box12263_15_gram31_rightRows.map Grid.ofRows
private theorem box12263_15_gram31_right_eq : splitChild? row12263Orientation.signs box12263_15_gram31_run0 0 0 6 8 (-108548709445532) true = box12263_15_gram31_right := by decide +kernel

private def box12263_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram31_left.bind (run row12263Orientation.signs 19 0x312021b9b197b9a6a986928682b5b28591a4b183a1838173a982b387a8b687b682b6b9869286))).map Grid.toRows)
private def box12263_15_gram32_run0 : Option (Grid 12) := box12263_15_gram32_run0Rows.map Grid.ofRows
private theorem box12263_15_gram32_run0_eq : (box12263_15_gram31_left.bind (run row12263Orientation.signs 19 0x312021b9b197b9a6a986928682b5b28591a4b183a1838173a982b387a8b687b682b6b9869286)) = box12263_15_gram32_run0 := by decide +kernel

private theorem box12263_15_gram32_run : box12263_15_gram31_left.bind (run row12263Orientation.signs 19 0x312021b9b197b9a6a986928682b5b28591a4b183a1838173a982b387a8b687b682b6b9869286) = box12263_15_gram32_run0 :=
  box12263_15_gram32_run0_eq

def box12263_15_gram32 : Tree 12 := .close 19 0x312021b9b197b9a6a986928682b5b28591a4b183a1838173a982b387a8b687b682b6b9869286
private theorem box12263_15_gram32_checked : box12263_15_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram32_run (by decide +kernel)

private def box12263_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram31_right.bind (run row12263Orientation.signs 23 0x312021b932a8b197b9a6a9869286a276826591a4b183a1838173a98265b8a3b7b387a8b687b672b67296b9869286))).map Grid.toRows)
private def box12263_15_gram33_run0 : Option (Grid 12) := box12263_15_gram33_run0Rows.map Grid.ofRows
private theorem box12263_15_gram33_run0_eq : (box12263_15_gram31_right.bind (run row12263Orientation.signs 23 0x312021b932a8b197b9a6a9869286a276826591a4b183a1838173a98265b8a3b7b387a8b687b672b67296b9869286)) = box12263_15_gram33_run0 := by decide +kernel

private theorem box12263_15_gram33_run : box12263_15_gram31_right.bind (run row12263Orientation.signs 23 0x312021b932a8b197b9a6a9869286a276826591a4b183a1838173a98265b8a3b7b387a8b687b672b67296b9869286) = box12263_15_gram33_run0 :=
  box12263_15_gram33_run0_eq

def box12263_15_gram33 : Tree 12 := .close 23 0x312021b932a8b197b9a6a9869286a276826591a4b183a1838173a98265b8a3b7b387a8b687b672b67296b9869286
private theorem box12263_15_gram33_checked : box12263_15_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram33_run (by decide +kernel)

def box12263_15_gram31 : Tree 12 := .split 4 0xa2b682b5b28582b6 6 8 (-108548709445532) box12263_15_gram32 box12263_15_gram33
private theorem box12263_15_gram31_checked : box12263_15_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram31_run box12263_15_gram31_left_eq box12263_15_gram31_right_eq box12263_15_gram32_checked box12263_15_gram33_checked

private def box12263_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram30_right.bind (run row12263Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box12263_15_gram34_run0 : Option (Grid 12) := box12263_15_gram34_run0Rows.map Grid.ofRows
private theorem box12263_15_gram34_run0_eq : (box12263_15_gram30_right.bind (run row12263Orientation.signs 1 0x65b8)) = box12263_15_gram34_run0 := by decide +kernel

private theorem box12263_15_gram34_run : box12263_15_gram30_right.bind (run row12263Orientation.signs 1 0x65b8) = box12263_15_gram34_run0 :=
  box12263_15_gram34_run0_eq

private def box12263_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram34_run0 0 0 6 8 (-108548709445532) false).map Grid.toRows)
private def box12263_15_gram34_left : Option (Grid 12) := box12263_15_gram34_leftRows.map Grid.ofRows
private theorem box12263_15_gram34_left_eq : splitChild? row12263Orientation.signs box12263_15_gram34_run0 0 0 6 8 (-108548709445532) false = box12263_15_gram34_left := by decide +kernel

private def box12263_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram34_run0 0 0 6 8 (-108548709445532) true).map Grid.toRows)
private def box12263_15_gram34_right : Option (Grid 12) := box12263_15_gram34_rightRows.map Grid.ofRows
private theorem box12263_15_gram34_right_eq : splitChild? row12263Orientation.signs box12263_15_gram34_run0 0 0 6 8 (-108548709445532) true = box12263_15_gram34_right := by decide +kernel

private def box12263_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram34_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9869286b985b285826591a4b183a1838173a98265b8a3b7b387a8b687b682b695869286))).map Grid.toRows)
private def box12263_15_gram35_run0 : Option (Grid 12) := box12263_15_gram35_run0Rows.map Grid.ofRows
private theorem box12263_15_gram35_run0_eq : (box12263_15_gram34_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9869286b985b285826591a4b183a1838173a98265b8a3b7b387a8b687b682b695869286)) = box12263_15_gram35_run0 := by decide +kernel

private theorem box12263_15_gram35_run : box12263_15_gram34_left.bind (run row12263Orientation.signs 21 0x312021b9b197b9869286b985b285826591a4b183a1838173a98265b8a3b7b387a8b687b682b695869286) = box12263_15_gram35_run0 :=
  box12263_15_gram35_run0_eq

def box12263_15_gram35 : Tree 12 := .close 21 0x312021b9b197b9869286b985b285826591a4b183a1838173a98265b8a3b7b387a8b687b682b695869286
private theorem box12263_15_gram35_checked : box12263_15_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram35_run (by decide +kernel)

private def box12263_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram34_right.bind (run row12263Orientation.signs 21 0xa2412130321032a84297219797b67296b9869286b985826591a4a183817365b8a3b7b387a8b687b69586))).map Grid.toRows)
private def box12263_15_gram36_run0 : Option (Grid 12) := box12263_15_gram36_run0Rows.map Grid.ofRows
private theorem box12263_15_gram36_run0_eq : (box12263_15_gram34_right.bind (run row12263Orientation.signs 21 0xa2412130321032a84297219797b67296b9869286b985826591a4a183817365b8a3b7b387a8b687b69586)) = box12263_15_gram36_run0 := by decide +kernel

private theorem box12263_15_gram36_run : box12263_15_gram34_right.bind (run row12263Orientation.signs 21 0xa2412130321032a84297219797b67296b9869286b985826591a4a183817365b8a3b7b387a8b687b69586) = box12263_15_gram36_run0 :=
  box12263_15_gram36_run0_eq

def box12263_15_gram36 : Tree 12 := .close 21 0xa2412130321032a84297219797b67296b9869286b985826591a4a183817365b8a3b7b387a8b687b69586
private theorem box12263_15_gram36_checked : box12263_15_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram36_run (by decide +kernel)

def box12263_15_gram34 : Tree 12 := .split 1 0x65b8 6 8 (-108548709445532) box12263_15_gram35 box12263_15_gram36
private theorem box12263_15_gram34_checked : box12263_15_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram34_run box12263_15_gram34_left_eq box12263_15_gram34_right_eq box12263_15_gram35_checked box12263_15_gram36_checked

def box12263_15_gram30 : Tree 12 := .split 2 0xa8b787b6 8 11 (-175982141581470) box12263_15_gram31 box12263_15_gram34
private theorem box12263_15_gram30_checked : box12263_15_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram30_run box12263_15_gram30_left_eq box12263_15_gram30_right_eq box12263_15_gram31_checked box12263_15_gram34_checked

def box12263_15_gram26 : Tree 12 := .split 6 0x82b5638787b6b29642969286 8 11 (-187221046937460) box12263_15_gram27 box12263_15_gram30
private theorem box12263_15_gram26_checked : box12263_15_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram26_run box12263_15_gram26_left_eq box12263_15_gram26_right_eq box12263_15_gram27_checked box12263_15_gram30_checked

private theorem box12263_15_gram37_run : box12263_15_gram25_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram25_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram25_right

private def box12263_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram25_right 0 0 8 11 (-187221046937460) false).map Grid.toRows)
private def box12263_15_gram37_left : Option (Grid 12) := box12263_15_gram37_leftRows.map Grid.ofRows
private theorem box12263_15_gram37_left_eq : splitChild? row12263Orientation.signs box12263_15_gram25_right 0 0 8 11 (-187221046937460) false = box12263_15_gram37_left := by decide +kernel

private def box12263_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram25_right 0 0 8 11 (-187221046937460) true).map Grid.toRows)
private def box12263_15_gram37_right : Option (Grid 12) := box12263_15_gram37_rightRows.map Grid.ofRows
private theorem box12263_15_gram37_right_eq : splitChild? row12263Orientation.signs box12263_15_gram25_right 0 0 8 11 (-187221046937460) true = box12263_15_gram37_right := by decide +kernel

private def box12263_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram37_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6))).map Grid.toRows)
private def box12263_15_gram38_run0 : Option (Grid 12) := box12263_15_gram38_run0Rows.map Grid.ofRows
private theorem box12263_15_gram38_run0_eq : (box12263_15_gram37_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6)) = box12263_15_gram38_run0 := by decide +kernel

private theorem box12263_15_gram38_run : box12263_15_gram37_left.bind (run row12263Orientation.signs 4 0x75b887b575b887b6) = box12263_15_gram38_run0 :=
  box12263_15_gram38_run0_eq

private def box12263_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram38_run0 0 0 6 8 (-86070898733552) false).map Grid.toRows)
private def box12263_15_gram38_left : Option (Grid 12) := box12263_15_gram38_leftRows.map Grid.ofRows
private theorem box12263_15_gram38_left_eq : splitChild? row12263Orientation.signs box12263_15_gram38_run0 0 0 6 8 (-86070898733552) false = box12263_15_gram38_left := by decide +kernel

private def box12263_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram38_run0 0 0 6 8 (-86070898733552) true).map Grid.toRows)
private def box12263_15_gram38_right : Option (Grid 12) := box12263_15_gram38_rightRows.map Grid.ofRows
private theorem box12263_15_gram38_right_eq : splitChild? row12263Orientation.signs box12263_15_gram38_run0 0 0 6 8 (-86070898733552) true = box12263_15_gram38_right := by decide +kernel

private def box12263_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5))).map Grid.toRows)
private def box12263_15_gram39_run0 : Option (Grid 12) := box12263_15_gram39_run0Rows.map Grid.ofRows
private theorem box12263_15_gram39_run0_eq : (box12263_15_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5)) = box12263_15_gram39_run0 := by decide +kernel

private theorem box12263_15_gram39_run : box12263_15_gram38_left.bind (run row12263Orientation.signs 4 0xa8b787b682b687b5) = box12263_15_gram39_run0 :=
  box12263_15_gram39_run0_eq

private def box12263_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram39_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram39_left : Option (Grid 12) := box12263_15_gram39_leftRows.map Grid.ofRows
private theorem box12263_15_gram39_left_eq : splitChild? row12263Orientation.signs box12263_15_gram39_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram39_left := by decide +kernel

private def box12263_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram39_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram39_right : Option (Grid 12) := box12263_15_gram39_rightRows.map Grid.ofRows
private theorem box12263_15_gram39_right_eq : splitChild? row12263Orientation.signs box12263_15_gram39_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram39_right := by decide +kernel

private def box12263_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram39_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a8b687b682b682b5b285))).map Grid.toRows)
private def box12263_15_gram40_run0 : Option (Grid 12) := box12263_15_gram40_run0Rows.map Grid.ofRows
private theorem box12263_15_gram40_run0_eq : (box12263_15_gram39_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a8b687b682b682b5b285)) = box12263_15_gram40_run0 := by decide +kernel

private theorem box12263_15_gram40_run : box12263_15_gram39_left.bind (run row12263Orientation.signs 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a8b687b682b682b5b285) = box12263_15_gram40_run0 :=
  box12263_15_gram40_run0_eq

def box12263_15_gram40 : Tree 12 := .close 18 0x91749172213032a8a2b672b67296928682b5b28591a4a1838173a8b687b682b682b5b285
private theorem box12263_15_gram40_checked : box12263_15_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram40_run (by decide +kernel)

private def box12263_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram39_right.bind (run row12263Orientation.signs 24 0x21b9b196b986b985619491749172213032a895869286b285826591a4b183a1838173617365b8a3b763b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram41_run0 : Option (Grid 12) := box12263_15_gram41_run0Rows.map Grid.ofRows
private theorem box12263_15_gram41_run0_eq : (box12263_15_gram39_right.bind (run row12263Orientation.signs 24 0x21b9b196b986b985619491749172213032a895869286b285826591a4b183a1838173617365b8a3b763b7b387a8b687b6)) = box12263_15_gram41_run0 := by decide +kernel

private theorem box12263_15_gram41_run : box12263_15_gram39_right.bind (run row12263Orientation.signs 24 0x21b9b196b986b985619491749172213032a895869286b285826591a4b183a1838173617365b8a3b763b7b387a8b687b6) = box12263_15_gram41_run0 :=
  box12263_15_gram41_run0_eq

def box12263_15_gram41 : Tree 12 := .close 24 0x21b9b196b986b985619491749172213032a895869286b285826591a4b183a1838173617365b8a3b763b7b387a8b687b6
private theorem box12263_15_gram41_checked : box12263_15_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram41_run (by decide +kernel)

def box12263_15_gram39 : Tree 12 := .split 4 0xa8b787b682b687b5 8 11 (-198459952293450) box12263_15_gram40 box12263_15_gram41
private theorem box12263_15_gram39_checked : box12263_15_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram39_run box12263_15_gram39_left_eq box12263_15_gram39_right_eq box12263_15_gram40_checked box12263_15_gram41_checked

private def box12263_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5))).map Grid.toRows)
private def box12263_15_gram42_run0 : Option (Grid 12) := box12263_15_gram42_run0Rows.map Grid.ofRows
private theorem box12263_15_gram42_run0_eq : (box12263_15_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5)) = box12263_15_gram42_run0 := by decide +kernel

private theorem box12263_15_gram42_run : box12263_15_gram38_right.bind (run row12263Orientation.signs 3 0xa8b787b687b5) = box12263_15_gram42_run0 :=
  box12263_15_gram42_run0_eq

private def box12263_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram42_run0 0 0 8 11 (-198459952293450) false).map Grid.toRows)
private def box12263_15_gram42_left : Option (Grid 12) := box12263_15_gram42_leftRows.map Grid.ofRows
private theorem box12263_15_gram42_left_eq : splitChild? row12263Orientation.signs box12263_15_gram42_run0 0 0 8 11 (-198459952293450) false = box12263_15_gram42_left := by decide +kernel

private def box12263_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram42_run0 0 0 8 11 (-198459952293450) true).map Grid.toRows)
private def box12263_15_gram42_right : Option (Grid 12) := box12263_15_gram42_rightRows.map Grid.ofRows
private theorem box12263_15_gram42_right_eq : splitChild? row12263Orientation.signs box12263_15_gram42_run0 0 0 8 11 (-198459952293450) true = box12263_15_gram42_right := by decide +kernel

private def box12263_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram42_left.bind (run row12263Orientation.signs 22 0x312032a821977296928682b5b285917482b5b285826591a4a183817365b8a3b7b387a8b687b692b682b6b986))).map Grid.toRows)
private def box12263_15_gram43_run0 : Option (Grid 12) := box12263_15_gram43_run0Rows.map Grid.ofRows
private theorem box12263_15_gram43_run0_eq : (box12263_15_gram42_left.bind (run row12263Orientation.signs 22 0x312032a821977296928682b5b285917482b5b285826591a4a183817365b8a3b7b387a8b687b692b682b6b986)) = box12263_15_gram43_run0 := by decide +kernel

private theorem box12263_15_gram43_run : box12263_15_gram42_left.bind (run row12263Orientation.signs 22 0x312032a821977296928682b5b285917482b5b285826591a4a183817365b8a3b7b387a8b687b692b682b6b986) = box12263_15_gram43_run0 :=
  box12263_15_gram43_run0_eq

def box12263_15_gram43 : Tree 12 := .close 22 0x312032a821977296928682b5b285917482b5b285826591a4a183817365b8a3b7b387a8b687b692b682b6b986
private theorem box12263_15_gram43_checked : box12263_15_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram43_run (by decide +kernel)

private def box12263_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram42_right.bind (run row12263Orientation.signs 16 0x21979174213032a87296a2869286826591a4a183817365b8a3b7b387a8b687b6))).map Grid.toRows)
private def box12263_15_gram44_run0 : Option (Grid 12) := box12263_15_gram44_run0Rows.map Grid.ofRows
private theorem box12263_15_gram44_run0_eq : (box12263_15_gram42_right.bind (run row12263Orientation.signs 16 0x21979174213032a87296a2869286826591a4a183817365b8a3b7b387a8b687b6)) = box12263_15_gram44_run0 := by decide +kernel

private theorem box12263_15_gram44_run : box12263_15_gram42_right.bind (run row12263Orientation.signs 16 0x21979174213032a87296a2869286826591a4a183817365b8a3b7b387a8b687b6) = box12263_15_gram44_run0 :=
  box12263_15_gram44_run0_eq

def box12263_15_gram44 : Tree 12 := .close 16 0x21979174213032a87296a2869286826591a4a183817365b8a3b7b387a8b687b6
private theorem box12263_15_gram44_checked : box12263_15_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram44_run (by decide +kernel)

def box12263_15_gram42 : Tree 12 := .split 3 0xa8b787b687b5 8 11 (-198459952293450) box12263_15_gram43 box12263_15_gram44
private theorem box12263_15_gram42_checked : box12263_15_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram42_run box12263_15_gram42_left_eq box12263_15_gram42_right_eq box12263_15_gram43_checked box12263_15_gram44_checked

def box12263_15_gram38 : Tree 12 := .split 4 0x75b887b575b887b6 6 8 (-86070898733552) box12263_15_gram39 box12263_15_gram42
private theorem box12263_15_gram38_checked : box12263_15_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram38_run box12263_15_gram38_left_eq box12263_15_gram38_right_eq box12263_15_gram39_checked box12263_15_gram42_checked

private theorem box12263_15_gram45_run : box12263_15_gram37_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram37_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram37_right

private def box12263_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram37_right 0 0 6 8 (-86070898733552) false).map Grid.toRows)
private def box12263_15_gram45_left : Option (Grid 12) := box12263_15_gram45_leftRows.map Grid.ofRows
private theorem box12263_15_gram45_left_eq : splitChild? row12263Orientation.signs box12263_15_gram37_right 0 0 6 8 (-86070898733552) false = box12263_15_gram45_left := by decide +kernel

private def box12263_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram37_right 0 0 6 8 (-86070898733552) true).map Grid.toRows)
private def box12263_15_gram45_right : Option (Grid 12) := box12263_15_gram45_rightRows.map Grid.ofRows
private theorem box12263_15_gram45_right_eq : splitChild? row12263Orientation.signs box12263_15_gram37_right 0 0 6 8 (-86070898733552) true = box12263_15_gram45_right := by decide +kernel

private def box12263_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram45_left.bind (run row12263Orientation.signs 29 0x312021b9b197b1866194917464bab1a491a4a9b764b7b49797b6b296b986928682b5b985b2969586928682b5b98565a79586817375b865b887b6))).map Grid.toRows)
private def box12263_15_gram46_run0 : Option (Grid 12) := box12263_15_gram46_run0Rows.map Grid.ofRows
private theorem box12263_15_gram46_run0_eq : (box12263_15_gram45_left.bind (run row12263Orientation.signs 29 0x312021b9b197b1866194917464bab1a491a4a9b764b7b49797b6b296b986928682b5b985b2969586928682b5b98565a79586817375b865b887b6)) = box12263_15_gram46_run0 := by decide +kernel

private theorem box12263_15_gram46_run : box12263_15_gram45_left.bind (run row12263Orientation.signs 29 0x312021b9b197b1866194917464bab1a491a4a9b764b7b49797b6b296b986928682b5b985b2969586928682b5b98565a79586817375b865b887b6) = box12263_15_gram46_run0 :=
  box12263_15_gram46_run0_eq

def box12263_15_gram46 : Tree 12 := .close 29 0x312021b9b197b1866194917464bab1a491a4a9b764b7b49797b6b296b986928682b5b985b2969586928682b5b98565a79586817375b865b887b6
private theorem box12263_15_gram46_checked : box12263_15_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram46_run (by decide +kernel)

private def box12263_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram45_right.bind (run row12263Orientation.signs 18 0x97212130321021979174928682b591a4a9b797b6b2967296b986928682b5b985958665b8))).map Grid.toRows)
private def box12263_15_gram47_run0 : Option (Grid 12) := box12263_15_gram47_run0Rows.map Grid.ofRows
private theorem box12263_15_gram47_run0_eq : (box12263_15_gram45_right.bind (run row12263Orientation.signs 18 0x97212130321021979174928682b591a4a9b797b6b2967296b986928682b5b985958665b8)) = box12263_15_gram47_run0 := by decide +kernel

private theorem box12263_15_gram47_run : box12263_15_gram45_right.bind (run row12263Orientation.signs 18 0x97212130321021979174928682b591a4a9b797b6b2967296b986928682b5b985958665b8) = box12263_15_gram47_run0 :=
  box12263_15_gram47_run0_eq

def box12263_15_gram47 : Tree 12 := .close 18 0x97212130321021979174928682b591a4a9b797b6b2967296b986928682b5b985958665b8
private theorem box12263_15_gram47_checked : box12263_15_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram47_run (by decide +kernel)

def box12263_15_gram45 : Tree 12 := .split 0 0x0 6 8 (-86070898733552) box12263_15_gram46 box12263_15_gram47
private theorem box12263_15_gram45_checked : box12263_15_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram45_run box12263_15_gram45_left_eq box12263_15_gram45_right_eq box12263_15_gram46_checked box12263_15_gram47_checked

def box12263_15_gram37 : Tree 12 := .split 0 0x0 8 11 (-187221046937460) box12263_15_gram38 box12263_15_gram45
private theorem box12263_15_gram37_checked : box12263_15_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram37_run box12263_15_gram37_left_eq box12263_15_gram37_right_eq box12263_15_gram38_checked box12263_15_gram45_checked

def box12263_15_gram25 : Tree 12 := .split 1 0x82b5 6 8 (-97309804089542) box12263_15_gram26 box12263_15_gram37
private theorem box12263_15_gram25_checked : box12263_15_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram25_run box12263_15_gram25_left_eq box12263_15_gram25_right_eq box12263_15_gram26_checked box12263_15_gram37_checked

private theorem box12263_15_gram48_run : box12263_15_gram24_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram24_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram24_right

private def box12263_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram24_right 0 0 6 8 (-97309804089542) false).map Grid.toRows)
private def box12263_15_gram48_left : Option (Grid 12) := box12263_15_gram48_leftRows.map Grid.ofRows
private theorem box12263_15_gram48_left_eq : splitChild? row12263Orientation.signs box12263_15_gram24_right 0 0 6 8 (-97309804089542) false = box12263_15_gram48_left := by decide +kernel

private def box12263_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram24_right 0 0 6 8 (-97309804089542) true).map Grid.toRows)
private def box12263_15_gram48_right : Option (Grid 12) := box12263_15_gram48_rightRows.map Grid.ofRows
private theorem box12263_15_gram48_right_eq : splitChild? row12263Orientation.signs box12263_15_gram24_right 0 0 6 8 (-97309804089542) true = box12263_15_gram48_right := by decide +kernel

private theorem box12263_15_gram49_run : box12263_15_gram48_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram48_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram48_left

private def box12263_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram48_left 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram49_left : Option (Grid 12) := box12263_15_gram49_leftRows.map Grid.ofRows
private theorem box12263_15_gram49_left_eq : splitChild? row12263Orientation.signs box12263_15_gram48_left 0 0 8 11 (-142265425513501) false = box12263_15_gram49_left := by decide +kernel

private def box12263_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram48_left 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram49_right : Option (Grid 12) := box12263_15_gram49_rightRows.map Grid.ofRows
private theorem box12263_15_gram49_right_eq : splitChild? row12263Orientation.signs box12263_15_gram48_left 0 0 8 11 (-142265425513501) true = box12263_15_gram49_right := by decide +kernel

private def box12263_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6))).map Grid.toRows)
private def box12263_15_gram50_run0 : Option (Grid 12) := box12263_15_gram50_run0Rows.map Grid.ofRows
private theorem box12263_15_gram50_run0_eq : (box12263_15_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6)) = box12263_15_gram50_run0 := by decide +kernel

private theorem box12263_15_gram50_run : box12263_15_gram49_left.bind (run row12263Orientation.signs 3 0x75b865b887b6) = box12263_15_gram50_run0 :=
  box12263_15_gram50_run0_eq

private def box12263_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram50_run0 0 0 6 8 (-108548709445532) false).map Grid.toRows)
private def box12263_15_gram50_left : Option (Grid 12) := box12263_15_gram50_leftRows.map Grid.ofRows
private theorem box12263_15_gram50_left_eq : splitChild? row12263Orientation.signs box12263_15_gram50_run0 0 0 6 8 (-108548709445532) false = box12263_15_gram50_left := by decide +kernel

private def box12263_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram50_run0 0 0 6 8 (-108548709445532) true).map Grid.toRows)
private def box12263_15_gram50_right : Option (Grid 12) := box12263_15_gram50_rightRows.map Grid.ofRows
private theorem box12263_15_gram50_right_eq : splitChild? row12263Orientation.signs box12263_15_gram50_run0 0 0 6 8 (-108548709445532) true = box12263_15_gram50_right := by decide +kernel

private def box12263_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b497b38797b6b986b985958787b69586))).map Grid.toRows)
private def box12263_15_gram51_run0 : Option (Grid 12) := box12263_15_gram51_run0Rows.map Grid.ofRows
private theorem box12263_15_gram51_run0_eq : (box12263_15_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b497b38797b6b986b985958787b69586)) = box12263_15_gram51_run0 := by decide +kernel

private theorem box12263_15_gram51_run : box12263_15_gram50_left.bind (run row12263Orientation.signs 13 0x91749183817374ba93b7b497b38797b6b986b985958787b69586) = box12263_15_gram51_run0 :=
  box12263_15_gram51_run0_eq

def box12263_15_gram51 : Tree 12 := .close 13 0x91749183817374ba93b7b497b38797b6b986b985958787b69586
private theorem box12263_15_gram51_checked : box12263_15_gram51.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram51_run (by decide +kernel)

private def box12263_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram50_right.bind (run row12263Orientation.signs 21 0x81b68196b17661949174b18391838173617374ba64ba93b763b7b497b38797b687b6b896b986b9859586))).map Grid.toRows)
private def box12263_15_gram52_run0 : Option (Grid 12) := box12263_15_gram52_run0Rows.map Grid.ofRows
private theorem box12263_15_gram52_run0_eq : (box12263_15_gram50_right.bind (run row12263Orientation.signs 21 0x81b68196b17661949174b18391838173617374ba64ba93b763b7b497b38797b687b6b896b986b9859586)) = box12263_15_gram52_run0 := by decide +kernel

private theorem box12263_15_gram52_run : box12263_15_gram50_right.bind (run row12263Orientation.signs 21 0x81b68196b17661949174b18391838173617374ba64ba93b763b7b497b38797b687b6b896b986b9859586) = box12263_15_gram52_run0 :=
  box12263_15_gram52_run0_eq

def box12263_15_gram52 : Tree 12 := .close 21 0x81b68196b17661949174b18391838173617374ba64ba93b763b7b497b38797b687b6b896b986b9859586
private theorem box12263_15_gram52_checked : box12263_15_gram52.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram52_run (by decide +kernel)

def box12263_15_gram50 : Tree 12 := .split 3 0x75b865b887b6 6 8 (-108548709445532) box12263_15_gram51 box12263_15_gram52
private theorem box12263_15_gram50_checked : box12263_15_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram50_run box12263_15_gram50_left_eq box12263_15_gram50_right_eq box12263_15_gram51_checked box12263_15_gram52_checked

private def box12263_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8))).map Grid.toRows)
private def box12263_15_gram53_run0 : Option (Grid 12) := box12263_15_gram53_run0Rows.map Grid.ofRows
private theorem box12263_15_gram53_run0_eq : (box12263_15_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8)) = box12263_15_gram53_run0 := by decide +kernel

private theorem box12263_15_gram53_run : box12263_15_gram49_right.bind (run row12263Orientation.signs 2 0x958665b8) = box12263_15_gram53_run0 :=
  box12263_15_gram53_run0_eq

private def box12263_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram53_run0 0 0 8 11 (-131026520157511) false).map Grid.toRows)
private def box12263_15_gram53_left : Option (Grid 12) := box12263_15_gram53_leftRows.map Grid.ofRows
private theorem box12263_15_gram53_left_eq : splitChild? row12263Orientation.signs box12263_15_gram53_run0 0 0 8 11 (-131026520157511) false = box12263_15_gram53_left := by decide +kernel

private def box12263_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram53_run0 0 0 8 11 (-131026520157511) true).map Grid.toRows)
private def box12263_15_gram53_right : Option (Grid 12) := box12263_15_gram53_rightRows.map Grid.ofRows
private theorem box12263_15_gram53_right_eq : splitChild? row12263Orientation.signs box12263_15_gram53_run0 0 0 8 11 (-131026520157511) true = box12263_15_gram53_right := by decide +kernel

private def box12263_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram53_left.bind (run row12263Orientation.signs 5 0xb698b986b985958665b8))).map Grid.toRows)
private def box12263_15_gram54_run0 : Option (Grid 12) := box12263_15_gram54_run0Rows.map Grid.ofRows
private theorem box12263_15_gram54_run0_eq : (box12263_15_gram53_left.bind (run row12263Orientation.signs 5 0xb698b986b985958665b8)) = box12263_15_gram54_run0 := by decide +kernel

private theorem box12263_15_gram54_run : box12263_15_gram53_left.bind (run row12263Orientation.signs 5 0xb698b986b985958665b8) = box12263_15_gram54_run0 :=
  box12263_15_gram54_run0_eq

def box12263_15_gram54 : Tree 12 := .close 5 0xb698b986b985958665b8
private theorem box12263_15_gram54_checked : box12263_15_gram54.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram54_run (by decide +kernel)

private def box12263_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram53_right.bind (run row12263Orientation.signs 3 0xb896b986b985))).map Grid.toRows)
private def box12263_15_gram55_run0 : Option (Grid 12) := box12263_15_gram55_run0Rows.map Grid.ofRows
private theorem box12263_15_gram55_run0_eq : (box12263_15_gram53_right.bind (run row12263Orientation.signs 3 0xb896b986b985)) = box12263_15_gram55_run0 := by decide +kernel

private theorem box12263_15_gram55_run : box12263_15_gram53_right.bind (run row12263Orientation.signs 3 0xb896b986b985) = box12263_15_gram55_run0 :=
  box12263_15_gram55_run0_eq

def box12263_15_gram55 : Tree 12 := .close 3 0xb896b986b985
private theorem box12263_15_gram55_checked : box12263_15_gram55.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram55_run (by decide +kernel)

def box12263_15_gram53 : Tree 12 := .split 2 0x958665b8 8 11 (-131026520157511) box12263_15_gram54 box12263_15_gram55
private theorem box12263_15_gram53_checked : box12263_15_gram53.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram53_run box12263_15_gram53_left_eq box12263_15_gram53_right_eq box12263_15_gram54_checked box12263_15_gram55_checked

def box12263_15_gram49 : Tree 12 := .split 0 0x0 8 11 (-142265425513501) box12263_15_gram50 box12263_15_gram53
private theorem box12263_15_gram49_checked : box12263_15_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram49_run box12263_15_gram49_left_eq box12263_15_gram49_right_eq box12263_15_gram50_checked box12263_15_gram53_checked

private theorem box12263_15_gram56_run : box12263_15_gram48_right.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram48_right :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram48_right

private def box12263_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram48_right 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram56_left : Option (Grid 12) := box12263_15_gram56_leftRows.map Grid.ofRows
private theorem box12263_15_gram56_left_eq : splitChild? row12263Orientation.signs box12263_15_gram48_right 0 0 8 11 (-142265425513501) false = box12263_15_gram56_left := by decide +kernel

private def box12263_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram48_right 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram56_right : Option (Grid 12) := box12263_15_gram56_rightRows.map Grid.ofRows
private theorem box12263_15_gram56_right_eq : splitChild? row12263Orientation.signs box12263_15_gram48_right 0 0 8 11 (-142265425513501) true = box12263_15_gram56_right := by decide +kernel

private def box12263_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8))).map Grid.toRows)
private def box12263_15_gram57_run0 : Option (Grid 12) := box12263_15_gram57_run0Rows.map Grid.ofRows
private theorem box12263_15_gram57_run0_eq : (box12263_15_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8)) = box12263_15_gram57_run0 := by decide +kernel

private theorem box12263_15_gram57_run : box12263_15_gram56_left.bind (run row12263Orientation.signs 3 0xb985958665b8) = box12263_15_gram57_run0 :=
  box12263_15_gram57_run0_eq

private def box12263_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram57_run0 0 0 6 8 (-86070898733552) false).map Grid.toRows)
private def box12263_15_gram57_left : Option (Grid 12) := box12263_15_gram57_leftRows.map Grid.ofRows
private theorem box12263_15_gram57_left_eq : splitChild? row12263Orientation.signs box12263_15_gram57_run0 0 0 6 8 (-86070898733552) false = box12263_15_gram57_left := by decide +kernel

private def box12263_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram57_run0 0 0 6 8 (-86070898733552) true).map Grid.toRows)
private def box12263_15_gram57_right : Option (Grid 12) := box12263_15_gram57_rightRows.map Grid.ofRows
private theorem box12263_15_gram57_right_eq : splitChild? row12263Orientation.signs box12263_15_gram57_run0 0 0 6 8 (-86070898733552) true = box12263_15_gram57_right := by decide +kernel

private def box12263_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986))).map Grid.toRows)
private def box12263_15_gram58_run0 : Option (Grid 12) := box12263_15_gram58_run0Rows.map Grid.ofRows
private theorem box12263_15_gram58_run0_eq : (box12263_15_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986)) = box12263_15_gram58_run0 := by decide +kernel

private theorem box12263_15_gram58_run : box12263_15_gram57_left.bind (run row12263Orientation.signs 10 0x3120219792868265917474ba65b8b49797b6b986) = box12263_15_gram58_run0 :=
  box12263_15_gram58_run0_eq

def box12263_15_gram58 : Tree 12 := .close 10 0x3120219792868265917474ba65b8b49797b6b986
private theorem box12263_15_gram58_checked : box12263_15_gram58.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram58_run (by decide +kernel)

private def box12263_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram57_right.bind (run row12263Orientation.signs 11 0x31202197729692868265917474ba65b8b49797b6b986))).map Grid.toRows)
private def box12263_15_gram59_run0 : Option (Grid 12) := box12263_15_gram59_run0Rows.map Grid.ofRows
private theorem box12263_15_gram59_run0_eq : (box12263_15_gram57_right.bind (run row12263Orientation.signs 11 0x31202197729692868265917474ba65b8b49797b6b986)) = box12263_15_gram59_run0 := by decide +kernel

private theorem box12263_15_gram59_run : box12263_15_gram57_right.bind (run row12263Orientation.signs 11 0x31202197729692868265917474ba65b8b49797b6b986) = box12263_15_gram59_run0 :=
  box12263_15_gram59_run0_eq

def box12263_15_gram59 : Tree 12 := .close 11 0x31202197729692868265917474ba65b8b49797b6b986
private theorem box12263_15_gram59_checked : box12263_15_gram59.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram59_run (by decide +kernel)

def box12263_15_gram57 : Tree 12 := .split 3 0xb985958665b8 6 8 (-86070898733552) box12263_15_gram58 box12263_15_gram59
private theorem box12263_15_gram57_checked : box12263_15_gram57.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram57_run box12263_15_gram57_left_eq box12263_15_gram57_right_eq box12263_15_gram58_checked box12263_15_gram59_checked

private def box12263_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram56_right.bind (run row12263Orientation.signs 26 0x312021b99286b186b1768265b19461949174817374ba64ba86b965b8b497619797b687b6b896b296b986b98595869286826565b8))).map Grid.toRows)
private def box12263_15_gram60_run0 : Option (Grid 12) := box12263_15_gram60_run0Rows.map Grid.ofRows
private theorem box12263_15_gram60_run0_eq : (box12263_15_gram56_right.bind (run row12263Orientation.signs 26 0x312021b99286b186b1768265b19461949174817374ba64ba86b965b8b497619797b687b6b896b296b986b98595869286826565b8)) = box12263_15_gram60_run0 := by decide +kernel

private theorem box12263_15_gram60_run : box12263_15_gram56_right.bind (run row12263Orientation.signs 26 0x312021b99286b186b1768265b19461949174817374ba64ba86b965b8b497619797b687b6b896b296b986b98595869286826565b8) = box12263_15_gram60_run0 :=
  box12263_15_gram60_run0_eq

def box12263_15_gram60 : Tree 12 := .close 26 0x312021b99286b186b1768265b19461949174817374ba64ba86b965b8b497619797b687b6b896b296b986b98595869286826565b8
private theorem box12263_15_gram60_checked : box12263_15_gram60.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram60_run (by decide +kernel)

def box12263_15_gram56 : Tree 12 := .split 0 0x0 8 11 (-142265425513501) box12263_15_gram57 box12263_15_gram60
private theorem box12263_15_gram56_checked : box12263_15_gram56.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram56_run box12263_15_gram56_left_eq box12263_15_gram56_right_eq box12263_15_gram57_checked box12263_15_gram60_checked

def box12263_15_gram48 : Tree 12 := .split 0 0x0 6 8 (-97309804089542) box12263_15_gram49 box12263_15_gram56
private theorem box12263_15_gram48_checked : box12263_15_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram48_run box12263_15_gram48_left_eq box12263_15_gram48_right_eq box12263_15_gram49_checked box12263_15_gram56_checked

def box12263_15_gram24 : Tree 12 := .split 0 0x0 8 11 (-164743236225480) box12263_15_gram25 box12263_15_gram48
theorem box12263_15_gram24_checked : box12263_15_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram24_run box12263_15_gram24_left_eq box12263_15_gram24_right_eq box12263_15_gram25_checked box12263_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
