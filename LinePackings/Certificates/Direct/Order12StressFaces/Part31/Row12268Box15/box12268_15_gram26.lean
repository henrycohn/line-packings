module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_15_gram26_run : box12268_15_gram25_left.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram25_left :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram25_left

private def box12268_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram25_left 0 0 6 11 (-93262376314769) false).map Grid.toRows)
private def box12268_15_gram26_left : Option (Grid 12) := box12268_15_gram26_leftRows.map Grid.ofRows
private theorem box12268_15_gram26_left_eq : splitChild? row12268Orientation.signs box12268_15_gram25_left 0 0 6 11 (-93262376314769) false = box12268_15_gram26_left := by decide +kernel

private def box12268_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram25_left 0 0 6 11 (-93262376314769) true).map Grid.toRows)
private def box12268_15_gram26_right : Option (Grid 12) := box12268_15_gram26_rightRows.map Grid.ofRows
private theorem box12268_15_gram26_right_eq : splitChild? row12268Orientation.signs box12268_15_gram25_left 0 0 6 11 (-93262376314769) true = box12268_15_gram26_right := by decide +kernel

private def box12268_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28582b5b28564b9a7b692b682b6))).map Grid.toRows)
private def box12268_15_gram27_run0 : Option (Grid 12) := box12268_15_gram27_run0Rows.map Grid.ofRows
private theorem box12268_15_gram27_run0_eq : (box12268_15_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28582b5b28564b9a7b692b682b6)) = box12268_15_gram27_run0 := by decide +kernel

private theorem box12268_15_gram27_run : box12268_15_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28582b5b28564b9a7b692b682b6) = box12268_15_gram27_run0 :=
  box12268_15_gram27_run0_eq

private def box12268_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram27_run0 0 0 6 8 (-61926785565966) false).map Grid.toRows)
private def box12268_15_gram27_left : Option (Grid 12) := box12268_15_gram27_leftRows.map Grid.ofRows
private theorem box12268_15_gram27_left_eq : splitChild? row12268Orientation.signs box12268_15_gram27_run0 0 0 6 8 (-61926785565966) false = box12268_15_gram27_left := by decide +kernel

private def box12268_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram27_run0 0 0 6 8 (-61926785565966) true).map Grid.toRows)
private def box12268_15_gram27_right : Option (Grid 12) := box12268_15_gram27_rightRows.map Grid.ofRows
private theorem box12268_15_gram27_right_eq : splitChild? row12268Orientation.signs box12268_15_gram27_run0 0 0 6 8 (-61926785565966) true = box12268_15_gram27_right := by decide +kernel

private def box12268_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram27_left.bind (run row12268Orientation.signs 32 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386a286928682b5b285a194b183a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6b386))).map Grid.toRows)
private def box12268_15_gram28_run0 : Option (Grid 12) := box12268_15_gram28_run0Rows.map Grid.ofRows
private theorem box12268_15_gram28_run0_eq : (box12268_15_gram27_left.bind (run row12268Orientation.signs 32 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386a286928682b5b285a194b183a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6b386)) = box12268_15_gram28_run0 := by decide +kernel

private def box12268_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram28_run0.bind (run row12268Orientation.signs 32 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386))).map Grid.toRows)
private def box12268_15_gram28_run32 : Option (Grid 12) := box12268_15_gram28_run32Rows.map Grid.ofRows
private theorem box12268_15_gram28_run32_eq : (box12268_15_gram28_run0.bind (run row12268Orientation.signs 32 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386)) = box12268_15_gram28_run32 := by decide +kernel

private def box12268_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram28_run32.bind (run row12268Orientation.signs 1 0xb197))).map Grid.toRows)
private def box12268_15_gram28_run64 : Option (Grid 12) := box12268_15_gram28_run64Rows.map Grid.ofRows
private theorem box12268_15_gram28_run64_eq : (box12268_15_gram28_run32.bind (run row12268Orientation.signs 1 0xb197)) = box12268_15_gram28_run64 := by decide +kernel

private theorem box12268_15_gram28_run : box12268_15_gram27_left.bind (run row12268Orientation.signs 65 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386a286928682b5b285a194b183a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6b386) = box12268_15_gram28_run64 :=
  run_from_eq row12268Orientation.signs 32 33 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386a286928682b5b285a194b183a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6b386 box12268_15_gram28_run0_eq (run_from_eq row12268Orientation.signs 32 1 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386 box12268_15_gram28_run32_eq (box12268_15_gram28_run64_eq))

def box12268_15_gram28 : Tree 12 := .close 65 0xb19797a6b1a6a98691a461a4a194a1838163a9b291b2b1a281a2a3212130321063b761b7b28591a461a4a194b183a9b291b2b1a281a2a1322130321032b8a3b7b386a286928682b5b285a194b183a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6b386
private theorem box12268_15_gram28_checked : box12268_15_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram28_run (by decide +kernel)

private def box12268_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_15_gram29_run0 : Option (Grid 12) := box12268_15_gram29_run0Rows.map Grid.ofRows
private theorem box12268_15_gram29_run0_eq : (box12268_15_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_15_gram29_run0 := by decide +kernel

private theorem box12268_15_gram29_run : box12268_15_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_15_gram29_run0 :=
  box12268_15_gram29_run0_eq

private def box12268_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram29_run0 0 0 6 11 (-103826710374963) false).map Grid.toRows)
private def box12268_15_gram29_left : Option (Grid 12) := box12268_15_gram29_leftRows.map Grid.ofRows
private theorem box12268_15_gram29_left_eq : splitChild? row12268Orientation.signs box12268_15_gram29_run0 0 0 6 11 (-103826710374963) false = box12268_15_gram29_left := by decide +kernel

private def box12268_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram29_run0 0 0 6 11 (-103826710374963) true).map Grid.toRows)
private def box12268_15_gram29_right : Option (Grid 12) := box12268_15_gram29_rightRows.map Grid.ofRows
private theorem box12268_15_gram29_right_eq : splitChild? row12268Orientation.signs box12268_15_gram29_run0 0 0 6 11 (-103826710374963) true = box12268_15_gram29_right := by decide +kernel

private def box12268_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram29_left.bind (run row12268Orientation.signs 26 0xa194a9b291b2b1a2a142b132a1323241213032b8a3b743a64296b386a286928682b5b28564b9a3b763b7a8b6a7b692b682b6b386))).map Grid.toRows)
private def box12268_15_gram30_run0 : Option (Grid 12) := box12268_15_gram30_run0Rows.map Grid.ofRows
private theorem box12268_15_gram30_run0_eq : (box12268_15_gram29_left.bind (run row12268Orientation.signs 26 0xa194a9b291b2b1a2a142b132a1323241213032b8a3b743a64296b386a286928682b5b28564b9a3b763b7a8b6a7b692b682b6b386)) = box12268_15_gram30_run0 := by decide +kernel

private theorem box12268_15_gram30_run : box12268_15_gram29_left.bind (run row12268Orientation.signs 26 0xa194a9b291b2b1a2a142b132a1323241213032b8a3b743a64296b386a286928682b5b28564b9a3b763b7a8b6a7b692b682b6b386) = box12268_15_gram30_run0 :=
  box12268_15_gram30_run0_eq

def box12268_15_gram30 : Tree 12 := .close 26 0xa194a9b291b2b1a2a142b132a1323241213032b8a3b743a64296b386a286928682b5b28564b9a3b763b7a8b6a7b692b682b6b386
private theorem box12268_15_gram30_checked : box12268_15_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram30_run (by decide +kernel)

private def box12268_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram29_right.bind (run row12268Orientation.signs 29 0x61ba61b8b19881a7b19791a4a19491b2a132213032a897a6a296a9869286b2858265b183817365b8a9b7a3b7a8b6a7b697b687b692b6b986b386))).map Grid.toRows)
private def box12268_15_gram31_run0 : Option (Grid 12) := box12268_15_gram31_run0Rows.map Grid.ofRows
private theorem box12268_15_gram31_run0_eq : (box12268_15_gram29_right.bind (run row12268Orientation.signs 29 0x61ba61b8b19881a7b19791a4a19491b2a132213032a897a6a296a9869286b2858265b183817365b8a9b7a3b7a8b6a7b697b687b692b6b986b386)) = box12268_15_gram31_run0 := by decide +kernel

private theorem box12268_15_gram31_run : box12268_15_gram29_right.bind (run row12268Orientation.signs 29 0x61ba61b8b19881a7b19791a4a19491b2a132213032a897a6a296a9869286b2858265b183817365b8a9b7a3b7a8b6a7b697b687b692b6b986b386) = box12268_15_gram31_run0 :=
  box12268_15_gram31_run0_eq

def box12268_15_gram31 : Tree 12 := .close 29 0x61ba61b8b19881a7b19791a4a19491b2a132213032a897a6a296a9869286b2858265b183817365b8a9b7a3b7a8b6a7b697b687b692b6b986b386
private theorem box12268_15_gram31_checked : box12268_15_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram31_run (by decide +kernel)

def box12268_15_gram29 : Tree 12 := .split 2 0x63b7b386 6 11 (-103826710374963) box12268_15_gram30 box12268_15_gram31
private theorem box12268_15_gram29_checked : box12268_15_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram29_run box12268_15_gram29_left_eq box12268_15_gram29_right_eq box12268_15_gram30_checked box12268_15_gram31_checked

def box12268_15_gram27 : Tree 12 := .split 10 0x82b5b28582b5b28582b5b28564b9a7b692b682b6 6 8 (-61926785565966) box12268_15_gram28 box12268_15_gram29
private theorem box12268_15_gram27_checked : box12268_15_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram27_run box12268_15_gram27_left_eq box12268_15_gram27_right_eq box12268_15_gram28_checked box12268_15_gram29_checked

private def box12268_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_15_gram32_run0 : Option (Grid 12) := box12268_15_gram32_run0Rows.map Grid.ofRows
private theorem box12268_15_gram32_run0_eq : (box12268_15_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_15_gram32_run0 := by decide +kernel

private theorem box12268_15_gram32_run : box12268_15_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_15_gram32_run0 :=
  box12268_15_gram32_run0_eq

private def box12268_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram32_run0 0 0 6 8 (-61926785565966) false).map Grid.toRows)
private def box12268_15_gram32_left : Option (Grid 12) := box12268_15_gram32_leftRows.map Grid.ofRows
private theorem box12268_15_gram32_left_eq : splitChild? row12268Orientation.signs box12268_15_gram32_run0 0 0 6 8 (-61926785565966) false = box12268_15_gram32_left := by decide +kernel

private def box12268_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram32_run0 0 0 6 8 (-61926785565966) true).map Grid.toRows)
private def box12268_15_gram32_right : Option (Grid 12) := box12268_15_gram32_rightRows.map Grid.ofRows
private theorem box12268_15_gram32_right_eq : splitChild? row12268Orientation.signs box12268_15_gram32_run0 0 0 6 8 (-61926785565966) true = box12268_15_gram32_right := by decide +kernel

private def box12268_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram32_left.bind (run row12268Orientation.signs 5 0x826565b8a9b797b6b986))).map Grid.toRows)
private def box12268_15_gram33_run0 : Option (Grid 12) := box12268_15_gram33_run0Rows.map Grid.ofRows
private theorem box12268_15_gram33_run0_eq : (box12268_15_gram32_left.bind (run row12268Orientation.signs 5 0x826565b8a9b797b6b986)) = box12268_15_gram33_run0 := by decide +kernel

private theorem box12268_15_gram33_run : box12268_15_gram32_left.bind (run row12268Orientation.signs 5 0x826565b8a9b797b6b986) = box12268_15_gram33_run0 :=
  box12268_15_gram33_run0_eq

private def box12268_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram33_run0 0 0 6 11 (-82698042254575) false).map Grid.toRows)
private def box12268_15_gram33_left : Option (Grid 12) := box12268_15_gram33_leftRows.map Grid.ofRows
private theorem box12268_15_gram33_left_eq : splitChild? row12268Orientation.signs box12268_15_gram33_run0 0 0 6 11 (-82698042254575) false = box12268_15_gram33_left := by decide +kernel

private def box12268_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram33_run0 0 0 6 11 (-82698042254575) true).map Grid.toRows)
private def box12268_15_gram33_right : Option (Grid 12) := box12268_15_gram33_rightRows.map Grid.ofRows
private theorem box12268_15_gram33_right_eq : splitChild? row12268Orientation.signs box12268_15_gram33_run0 0 0 6 11 (-82698042254575) true = box12268_15_gram33_right := by decide +kernel

private def box12268_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram33_left.bind (run row12268Orientation.signs 25 0x97212130321032a8219772b697a6a2967296a9869286826591a4a183817365b8a3b7b387a9b6a8b6a7b687b692b6b986b386))).map Grid.toRows)
private def box12268_15_gram34_run0 : Option (Grid 12) := box12268_15_gram34_run0Rows.map Grid.ofRows
private theorem box12268_15_gram34_run0_eq : (box12268_15_gram33_left.bind (run row12268Orientation.signs 25 0x97212130321032a8219772b697a6a2967296a9869286826591a4a183817365b8a3b7b387a9b6a8b6a7b687b692b6b986b386)) = box12268_15_gram34_run0 := by decide +kernel

private theorem box12268_15_gram34_run : box12268_15_gram33_left.bind (run row12268Orientation.signs 25 0x97212130321032a8219772b697a6a2967296a9869286826591a4a183817365b8a3b7b387a9b6a8b6a7b687b692b6b986b386) = box12268_15_gram34_run0 :=
  box12268_15_gram34_run0_eq

def box12268_15_gram34 : Tree 12 := .close 25 0x97212130321032a8219772b697a6a2967296a9869286826591a4a183817365b8a3b7b387a9b6a8b6a7b687b692b6b986b386
private theorem box12268_15_gram34_checked : box12268_15_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram34_run (by decide +kernel)

private def box12268_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram33_right.bind (run row12268Orientation.signs 25 0x321032a8219772b697a67296a986a2869286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b692b6b986b386))).map Grid.toRows)
private def box12268_15_gram35_run0 : Option (Grid 12) := box12268_15_gram35_run0Rows.map Grid.ofRows
private theorem box12268_15_gram35_run0_eq : (box12268_15_gram33_right.bind (run row12268Orientation.signs 25 0x321032a8219772b697a67296a986a2869286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b692b6b986b386)) = box12268_15_gram35_run0 := by decide +kernel

private theorem box12268_15_gram35_run : box12268_15_gram33_right.bind (run row12268Orientation.signs 25 0x321032a8219772b697a67296a986a2869286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b692b6b986b386) = box12268_15_gram35_run0 :=
  box12268_15_gram35_run0_eq

def box12268_15_gram35 : Tree 12 := .close 25 0x321032a8219772b697a67296a986a2869286826591a4a1838173213065b832a8a3b7b387a9b6a8b6a7b687b692b6b986b386
private theorem box12268_15_gram35_checked : box12268_15_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram35_run (by decide +kernel)

def box12268_15_gram33 : Tree 12 := .split 5 0x826565b8a9b797b6b986 6 11 (-82698042254575) box12268_15_gram34 box12268_15_gram35
private theorem box12268_15_gram33_checked : box12268_15_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram33_run box12268_15_gram33_left_eq box12268_15_gram33_right_eq box12268_15_gram34_checked box12268_15_gram35_checked

private def box12268_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram32_right.bind (run row12268Orientation.signs 9 0xa2869286826565b8a9b7a8b697b6b986a986))).map Grid.toRows)
private def box12268_15_gram36_run0 : Option (Grid 12) := box12268_15_gram36_run0Rows.map Grid.ofRows
private theorem box12268_15_gram36_run0_eq : (box12268_15_gram32_right.bind (run row12268Orientation.signs 9 0xa2869286826565b8a9b7a8b697b6b986a986)) = box12268_15_gram36_run0 := by decide +kernel

private theorem box12268_15_gram36_run : box12268_15_gram32_right.bind (run row12268Orientation.signs 9 0xa2869286826565b8a9b7a8b697b6b986a986) = box12268_15_gram36_run0 :=
  box12268_15_gram36_run0_eq

private def box12268_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram36_run0 0 0 6 11 (-82698042254575) false).map Grid.toRows)
private def box12268_15_gram36_left : Option (Grid 12) := box12268_15_gram36_leftRows.map Grid.ofRows
private theorem box12268_15_gram36_left_eq : splitChild? row12268Orientation.signs box12268_15_gram36_run0 0 0 6 11 (-82698042254575) false = box12268_15_gram36_left := by decide +kernel

private def box12268_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram36_run0 0 0 6 11 (-82698042254575) true).map Grid.toRows)
private def box12268_15_gram36_right : Option (Grid 12) := box12268_15_gram36_rightRows.map Grid.ofRows
private theorem box12268_15_gram36_right_eq : splitChild? row12268Orientation.signs box12268_15_gram36_run0 0 0 6 11 (-82698042254575) true = box12268_15_gram36_right := by decide +kernel

private def box12268_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram36_left.bind (run row12268Orientation.signs 32 0x9174718391a281a274212130321074a942a932a8a19797a674a672964296a986a28692864286826591a4a1949172213084b964a965b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_15_gram37_run0 : Option (Grid 12) := box12268_15_gram37_run0Rows.map Grid.ofRows
private theorem box12268_15_gram37_run0_eq : (box12268_15_gram36_left.bind (run row12268Orientation.signs 32 0x9174718391a281a274212130321074a942a932a8a19797a674a672964296a986a28692864286826591a4a1949172213084b964a965b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386)) = box12268_15_gram37_run0 := by decide +kernel

private def box12268_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram37_run0.bind (run row12268Orientation.signs 7 0x9174718391a281a2742121303210))).map Grid.toRows)
private def box12268_15_gram37_run32 : Option (Grid 12) := box12268_15_gram37_run32Rows.map Grid.ofRows
private theorem box12268_15_gram37_run32_eq : (box12268_15_gram37_run0.bind (run row12268Orientation.signs 7 0x9174718391a281a2742121303210)) = box12268_15_gram37_run32 := by decide +kernel

private theorem box12268_15_gram37_run : box12268_15_gram36_left.bind (run row12268Orientation.signs 39 0x9174718391a281a274212130321074a942a932a8a19797a674a672964296a986a28692864286826591a4a1949172213084b964a965b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386) = box12268_15_gram37_run32 :=
  run_from_eq row12268Orientation.signs 32 7 0x9174718391a281a274212130321074a942a932a8a19797a674a672964296a986a28692864286826591a4a1949172213084b964a965b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386 box12268_15_gram37_run0_eq (box12268_15_gram37_run32_eq)

def box12268_15_gram37 : Tree 12 := .close 39 0x9174718391a281a274212130321074a942a932a8a19797a674a672964296a986a28692864286826591a4a1949172213084b964a965b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386
private theorem box12268_15_gram37_checked : box12268_15_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_15_gram37_run (by decide +kernel)

private def box12268_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram36_right.bind (run row12268Orientation.signs 31 0x817381a2719272a192712130321032a8a3b797a6b386a2869286826591a4a1949172213065b872a832a8a3b763b7b387a9b6a8b6a7b697b687b672b6b986))).map Grid.toRows)
private def box12268_15_gram38_run0 : Option (Grid 12) := box12268_15_gram38_run0Rows.map Grid.ofRows
private theorem box12268_15_gram38_run0_eq : (box12268_15_gram36_right.bind (run row12268Orientation.signs 31 0x817381a2719272a192712130321032a8a3b797a6b386a2869286826591a4a1949172213065b872a832a8a3b763b7b387a9b6a8b6a7b697b687b672b6b986)) = box12268_15_gram38_run0 := by decide +kernel

private theorem box12268_15_gram38_run : box12268_15_gram36_right.bind (run row12268Orientation.signs 31 0x817381a2719272a192712130321032a8a3b797a6b386a2869286826591a4a1949172213065b872a832a8a3b763b7b387a9b6a8b6a7b697b687b672b6b986) = box12268_15_gram38_run0 :=
  box12268_15_gram38_run0_eq

def box12268_15_gram38 : Tree 12 := .close 31 0x817381a2719272a192712130321032a8a3b797a6b386a2869286826591a4a1949172213065b872a832a8a3b763b7b387a9b6a8b6a7b697b687b672b6b986
private theorem box12268_15_gram38_checked : box12268_15_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_15_gram38_run (by decide +kernel)

def box12268_15_gram36 : Tree 12 := .split 9 0xa2869286826565b8a9b7a8b697b6b986a986 6 11 (-82698042254575) box12268_15_gram37 box12268_15_gram38
private theorem box12268_15_gram36_checked : box12268_15_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram36_run box12268_15_gram36_left_eq box12268_15_gram36_right_eq box12268_15_gram37_checked box12268_15_gram38_checked

def box12268_15_gram32 : Tree 12 := .split 1 0xa7b6 6 8 (-61926785565966) box12268_15_gram33 box12268_15_gram36
private theorem box12268_15_gram32_checked : box12268_15_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram32_run box12268_15_gram32_left_eq box12268_15_gram32_right_eq box12268_15_gram33_checked box12268_15_gram36_checked

def box12268_15_gram26 : Tree 12 := .split 0 0x0 6 11 (-93262376314769) box12268_15_gram27 box12268_15_gram32
theorem box12268_15_gram26_checked : box12268_15_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram26_run box12268_15_gram26_left_eq box12268_15_gram26_right_eq box12268_15_gram27_checked box12268_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
