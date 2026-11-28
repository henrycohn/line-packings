module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

/-! # Gram checks for row 12268 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_14_gram24_run : box12268_14_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_14_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_14_gram12_right

private def box12268_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram12_right 0 0 6 11 (-71794378605327) false).map Grid.toRows)
private def box12268_14_gram24_left : Option (Grid 12) := box12268_14_gram24_leftRows.map Grid.ofRows
private theorem box12268_14_gram24_left_eq : splitChild? row12268Orientation.signs box12268_14_gram12_right 0 0 6 11 (-71794378605327) false = box12268_14_gram24_left := by decide +kernel

private def box12268_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram12_right 0 0 6 11 (-71794378605327) true).map Grid.toRows)
private def box12268_14_gram24_right : Option (Grid 12) := box12268_14_gram24_rightRows.map Grid.ofRows
private theorem box12268_14_gram24_right_eq : splitChild? row12268Orientation.signs box12268_14_gram12_right 0 0 6 11 (-71794378605327) true = box12268_14_gram24_right := by decide +kernel

private def box12268_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_14_gram25_run0 : Option (Grid 12) := box12268_14_gram25_run0Rows.map Grid.ofRows
private theorem box12268_14_gram25_run0_eq : (box12268_14_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_14_gram25_run0 := by decide +kernel

private theorem box12268_14_gram25_run : box12268_14_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_14_gram25_run0 :=
  box12268_14_gram25_run0_eq

private def box12268_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram25_run0 0 0 6 8 (-50403822783732) false).map Grid.toRows)
private def box12268_14_gram25_left : Option (Grid 12) := box12268_14_gram25_leftRows.map Grid.ofRows
private theorem box12268_14_gram25_left_eq : splitChild? row12268Orientation.signs box12268_14_gram25_run0 0 0 6 8 (-50403822783732) false = box12268_14_gram25_left := by decide +kernel

private def box12268_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram25_run0 0 0 6 8 (-50403822783732) true).map Grid.toRows)
private def box12268_14_gram25_right : Option (Grid 12) := box12268_14_gram25_rightRows.map Grid.ofRows
private theorem box12268_14_gram25_right_eq : splitChild? row12268Orientation.signs box12268_14_gram25_run0 0 0 6 8 (-50403822783732) true = box12268_14_gram25_right := by decide +kernel

private theorem box12268_14_gram26_run : box12268_14_gram25_left.bind (run row12268Orientation.signs 0 0x0) = box12268_14_gram25_left :=
  run_from_zero row12268Orientation.signs 0 box12268_14_gram25_left

private def box12268_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram25_left 0 0 6 11 (-93302386778635) false).map Grid.toRows)
private def box12268_14_gram26_left : Option (Grid 12) := box12268_14_gram26_leftRows.map Grid.ofRows
private theorem box12268_14_gram26_left_eq : splitChild? row12268Orientation.signs box12268_14_gram25_left 0 0 6 11 (-93302386778635) false = box12268_14_gram26_left := by decide +kernel

private def box12268_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram25_left 0 0 6 11 (-93302386778635) true).map Grid.toRows)
private def box12268_14_gram26_right : Option (Grid 12) := box12268_14_gram26_rightRows.map Grid.ofRows
private theorem box12268_14_gram26_right_eq : splitChild? row12268Orientation.signs box12268_14_gram25_left 0 0 6 11 (-93302386778635) true = box12268_14_gram26_right := by decide +kernel

private def box12268_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram26_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564b9a7b692b682b6))).map Grid.toRows)
private def box12268_14_gram27_run0 : Option (Grid 12) := box12268_14_gram27_run0Rows.map Grid.ofRows
private theorem box12268_14_gram27_run0_eq : (box12268_14_gram26_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564b9a7b692b682b6)) = box12268_14_gram27_run0 := by decide +kernel

private theorem box12268_14_gram27_run : box12268_14_gram26_left.bind (run row12268Orientation.signs 8 0x82b5b28582b5b28564b9a7b692b682b6) = box12268_14_gram27_run0 :=
  box12268_14_gram27_run0_eq

private def box12268_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram27_run0 0 0 6 8 (-61216553046243) false).map Grid.toRows)
private def box12268_14_gram27_left : Option (Grid 12) := box12268_14_gram27_leftRows.map Grid.ofRows
private theorem box12268_14_gram27_left_eq : splitChild? row12268Orientation.signs box12268_14_gram27_run0 0 0 6 8 (-61216553046243) false = box12268_14_gram27_left := by decide +kernel

private def box12268_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram27_run0 0 0 6 8 (-61216553046243) true).map Grid.toRows)
private def box12268_14_gram27_right : Option (Grid 12) := box12268_14_gram27_rightRows.map Grid.ofRows
private theorem box12268_14_gram27_right_eq : splitChild? row12268Orientation.signs box12268_14_gram27_run0 0 0 6 8 (-61216553046243) true = box12268_14_gram27_right := by decide +kernel

private def box12268_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram27_left.bind (run row12268Orientation.signs 32 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386a286928682b5b285a194a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6a986b386))).map Grid.toRows)
private def box12268_14_gram28_run0 : Option (Grid 12) := box12268_14_gram28_run0Rows.map Grid.ofRows
private theorem box12268_14_gram28_run0_eq : (box12268_14_gram27_left.bind (run row12268Orientation.signs 32 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386a286928682b5b285a194a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6a986b386)) = box12268_14_gram28_run0 := by decide +kernel

private def box12268_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram28_run0.bind (run row12268Orientation.signs 28 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386))).map Grid.toRows)
private def box12268_14_gram28_run32 : Option (Grid 12) := box12268_14_gram28_run32Rows.map Grid.ofRows
private theorem box12268_14_gram28_run32_eq : (box12268_14_gram28_run0.bind (run row12268Orientation.signs 28 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386)) = box12268_14_gram28_run32 := by decide +kernel

private theorem box12268_14_gram28_run : box12268_14_gram27_left.bind (run row12268Orientation.signs 60 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386a286928682b5b285a194a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6a986b386) = box12268_14_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 28 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386a286928682b5b285a194a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6a986b386 box12268_14_gram28_run0_eq (box12268_14_gram28_run32_eq)

def box12268_14_gram28 : Tree 12 := .close 60 0xa3212130321021b932b8a3b7b19797a6b1a671a6b38691a461a4a194b183a9b291b2b1a281a2a1326132a3212130321032b8a3b763b7b386a286928682b5b285a194a9b291b22130321032b863b7b386a286928682b5b285b1836173213032b863b7b38682b5b285b173817363b7a8b687b682b6a986b386
private theorem box12268_14_gram28_checked : box12268_14_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram28_run (by decide +kernel)

private def box12268_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_14_gram29_run0 : Option (Grid 12) := box12268_14_gram29_run0Rows.map Grid.ofRows
private theorem box12268_14_gram29_run0_eq : (box12268_14_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_14_gram29_run0 := by decide +kernel

private theorem box12268_14_gram29_run : box12268_14_gram27_right.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_14_gram29_run0 :=
  box12268_14_gram29_run0_eq

private def box12268_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram29_run0 0 0 6 11 (-104056390865289) false).map Grid.toRows)
private def box12268_14_gram29_left : Option (Grid 12) := box12268_14_gram29_leftRows.map Grid.ofRows
private theorem box12268_14_gram29_left_eq : splitChild? row12268Orientation.signs box12268_14_gram29_run0 0 0 6 11 (-104056390865289) false = box12268_14_gram29_left := by decide +kernel

private def box12268_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram29_run0 0 0 6 11 (-104056390865289) true).map Grid.toRows)
private def box12268_14_gram29_right : Option (Grid 12) := box12268_14_gram29_rightRows.map Grid.ofRows
private theorem box12268_14_gram29_right_eq : splitChild? row12268Orientation.signs box12268_14_gram29_run0 0 0 6 11 (-104056390865289) true = box12268_14_gram29_right := by decide +kernel

private def box12268_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_14_gram30_run0 : Option (Grid 12) := box12268_14_gram30_run0Rows.map Grid.ofRows
private theorem box12268_14_gram30_run0_eq : (box12268_14_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386)) = box12268_14_gram30_run0 := by decide +kernel

private theorem box12268_14_gram30_run : box12268_14_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386) = box12268_14_gram30_run0 :=
  box12268_14_gram30_run0_eq

def box12268_14_gram30 : Tree 12 := .close 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386
private theorem box12268_14_gram30_checked : box12268_14_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram30_run (by decide +kernel)

private def box12268_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram29_right.bind (run row12268Orientation.signs 32 0x21a7a19772b671a6729691a461a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b692b6b986b386))).map Grid.toRows)
private def box12268_14_gram31_run0 : Option (Grid 12) := box12268_14_gram31_run0Rows.map Grid.ofRows
private theorem box12268_14_gram31_run0_eq : (box12268_14_gram29_right.bind (run row12268Orientation.signs 32 0x21a7a19772b671a6729691a461a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b692b6b986b386)) = box12268_14_gram31_run0 := by decide +kernel

private theorem box12268_14_gram31_run : box12268_14_gram29_right.bind (run row12268Orientation.signs 32 0x21a7a19772b671a6729691a461a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b692b6b986b386) = box12268_14_gram31_run0 :=
  box12268_14_gram31_run0_eq

def box12268_14_gram31 : Tree 12 := .close 32 0x21a7a19772b671a6729691a461a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b692b6b986b386
private theorem box12268_14_gram31_checked : box12268_14_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram31_run (by decide +kernel)

def box12268_14_gram29 : Tree 12 := .split 2 0x63b7b386 6 11 (-104056390865289) box12268_14_gram30 box12268_14_gram31
private theorem box12268_14_gram29_checked : box12268_14_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram29_run box12268_14_gram29_left_eq box12268_14_gram29_right_eq box12268_14_gram30_checked box12268_14_gram31_checked

def box12268_14_gram27 : Tree 12 := .split 8 0x82b5b28582b5b28564b9a7b692b682b6 6 8 (-61216553046243) box12268_14_gram28 box12268_14_gram29
private theorem box12268_14_gram27_checked : box12268_14_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram27_run box12268_14_gram27_left_eq box12268_14_gram27_right_eq box12268_14_gram28_checked box12268_14_gram29_checked

private def box12268_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_14_gram32_run0 : Option (Grid 12) := box12268_14_gram32_run0Rows.map Grid.ofRows
private theorem box12268_14_gram32_run0_eq : (box12268_14_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_14_gram32_run0 := by decide +kernel

private theorem box12268_14_gram32_run : box12268_14_gram26_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_14_gram32_run0 :=
  box12268_14_gram32_run0_eq

private def box12268_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram32_run0 0 0 6 8 (-61216553046243) false).map Grid.toRows)
private def box12268_14_gram32_left : Option (Grid 12) := box12268_14_gram32_leftRows.map Grid.ofRows
private theorem box12268_14_gram32_left_eq : splitChild? row12268Orientation.signs box12268_14_gram32_run0 0 0 6 8 (-61216553046243) false = box12268_14_gram32_left := by decide +kernel

private def box12268_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram32_run0 0 0 6 8 (-61216553046243) true).map Grid.toRows)
private def box12268_14_gram32_right : Option (Grid 12) := box12268_14_gram32_rightRows.map Grid.ofRows
private theorem box12268_14_gram32_right_eq : splitChild? row12268Orientation.signs box12268_14_gram32_run0 0 0 6 8 (-61216553046243) true = box12268_14_gram32_right := by decide +kernel

private def box12268_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram32_left.bind (run row12268Orientation.signs 10 0x729697a6a9869286826565b8a9b7a8b697b6b986))).map Grid.toRows)
private def box12268_14_gram33_run0 : Option (Grid 12) := box12268_14_gram33_run0Rows.map Grid.ofRows
private theorem box12268_14_gram33_run0_eq : (box12268_14_gram32_left.bind (run row12268Orientation.signs 10 0x729697a6a9869286826565b8a9b7a8b697b6b986)) = box12268_14_gram33_run0 := by decide +kernel

private theorem box12268_14_gram33_run : box12268_14_gram32_left.bind (run row12268Orientation.signs 10 0x729697a6a9869286826565b8a9b7a8b697b6b986) = box12268_14_gram33_run0 :=
  box12268_14_gram33_run0_eq

private def box12268_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram33_run0 0 0 6 11 (-82548382691981) false).map Grid.toRows)
private def box12268_14_gram33_left : Option (Grid 12) := box12268_14_gram33_leftRows.map Grid.ofRows
private theorem box12268_14_gram33_left_eq : splitChild? row12268Orientation.signs box12268_14_gram33_run0 0 0 6 11 (-82548382691981) false = box12268_14_gram33_left := by decide +kernel

private def box12268_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram33_run0 0 0 6 11 (-82548382691981) true).map Grid.toRows)
private def box12268_14_gram33_right : Option (Grid 12) := box12268_14_gram33_rightRows.map Grid.ofRows
private theorem box12268_14_gram33_right_eq : splitChild? row12268Orientation.signs box12268_14_gram33_run0 0 0 6 11 (-82548382691981) true = box12268_14_gram33_right := by decide +kernel

private def box12268_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram33_left.bind (run row12268Orientation.signs 30 0x312021b932a8b197a2869286b186b285826591a461a4a194b183a18381739172213064a965b832a8a3b7b387a9b6a8b6a7b687b682b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram34_run0 : Option (Grid 12) := box12268_14_gram34_run0Rows.map Grid.ofRows
private theorem box12268_14_gram34_run0_eq : (box12268_14_gram33_left.bind (run row12268Orientation.signs 30 0x312021b932a8b197a2869286b186b285826591a461a4a194b183a18381739172213064a965b832a8a3b7b387a9b6a8b6a7b687b682b672b6b986b386)) = box12268_14_gram34_run0 := by decide +kernel

private theorem box12268_14_gram34_run : box12268_14_gram33_left.bind (run row12268Orientation.signs 30 0x312021b932a8b197a2869286b186b285826591a461a4a194b183a18381739172213064a965b832a8a3b7b387a9b6a8b6a7b687b682b672b6b986b386) = box12268_14_gram34_run0 :=
  box12268_14_gram34_run0_eq

def box12268_14_gram34 : Tree 12 := .close 30 0x312021b932a8b197a2869286b186b285826591a461a4a194b183a18381739172213064a965b832a8a3b7b387a9b6a8b6a7b687b682b672b6b986b386
private theorem box12268_14_gram34_checked : box12268_14_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram34_run (by decide +kernel)

private def box12268_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram33_right.bind (run row12268Orientation.signs 23 0x61ba61b8b1a8b1a781a7b19791a4a194b183a18381739172213032a8a3b7b387a9b6a8b6a7b687b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram35_run0 : Option (Grid 12) := box12268_14_gram35_run0Rows.map Grid.ofRows
private theorem box12268_14_gram35_run0_eq : (box12268_14_gram33_right.bind (run row12268Orientation.signs 23 0x61ba61b8b1a8b1a781a7b19791a4a194b183a18381739172213032a8a3b7b387a9b6a8b6a7b687b672b6b986b386)) = box12268_14_gram35_run0 := by decide +kernel

private theorem box12268_14_gram35_run : box12268_14_gram33_right.bind (run row12268Orientation.signs 23 0x61ba61b8b1a8b1a781a7b19791a4a194b183a18381739172213032a8a3b7b387a9b6a8b6a7b687b672b6b986b386) = box12268_14_gram35_run0 :=
  box12268_14_gram35_run0_eq

def box12268_14_gram35 : Tree 12 := .close 23 0x61ba61b8b1a8b1a781a7b19791a4a194b183a18381739172213032a8a3b7b387a9b6a8b6a7b687b672b6b986b386
private theorem box12268_14_gram35_checked : box12268_14_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram35_run (by decide +kernel)

def box12268_14_gram33 : Tree 12 := .split 10 0x729697a6a9869286826565b8a9b7a8b697b6b986 6 11 (-82548382691981) box12268_14_gram34 box12268_14_gram35
private theorem box12268_14_gram33_checked : box12268_14_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram33_run box12268_14_gram33_left_eq box12268_14_gram33_right_eq box12268_14_gram34_checked box12268_14_gram35_checked

private def box12268_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram32_right.bind (run row12268Orientation.signs 8 0xa2869286826565b8a9b7a8b697b6b986))).map Grid.toRows)
private def box12268_14_gram36_run0 : Option (Grid 12) := box12268_14_gram36_run0Rows.map Grid.ofRows
private theorem box12268_14_gram36_run0_eq : (box12268_14_gram32_right.bind (run row12268Orientation.signs 8 0xa2869286826565b8a9b7a8b697b6b986)) = box12268_14_gram36_run0 := by decide +kernel

private theorem box12268_14_gram36_run : box12268_14_gram32_right.bind (run row12268Orientation.signs 8 0xa2869286826565b8a9b7a8b697b6b986) = box12268_14_gram36_run0 :=
  box12268_14_gram36_run0_eq

private def box12268_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram36_run0 0 0 6 11 (-82548382691981) false).map Grid.toRows)
private def box12268_14_gram36_left : Option (Grid 12) := box12268_14_gram36_leftRows.map Grid.ofRows
private theorem box12268_14_gram36_left_eq : splitChild? row12268Orientation.signs box12268_14_gram36_run0 0 0 6 11 (-82548382691981) false = box12268_14_gram36_left := by decide +kernel

private def box12268_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram36_run0 0 0 6 11 (-82548382691981) true).map Grid.toRows)
private def box12268_14_gram36_right : Option (Grid 12) := box12268_14_gram36_rightRows.map Grid.ofRows
private theorem box12268_14_gram36_right_eq : splitChild? row12268Orientation.signs box12268_14_gram36_run0 0 0 6 11 (-82548382691981) true = box12268_14_gram36_right := by decide +kernel

private def box12268_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram36_left.bind (run row12268Orientation.signs 31 0x312021ba32a8b1a7b197a19797a6a986b286a286826591a4a194b18381739172a132213065b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram37_run0 : Option (Grid 12) := box12268_14_gram37_run0Rows.map Grid.ofRows
private theorem box12268_14_gram37_run0_eq : (box12268_14_gram36_left.bind (run row12268Orientation.signs 31 0x312021ba32a8b1a7b197a19797a6a986b286a286826591a4a194b18381739172a132213065b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386)) = box12268_14_gram37_run0 := by decide +kernel

private theorem box12268_14_gram37_run : box12268_14_gram36_left.bind (run row12268Orientation.signs 31 0x312021ba32a8b1a7b197a19797a6a986b286a286826591a4a194b18381739172a132213065b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386) = box12268_14_gram37_run0 :=
  box12268_14_gram37_run0_eq

def box12268_14_gram37 : Tree 12 := .close 31 0x312021ba32a8b1a7b197a19797a6a986b286a286826591a4a194b18381739172a132213065b872a832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386
private theorem box12268_14_gram37_checked : box12268_14_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram37_run (by decide +kernel)

private def box12268_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram36_right.bind (run row12268Orientation.signs 24 0x97212130321032a897a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram38_run0 : Option (Grid 12) := box12268_14_gram38_run0Rows.map Grid.ofRows
private theorem box12268_14_gram38_run0_eq : (box12268_14_gram36_right.bind (run row12268Orientation.signs 24 0x97212130321032a897a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386)) = box12268_14_gram38_run0 := by decide +kernel

private theorem box12268_14_gram38_run : box12268_14_gram36_right.bind (run row12268Orientation.signs 24 0x97212130321032a897a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386) = box12268_14_gram38_run0 :=
  box12268_14_gram38_run0_eq

def box12268_14_gram38 : Tree 12 := .close 24 0x97212130321032a897a67296a2869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b697b687b672b6b986b386
private theorem box12268_14_gram38_checked : box12268_14_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram38_run (by decide +kernel)

def box12268_14_gram36 : Tree 12 := .split 8 0xa2869286826565b8a9b7a8b697b6b986 6 11 (-82548382691981) box12268_14_gram37 box12268_14_gram38
private theorem box12268_14_gram36_checked : box12268_14_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram36_run box12268_14_gram36_left_eq box12268_14_gram36_right_eq box12268_14_gram37_checked box12268_14_gram38_checked

def box12268_14_gram32 : Tree 12 := .split 1 0xa7b6 6 8 (-61216553046243) box12268_14_gram33 box12268_14_gram36
private theorem box12268_14_gram32_checked : box12268_14_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram32_run box12268_14_gram32_left_eq box12268_14_gram32_right_eq box12268_14_gram33_checked box12268_14_gram36_checked

def box12268_14_gram26 : Tree 12 := .split 0 0x0 6 11 (-93302386778635) box12268_14_gram27 box12268_14_gram32
private theorem box12268_14_gram26_checked : box12268_14_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram26_run box12268_14_gram26_left_eq box12268_14_gram26_right_eq box12268_14_gram27_checked box12268_14_gram32_checked

private def box12268_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram25_right.bind (run row12268Orientation.signs 1 0x87a6))).map Grid.toRows)
private def box12268_14_gram39_run0 : Option (Grid 12) := box12268_14_gram39_run0Rows.map Grid.ofRows
private theorem box12268_14_gram39_run0_eq : (box12268_14_gram25_right.bind (run row12268Orientation.signs 1 0x87a6)) = box12268_14_gram39_run0 := by decide +kernel

private theorem box12268_14_gram39_run : box12268_14_gram25_right.bind (run row12268Orientation.signs 1 0x87a6) = box12268_14_gram39_run0 :=
  box12268_14_gram39_run0_eq

private def box12268_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram39_run0 0 0 6 11 (-93302386778635) false).map Grid.toRows)
private def box12268_14_gram39_left : Option (Grid 12) := box12268_14_gram39_leftRows.map Grid.ofRows
private theorem box12268_14_gram39_left_eq : splitChild? row12268Orientation.signs box12268_14_gram39_run0 0 0 6 11 (-93302386778635) false = box12268_14_gram39_left := by decide +kernel

private def box12268_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram39_run0 0 0 6 11 (-93302386778635) true).map Grid.toRows)
private def box12268_14_gram39_right : Option (Grid 12) := box12268_14_gram39_rightRows.map Grid.ofRows
private theorem box12268_14_gram39_right_eq : splitChild? row12268Orientation.signs box12268_14_gram39_run0 0 0 6 11 (-93302386778635) true = box12268_14_gram39_right := by decide +kernel

private def box12268_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_14_gram40_run0 : Option (Grid 12) := box12268_14_gram40_run0Rows.map Grid.ofRows
private theorem box12268_14_gram40_run0_eq : (box12268_14_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_14_gram40_run0 := by decide +kernel

private theorem box12268_14_gram40_run : box12268_14_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_14_gram40_run0 :=
  box12268_14_gram40_run0_eq

private def box12268_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram40_run0 0 0 6 8 (-39591092521221) false).map Grid.toRows)
private def box12268_14_gram40_left : Option (Grid 12) := box12268_14_gram40_leftRows.map Grid.ofRows
private theorem box12268_14_gram40_left_eq : splitChild? row12268Orientation.signs box12268_14_gram40_run0 0 0 6 8 (-39591092521221) false = box12268_14_gram40_left := by decide +kernel

private def box12268_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram40_run0 0 0 6 8 (-39591092521221) true).map Grid.toRows)
private def box12268_14_gram40_right : Option (Grid 12) := box12268_14_gram40_rightRows.map Grid.ofRows
private theorem box12268_14_gram40_right_eq : splitChild? row12268Orientation.signs box12268_14_gram40_run0 0 0 6 8 (-39591092521221) true = box12268_14_gram40_right := by decide +kernel

private def box12268_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386))).map Grid.toRows)
private def box12268_14_gram41_run0 : Option (Grid 12) := box12268_14_gram41_run0Rows.map Grid.ofRows
private theorem box12268_14_gram41_run0_eq : (box12268_14_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386)) = box12268_14_gram41_run0 := by decide +kernel

private theorem box12268_14_gram41_run : box12268_14_gram40_left.bind (run row12268Orientation.signs 3 0x63b782b6b386) = box12268_14_gram41_run0 :=
  box12268_14_gram41_run0_eq

private def box12268_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram41_run0 0 0 6 11 (-104056390865289) false).map Grid.toRows)
private def box12268_14_gram41_left : Option (Grid 12) := box12268_14_gram41_leftRows.map Grid.ofRows
private theorem box12268_14_gram41_left_eq : splitChild? row12268Orientation.signs box12268_14_gram41_run0 0 0 6 11 (-104056390865289) false = box12268_14_gram41_left := by decide +kernel

private def box12268_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram41_run0 0 0 6 11 (-104056390865289) true).map Grid.toRows)
private def box12268_14_gram41_right : Option (Grid 12) := box12268_14_gram41_rightRows.map Grid.ofRows
private theorem box12268_14_gram41_right_eq : splitChild? row12268Orientation.signs box12268_14_gram41_run0 0 0 6 11 (-104056390865289) true = box12268_14_gram41_right := by decide +kernel

private def box12268_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram41_left.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386a38632864031213075b872a8a3b763b787a674a643a6549642969586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386))).map Grid.toRows)
private def box12268_14_gram42_run0 : Option (Grid 12) := box12268_14_gram42_run0Rows.map Grid.ofRows
private theorem box12268_14_gram42_run0_eq : (box12268_14_gram41_left.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386a38632864031213075b872a8a3b763b787a674a643a6549642969586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386)) = box12268_14_gram42_run0 := by decide +kernel

private def box12268_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram42_run0.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386))).map Grid.toRows)
private def box12268_14_gram42_run32 : Option (Grid 12) := box12268_14_gram42_run32Rows.map Grid.ofRows
private theorem box12268_14_gram42_run32_eq : (box12268_14_gram42_run0.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386)) = box12268_14_gram42_run32 := by decide +kernel

private def box12268_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram42_run32.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a0424031213043103210))).map Grid.toRows)
private def box12268_14_gram42_run64 : Option (Grid 12) := box12268_14_gram42_run64Rows.map Grid.ofRows
private theorem box12268_14_gram42_run64_eq : (box12268_14_gram42_run32.bind (run row12268Orientation.signs 32 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a0424031213043103210)) = box12268_14_gram42_run64 := by decide +kernel

private def box12268_14_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram42_run64.bind (run row12268Orientation.signs 7 0x432143a032a02130321042b9a086))).map Grid.toRows)
private def box12268_14_gram42_run96 : Option (Grid 12) := box12268_14_gram42_run96Rows.map Grid.ofRows
private theorem box12268_14_gram42_run96_eq : (box12268_14_gram42_run64.bind (run row12268Orientation.signs 7 0x432143a032a02130321042b9a086)) = box12268_14_gram42_run96 := by decide +kernel

private theorem box12268_14_gram42_run : box12268_14_gram41_left.bind (run row12268Orientation.signs 103 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386a38632864031213075b872a8a3b763b787a674a643a6549642969586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386) = box12268_14_gram42_run96 :=
  run_from_eq row12268Orientation.signs 32 71 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386a38632864031213075b872a8a3b763b787a674a643a6549642969586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386 box12268_14_gram42_run0_eq (run_from_eq row12268Orientation.signs 32 39 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386 box12268_14_gram42_run32_eq (run_from_eq row12268Orientation.signs 32 7 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a0424031213043103210 box12268_14_gram42_run64_eq (box12268_14_gram42_run96_eq)))

def box12268_14_gram42 : Tree 12 := .close 103 0x432143a032a02130321042b9a086a27632a421a4729442a380737453b4a26052a342a042a1324271403142a032a021304310321070a8a3b7b3863286a086507374536052a042403121304310321070a860a863b7549743a6b386a3863286507370637453a042a041403121304310321053b8a3b763b7549743a6b386a1324031213043103210a3b763b743a6b386a38632864031213075b872a8a3b763b787a674a643a6549642969586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b687b692b682b672b6b386
private theorem box12268_14_gram42_checked : box12268_14_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram42_run (by decide +kernel)

private def box12268_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram41_right.bind (run row12268Orientation.signs 30 0x312021bab197a19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_14_gram43_run0 : Option (Grid 12) := box12268_14_gram43_run0Rows.map Grid.ofRows
private theorem box12268_14_gram43_run0_eq : (box12268_14_gram41_right.bind (run row12268Orientation.signs 30 0x312021bab197a19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386)) = box12268_14_gram43_run0 := by decide +kernel

private theorem box12268_14_gram43_run : box12268_14_gram41_right.bind (run row12268Orientation.signs 30 0x312021bab197a19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386) = box12268_14_gram43_run0 :=
  box12268_14_gram43_run0_eq

def box12268_14_gram43 : Tree 12 := .close 30 0x312021bab197a19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386
private theorem box12268_14_gram43_checked : box12268_14_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram43_run (by decide +kernel)

def box12268_14_gram41 : Tree 12 := .split 3 0x63b782b6b386 6 11 (-104056390865289) box12268_14_gram42 box12268_14_gram43
private theorem box12268_14_gram41_checked : box12268_14_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram41_run box12268_14_gram41_left_eq box12268_14_gram41_right_eq box12268_14_gram42_checked box12268_14_gram43_checked

private theorem box12268_14_gram44_run : box12268_14_gram40_right.bind (run row12268Orientation.signs 0 0x0) = box12268_14_gram40_right :=
  run_from_zero row12268Orientation.signs 0 box12268_14_gram40_right

private def box12268_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram40_right 0 0 6 11 (-104056390865289) false).map Grid.toRows)
private def box12268_14_gram44_left : Option (Grid 12) := box12268_14_gram44_leftRows.map Grid.ofRows
private theorem box12268_14_gram44_left_eq : splitChild? row12268Orientation.signs box12268_14_gram40_right 0 0 6 11 (-104056390865289) false = box12268_14_gram44_left := by decide +kernel

private def box12268_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram40_right 0 0 6 11 (-104056390865289) true).map Grid.toRows)
private def box12268_14_gram44_right : Option (Grid 12) := box12268_14_gram44_rightRows.map Grid.ofRows
private theorem box12268_14_gram44_right_eq : splitChild? row12268Orientation.signs box12268_14_gram40_right 0 0 6 11 (-104056390865289) true = box12268_14_gram44_right := by decide +kernel

private def box12268_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram44_left.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b872a8a3b763b7549797a687a6b4a684a674a6a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram45_run0 : Option (Grid 12) := box12268_14_gram45_run0Rows.map Grid.ofRows
private theorem box12268_14_gram45_run0_eq : (box12268_14_gram44_left.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b872a8a3b763b7549797a687a6b4a684a674a6a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b672b6b986b386)) = box12268_14_gram45_run0 := by decide +kernel

private def box12268_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram45_run0.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b8))).map Grid.toRows)
private def box12268_14_gram45_run32 : Option (Grid 12) := box12268_14_gram45_run32Rows.map Grid.ofRows
private theorem box12268_14_gram45_run32_eq : (box12268_14_gram45_run0.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b8)) = box12268_14_gram45_run32 := by decide +kernel

private def box12268_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram45_run32.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b063745360824031213043103210))).map Grid.toRows)
private def box12268_14_gram45_run64 : Option (Grid 12) := box12268_14_gram45_run64Rows.map Grid.ofRows
private theorem box12268_14_gram45_run64_eq : (box12268_14_gram45_run32.bind (run row12268Orientation.signs 32 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b063745360824031213043103210)) = box12268_14_gram45_run64 := by decide +kernel

private def box12268_14_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram45_run64.bind (run row12268Orientation.signs 22 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a132927142714231))).map Grid.toRows)
private def box12268_14_gram45_run96 : Option (Grid 12) := box12268_14_gram45_run96Rows.map Grid.ofRows
private theorem box12268_14_gram45_run96_eq : (box12268_14_gram45_run64.bind (run row12268Orientation.signs 22 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a132927142714231)) = box12268_14_gram45_run96 := by decide +kernel

private theorem box12268_14_gram45_run : box12268_14_gram44_left.bind (run row12268Orientation.signs 118 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b872a8a3b763b7549797a687a6b4a684a674a6a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b672b6b986b386) = box12268_14_gram45_run96 :=
  run_from_eq row12268Orientation.signs 32 86 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b872a8a3b763b7549797a687a6b4a684a674a6a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b672b6b986b386 box12268_14_gram45_run0_eq (run_from_eq row12268Orientation.signs 32 54 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b8 box12268_14_gram45_run32_eq (run_from_eq row12268Orientation.signs 32 22 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b063745360824031213043103210 box12268_14_gram45_run64_eq (box12268_14_gram45_run96_eq)))

def box12268_14_gram45 : Tree 12 := .close 118 0xa432a3413241423143212130321042b9a3b743b774a6219661a491747453b4a254a2a142a13292714271423142b06480613021304310321084a674a643a6429632867453403142a0648021304310321063b7549743a6b3863286b0869174b06374536082403121304310321053b860a863b743a6b386a3863286a082403121304310a3b763b743a6b386a08691a46032a04140313210a3b763b7b386a38632864375a132213054ba75b853b872a8a3b763b7549797a687a6b4a684a674a6a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b672b6b986b386
private theorem box12268_14_gram45_checked : box12268_14_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram45_run (by decide +kernel)

private def box12268_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram44_right.bind (run row12268Orientation.signs 32 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a38691a491b2b1a26082a132603221303210a3b763b7b386213032a8a3b763b772a6a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram46_run0 : Option (Grid 12) := box12268_14_gram46_run0Rows.map Grid.ofRows
private theorem box12268_14_gram46_run0_eq : (box12268_14_gram44_right.bind (run row12268Orientation.signs 32 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a38691a491b2b1a26082a132603221303210a3b763b7b386213032a8a3b763b772a6a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386)) = box12268_14_gram46_run0 := by decide +kernel

private def box12268_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram46_run0.bind (run row12268Orientation.signs 32 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a386))).map Grid.toRows)
private def box12268_14_gram46_run32 : Option (Grid 12) := box12268_14_gram46_run32Rows.map Grid.ofRows
private theorem box12268_14_gram46_run32_eq : (box12268_14_gram46_run0.bind (run row12268Orientation.signs 32 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a386)) = box12268_14_gram46_run32 := by decide +kernel

private theorem box12268_14_gram46_run : box12268_14_gram44_right.bind (run row12268Orientation.signs 64 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a38691a491b2b1a26082a132603221303210a3b763b7b386213032a8a3b763b772a6a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386) = box12268_14_gram46_run32 :=
  run_from_eq row12268Orientation.signs 32 32 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a38691a491b2b1a26082a132603221303210a3b763b7b386213032a8a3b763b772a6a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386 box12268_14_gram46_run0_eq (box12268_14_gram46_run32_eq)

def box12268_14_gram46 : Tree 12 := .close 64 0x6532321053b82196619491b2b1a2b18691a4a194619491b281a2a1329271613021303210b19791a4a19491b2a13292712130321032a8a3b763b7b197b386a38691a491b2b1a26082a132603221303210a3b763b7b386213032a8a3b763b772a6a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386
private theorem box12268_14_gram46_checked : box12268_14_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram46_run (by decide +kernel)

def box12268_14_gram44 : Tree 12 := .split 0 0x0 6 11 (-104056390865289) box12268_14_gram45 box12268_14_gram46
private theorem box12268_14_gram44_checked : box12268_14_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram44_run box12268_14_gram44_left_eq box12268_14_gram44_right_eq box12268_14_gram45_checked box12268_14_gram46_checked

def box12268_14_gram40 : Tree 12 := .split 2 0x63b7b386 6 8 (-39591092521221) box12268_14_gram41 box12268_14_gram44
private theorem box12268_14_gram40_checked : box12268_14_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram40_run box12268_14_gram40_left_eq box12268_14_gram40_right_eq box12268_14_gram41_checked box12268_14_gram44_checked

private def box12268_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_14_gram47_run0 : Option (Grid 12) := box12268_14_gram47_run0Rows.map Grid.ofRows
private theorem box12268_14_gram47_run0_eq : (box12268_14_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_14_gram47_run0 := by decide +kernel

private theorem box12268_14_gram47_run : box12268_14_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_14_gram47_run0 :=
  box12268_14_gram47_run0_eq

private def box12268_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram47_run0 0 0 6 8 (-39591092521221) false).map Grid.toRows)
private def box12268_14_gram47_left : Option (Grid 12) := box12268_14_gram47_leftRows.map Grid.ofRows
private theorem box12268_14_gram47_left_eq : splitChild? row12268Orientation.signs box12268_14_gram47_run0 0 0 6 8 (-39591092521221) false = box12268_14_gram47_left := by decide +kernel

private def box12268_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram47_run0 0 0 6 8 (-39591092521221) true).map Grid.toRows)
private def box12268_14_gram47_right : Option (Grid 12) := box12268_14_gram47_rightRows.map Grid.ofRows
private theorem box12268_14_gram47_right_eq : splitChild? row12268Orientation.signs box12268_14_gram47_run0 0 0 6 8 (-39591092521221) true = box12268_14_gram47_right := by decide +kernel

private def box12268_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram47_left.bind (run row12268Orientation.signs 14 0x32102130321021303210213032a8a2869286826565b8a3b7a8b6b386))).map Grid.toRows)
private def box12268_14_gram48_run0 : Option (Grid 12) := box12268_14_gram48_run0Rows.map Grid.ofRows
private theorem box12268_14_gram48_run0_eq : (box12268_14_gram47_left.bind (run row12268Orientation.signs 14 0x32102130321021303210213032a8a2869286826565b8a3b7a8b6b386)) = box12268_14_gram48_run0 := by decide +kernel

private theorem box12268_14_gram48_run : box12268_14_gram47_left.bind (run row12268Orientation.signs 14 0x32102130321021303210213032a8a2869286826565b8a3b7a8b6b386) = box12268_14_gram48_run0 :=
  box12268_14_gram48_run0_eq

private def box12268_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram48_run0 0 0 6 11 (-82548382691981) false).map Grid.toRows)
private def box12268_14_gram48_left : Option (Grid 12) := box12268_14_gram48_leftRows.map Grid.ofRows
private theorem box12268_14_gram48_left_eq : splitChild? row12268Orientation.signs box12268_14_gram48_run0 0 0 6 11 (-82548382691981) false = box12268_14_gram48_left := by decide +kernel

private def box12268_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram48_run0 0 0 6 11 (-82548382691981) true).map Grid.toRows)
private def box12268_14_gram48_right : Option (Grid 12) := box12268_14_gram48_rightRows.map Grid.ofRows
private theorem box12268_14_gram48_right_eq : splitChild? row12268Orientation.signs box12268_14_gram48_run0 0 0 6 11 (-82548382691981) true = box12268_14_gram48_right := by decide +kernel

private def box12268_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram48_left.bind (run row12268Orientation.signs 28 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_14_gram49_run0 : Option (Grid 12) := box12268_14_gram49_run0Rows.map Grid.ofRows
private theorem box12268_14_gram49_run0_eq : (box12268_14_gram48_left.bind (run row12268Orientation.signs 28 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7a8b6a7b697b687b672b6b986b386)) = box12268_14_gram49_run0 := by decide +kernel

private theorem box12268_14_gram49_run : box12268_14_gram48_left.bind (run row12268Orientation.signs 28 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7a8b6a7b697b687b672b6b986b386) = box12268_14_gram49_run0 :=
  box12268_14_gram49_run0_eq

def box12268_14_gram49 : Tree 12 := .close 28 0xa19491a2a1322130321032a8a3b7a9b6b386a28692868265a1949172213065b872a832a8a9b7a3b763b7a8b6a7b697b687b672b6b986b386
private theorem box12268_14_gram49_checked : box12268_14_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram49_run (by decide +kernel)

private def box12268_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram48_right.bind (run row12268Orientation.signs 28 0x71927291927197212130321032a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986))).map Grid.toRows)
private def box12268_14_gram50_run0 : Option (Grid 12) := box12268_14_gram50_run0Rows.map Grid.ofRows
private theorem box12268_14_gram50_run0_eq : (box12268_14_gram48_right.bind (run row12268Orientation.signs 28 0x71927291927197212130321032a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986)) = box12268_14_gram50_run0 := by decide +kernel

private theorem box12268_14_gram50_run : box12268_14_gram48_right.bind (run row12268Orientation.signs 28 0x71927291927197212130321032a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986) = box12268_14_gram50_run0 :=
  box12268_14_gram50_run0_eq

def box12268_14_gram50 : Tree 12 := .close 28 0x71927291927197212130321032a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986
private theorem box12268_14_gram50_checked : box12268_14_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram50_run (by decide +kernel)

def box12268_14_gram48 : Tree 12 := .split 14 0x32102130321021303210213032a8a2869286826565b8a3b7a8b6b386 6 11 (-82548382691981) box12268_14_gram49 box12268_14_gram50
private theorem box12268_14_gram48_checked : box12268_14_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram48_run box12268_14_gram48_left_eq box12268_14_gram48_right_eq box12268_14_gram49_checked box12268_14_gram50_checked

private def box12268_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram47_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6))).map Grid.toRows)
private def box12268_14_gram51_run0 : Option (Grid 12) := box12268_14_gram51_run0Rows.map Grid.ofRows
private theorem box12268_14_gram51_run0_eq : (box12268_14_gram47_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6)) = box12268_14_gram51_run0 := by decide +kernel

private theorem box12268_14_gram51_run : box12268_14_gram47_right.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6) = box12268_14_gram51_run0 :=
  box12268_14_gram51_run0_eq

private def box12268_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram51_run0 0 0 6 11 (-82548382691981) false).map Grid.toRows)
private def box12268_14_gram51_left : Option (Grid 12) := box12268_14_gram51_leftRows.map Grid.ofRows
private theorem box12268_14_gram51_left_eq : splitChild? row12268Orientation.signs box12268_14_gram51_run0 0 0 6 11 (-82548382691981) false = box12268_14_gram51_left := by decide +kernel

private def box12268_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram51_run0 0 0 6 11 (-82548382691981) true).map Grid.toRows)
private def box12268_14_gram51_right : Option (Grid 12) := box12268_14_gram51_rightRows.map Grid.ofRows
private theorem box12268_14_gram51_right_eq : splitChild? row12268Orientation.signs box12268_14_gram51_run0 0 0 6 11 (-82548382691981) true = box12268_14_gram51_right := by decide +kernel

private def box12268_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram51_left.bind (run row12268Orientation.signs 32 0xa19491b2b1a2a142a1322130321032a8a3b7b197a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b697b687b6b986b3863210))).map Grid.toRows)
private def box12268_14_gram52_run0 : Option (Grid 12) := box12268_14_gram52_run0Rows.map Grid.ofRows
private theorem box12268_14_gram52_run0_eq : (box12268_14_gram51_left.bind (run row12268Orientation.signs 32 0xa19491b2b1a2a142a1322130321032a8a3b7b197a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b697b687b6b986b3863210)) = box12268_14_gram52_run0 := by decide +kernel

private theorem box12268_14_gram52_run : box12268_14_gram51_left.bind (run row12268Orientation.signs 32 0xa19491b2b1a2a142a1322130321032a8a3b7b197a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b697b687b6b986b3863210) = box12268_14_gram52_run0 :=
  box12268_14_gram52_run0_eq

def box12268_14_gram52 : Tree 12 := .close 32 0xa19491b2b1a2a142a1322130321032a8a3b7b197a9b64296b386b286a28692868265213064b965b832a8a9b7a3b763b7b387a8b6a7b697b687b6b986b3863210
private theorem box12268_14_gram52_checked : box12268_14_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram52_run (by decide +kernel)

private def box12268_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram51_right.bind (run row12268Orientation.signs 21 0x865353626352321053a832a8a3b763b7a586b3868265213065b832a8a3b763b7b387a8b6a7b687b63210))).map Grid.toRows)
private def box12268_14_gram53_run0 : Option (Grid 12) := box12268_14_gram53_run0Rows.map Grid.ofRows
private theorem box12268_14_gram53_run0_eq : (box12268_14_gram51_right.bind (run row12268Orientation.signs 21 0x865353626352321053a832a8a3b763b7a586b3868265213065b832a8a3b763b7b387a8b6a7b687b63210)) = box12268_14_gram53_run0 := by decide +kernel

private theorem box12268_14_gram53_run : box12268_14_gram51_right.bind (run row12268Orientation.signs 21 0x865353626352321053a832a8a3b763b7a586b3868265213065b832a8a3b763b7b387a8b6a7b687b63210) = box12268_14_gram53_run0 :=
  box12268_14_gram53_run0_eq

def box12268_14_gram53 : Tree 12 := .close 21 0x865353626352321053a832a8a3b763b7a586b3868265213065b832a8a3b763b7b387a8b6a7b687b63210
private theorem box12268_14_gram53_checked : box12268_14_gram53.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram53_run (by decide +kernel)

def box12268_14_gram51 : Tree 12 := .split 9 0x213032a8a375a586a286826565b8a3b7a8b6 6 11 (-82548382691981) box12268_14_gram52 box12268_14_gram53
private theorem box12268_14_gram51_checked : box12268_14_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram51_run box12268_14_gram51_left_eq box12268_14_gram51_right_eq box12268_14_gram52_checked box12268_14_gram53_checked

def box12268_14_gram47 : Tree 12 := .split 1 0xa7b6 6 8 (-39591092521221) box12268_14_gram48 box12268_14_gram51
private theorem box12268_14_gram47_checked : box12268_14_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram47_run box12268_14_gram47_left_eq box12268_14_gram47_right_eq box12268_14_gram48_checked box12268_14_gram51_checked

def box12268_14_gram39 : Tree 12 := .split 1 0x87a6 6 11 (-93302386778635) box12268_14_gram40 box12268_14_gram47
private theorem box12268_14_gram39_checked : box12268_14_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram39_run box12268_14_gram39_left_eq box12268_14_gram39_right_eq box12268_14_gram40_checked box12268_14_gram47_checked

def box12268_14_gram25 : Tree 12 := .split 1 0xa7b6 6 8 (-50403822783732) box12268_14_gram26 box12268_14_gram39
private theorem box12268_14_gram25_checked : box12268_14_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram25_run box12268_14_gram25_left_eq box12268_14_gram25_right_eq box12268_14_gram26_checked box12268_14_gram39_checked

private def box12268_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12268_14_gram54_run0 : Option (Grid 12) := box12268_14_gram54_run0Rows.map Grid.ofRows
private theorem box12268_14_gram54_run0_eq : (box12268_14_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6)) = box12268_14_gram54_run0 := by decide +kernel

private theorem box12268_14_gram54_run : box12268_14_gram24_right.bind (run row12268Orientation.signs 2 0xa6b7a7b6) = box12268_14_gram54_run0 :=
  box12268_14_gram54_run0_eq

def box12268_14_gram54 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12268_14_gram54_checked : box12268_14_gram54.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram54_run (by decide +kernel)

def box12268_14_gram24 : Tree 12 := .split 0 0x0 6 11 (-71794378605327) box12268_14_gram25 box12268_14_gram54
theorem box12268_14_gram24_checked : box12268_14_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram24_run box12268_14_gram24_left_eq box12268_14_gram24_right_eq box12268_14_gram25_checked box12268_14_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
