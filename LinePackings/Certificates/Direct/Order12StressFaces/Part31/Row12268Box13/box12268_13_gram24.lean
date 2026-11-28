module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box13.Bounds

/-! # Gram checks for row 12268 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_13_gram24_run : box12268_13_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram12_right

private def box12268_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram12_right 0 0 6 11 (-71446237879839) false).map Grid.toRows)
private def box12268_13_gram24_left : Option (Grid 12) := box12268_13_gram24_leftRows.map Grid.ofRows
private theorem box12268_13_gram24_left_eq : splitChild? row12268Orientation.signs box12268_13_gram12_right 0 0 6 11 (-71446237879839) false = box12268_13_gram24_left := by decide +kernel

private def box12268_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram12_right 0 0 6 11 (-71446237879839) true).map Grid.toRows)
private def box12268_13_gram24_right : Option (Grid 12) := box12268_13_gram24_rightRows.map Grid.ofRows
private theorem box12268_13_gram24_right_eq : splitChild? row12268Orientation.signs box12268_13_gram12_right 0 0 6 11 (-71446237879839) true = box12268_13_gram24_right := by decide +kernel

private def box12268_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12268_13_gram25_run0 : Option (Grid 12) := box12268_13_gram25_run0Rows.map Grid.ofRows
private theorem box12268_13_gram25_run0_eq : (box12268_13_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_13_gram25_run0 := by decide +kernel

private theorem box12268_13_gram25_run : box12268_13_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_13_gram25_run0 :=
  box12268_13_gram25_run0_eq

private def box12268_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram25_run0 0 0 6 8 (-49564264991084) false).map Grid.toRows)
private def box12268_13_gram25_left : Option (Grid 12) := box12268_13_gram25_leftRows.map Grid.ofRows
private theorem box12268_13_gram25_left_eq : splitChild? row12268Orientation.signs box12268_13_gram25_run0 0 0 6 8 (-49564264991084) false = box12268_13_gram25_left := by decide +kernel

private def box12268_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram25_run0 0 0 6 8 (-49564264991084) true).map Grid.toRows)
private def box12268_13_gram25_right : Option (Grid 12) := box12268_13_gram25_rightRows.map Grid.ofRows
private theorem box12268_13_gram25_right_eq : splitChild? row12268Orientation.signs box12268_13_gram25_run0 0 0 6 8 (-49564264991084) true = box12268_13_gram25_right := by decide +kernel

private def box12268_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_13_gram26_run0 : Option (Grid 12) := box12268_13_gram26_run0Rows.map Grid.ofRows
private theorem box12268_13_gram26_run0_eq : (box12268_13_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_13_gram26_run0 := by decide +kernel

private theorem box12268_13_gram26_run : box12268_13_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_13_gram26_run0 :=
  box12268_13_gram26_run0_eq

private def box12268_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram26_run0 0 0 6 11 (-93328210768595) false).map Grid.toRows)
private def box12268_13_gram26_left : Option (Grid 12) := box12268_13_gram26_leftRows.map Grid.ofRows
private theorem box12268_13_gram26_left_eq : splitChild? row12268Orientation.signs box12268_13_gram26_run0 0 0 6 11 (-93328210768595) false = box12268_13_gram26_left := by decide +kernel

private def box12268_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram26_run0 0 0 6 11 (-93328210768595) true).map Grid.toRows)
private def box12268_13_gram26_right : Option (Grid 12) := box12268_13_gram26_rightRows.map Grid.ofRows
private theorem box12268_13_gram26_right_eq : splitChild? row12268Orientation.signs box12268_13_gram26_run0 0 0 6 11 (-93328210768595) true = box12268_13_gram26_right := by decide +kernel

private def box12268_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram26_left.bind (run row12268Orientation.signs 14 0x82b5b28582b5b28582b5b28582b564b963b7a7b692b682b6b386b286))).map Grid.toRows)
private def box12268_13_gram27_run0 : Option (Grid 12) := box12268_13_gram27_run0Rows.map Grid.ofRows
private theorem box12268_13_gram27_run0_eq : (box12268_13_gram26_left.bind (run row12268Orientation.signs 14 0x82b5b28582b5b28582b5b28582b564b963b7a7b692b682b6b386b286)) = box12268_13_gram27_run0 := by decide +kernel

private theorem box12268_13_gram27_run : box12268_13_gram26_left.bind (run row12268Orientation.signs 14 0x82b5b28582b5b28582b5b28582b564b963b7a7b692b682b6b386b286) = box12268_13_gram27_run0 :=
  box12268_13_gram27_run0_eq

private def box12268_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram27_run0 0 0 6 8 (-60505251435462) false).map Grid.toRows)
private def box12268_13_gram27_left : Option (Grid 12) := box12268_13_gram27_leftRows.map Grid.ofRows
private theorem box12268_13_gram27_left_eq : splitChild? row12268Orientation.signs box12268_13_gram27_run0 0 0 6 8 (-60505251435462) false = box12268_13_gram27_left := by decide +kernel

private def box12268_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram27_run0 0 0 6 8 (-60505251435462) true).map Grid.toRows)
private def box12268_13_gram27_right : Option (Grid 12) := box12268_13_gram27_rightRows.map Grid.ofRows
private theorem box12268_13_gram27_right_eq : splitChild? row12268Orientation.signs box12268_13_gram27_run0 0 0 6 8 (-60505251435462) true = box12268_13_gram27_right := by decide +kernel

private def box12268_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram27_left.bind (run row12268Orientation.signs 32 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6a986b386a386))).map Grid.toRows)
private def box12268_13_gram28_run0 : Option (Grid 12) := box12268_13_gram28_run0Rows.map Grid.ofRows
private theorem box12268_13_gram28_run0_eq : (box12268_13_gram27_left.bind (run row12268Orientation.signs 32 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6a986b386a386)) = box12268_13_gram28_run0 := by decide +kernel

private def box12268_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram28_run0.bind (run row12268Orientation.signs 28 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194))).map Grid.toRows)
private def box12268_13_gram28_run32 : Option (Grid 12) := box12268_13_gram28_run32Rows.map Grid.ofRows
private theorem box12268_13_gram28_run32_eq : (box12268_13_gram28_run0.bind (run row12268Orientation.signs 28 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194)) = box12268_13_gram28_run32 := by decide +kernel

private theorem box12268_13_gram28_run : box12268_13_gram27_left.bind (run row12268Orientation.signs 60 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6a986b386a386) = box12268_13_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 28 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6a986b386a386 box12268_13_gram28_run0_eq (box12268_13_gram28_run32_eq)

def box12268_13_gram28 : Tree 12 := .close 60 0x31b7b1a7b197b1a671a6b38661a4a194a9b291b2b1a2b152a13261322130321032b8a3b763b7519797a6b386a286928682b5b28591a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6a986b386a386
private theorem box12268_13_gram28_checked : box12268_13_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram28_run (by decide +kernel)

private theorem box12268_13_gram29_run : box12268_13_gram27_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram27_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram27_right

private def box12268_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram27_right 0 0 6 11 (-104269197212973) false).map Grid.toRows)
private def box12268_13_gram29_left : Option (Grid 12) := box12268_13_gram29_leftRows.map Grid.ofRows
private theorem box12268_13_gram29_left_eq : splitChild? row12268Orientation.signs box12268_13_gram27_right 0 0 6 11 (-104269197212973) false = box12268_13_gram29_left := by decide +kernel

private def box12268_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram27_right 0 0 6 11 (-104269197212973) true).map Grid.toRows)
private def box12268_13_gram29_right : Option (Grid 12) := box12268_13_gram29_rightRows.map Grid.ofRows
private theorem box12268_13_gram29_right_eq : splitChild? row12268Orientation.signs box12268_13_gram27_right 0 0 6 11 (-104269197212973) true = box12268_13_gram29_right := by decide +kernel

private def box12268_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_13_gram30_run0 : Option (Grid 12) := box12268_13_gram30_run0Rows.map Grid.ofRows
private theorem box12268_13_gram30_run0_eq : (box12268_13_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386)) = box12268_13_gram30_run0 := by decide +kernel

private theorem box12268_13_gram30_run : box12268_13_gram29_left.bind (run row12268Orientation.signs 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386) = box12268_13_gram30_run0 :=
  box12268_13_gram30_run0_eq

def box12268_13_gram30 : Tree 12 := .close 31 0xa194a9b291b2b1a2a142b132a1323241213032a8a3b743a64296b386a2869286328682b5b285b183817364ba64b9a3b763b7a8b6a7b687b692b682b6b386
private theorem box12268_13_gram30_checked : box12268_13_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram30_run (by decide +kernel)

private def box12268_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram29_right.bind (run row12268Orientation.signs 26 0xa17661a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b6b986b386))).map Grid.toRows)
private def box12268_13_gram31_run0 : Option (Grid 12) := box12268_13_gram31_run0Rows.map Grid.ofRows
private theorem box12268_13_gram31_run0_eq : (box12268_13_gram29_right.bind (run row12268Orientation.signs 26 0xa17661a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b6b986b386)) = box12268_13_gram31_run0 := by decide +kernel

private theorem box12268_13_gram31_run : box12268_13_gram29_right.bind (run row12268Orientation.signs 26 0xa17661a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b6b986b386) = box12268_13_gram31_run0 :=
  box12268_13_gram31_run0_eq

def box12268_13_gram31 : Tree 12 := .close 26 0xa17661a4a194617391b2a132213064a932a8a3b7b19797a6a296a9869286b2858265b183817365b8a9b7a8b6a7b687b6b986b386
private theorem box12268_13_gram31_checked : box12268_13_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram31_run (by decide +kernel)

def box12268_13_gram29 : Tree 12 := .split 0 0x0 6 11 (-104269197212973) box12268_13_gram30 box12268_13_gram31
private theorem box12268_13_gram29_checked : box12268_13_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram29_run box12268_13_gram29_left_eq box12268_13_gram29_right_eq box12268_13_gram30_checked box12268_13_gram31_checked

def box12268_13_gram27 : Tree 12 := .split 14 0x82b5b28582b5b28582b5b28582b564b963b7a7b692b682b6b386b286 6 8 (-60505251435462) box12268_13_gram28 box12268_13_gram29
private theorem box12268_13_gram27_checked : box12268_13_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram27_run box12268_13_gram27_left_eq box12268_13_gram27_right_eq box12268_13_gram28_checked box12268_13_gram29_checked

private theorem box12268_13_gram32_run : box12268_13_gram26_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram26_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram26_right

private def box12268_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram26_right 0 0 6 11 (-82387224324217) false).map Grid.toRows)
private def box12268_13_gram32_left : Option (Grid 12) := box12268_13_gram32_leftRows.map Grid.ofRows
private theorem box12268_13_gram32_left_eq : splitChild? row12268Orientation.signs box12268_13_gram26_right 0 0 6 11 (-82387224324217) false = box12268_13_gram32_left := by decide +kernel

private def box12268_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram26_right 0 0 6 11 (-82387224324217) true).map Grid.toRows)
private def box12268_13_gram32_right : Option (Grid 12) := box12268_13_gram32_rightRows.map Grid.ofRows
private theorem box12268_13_gram32_right_eq : splitChild? row12268Orientation.signs box12268_13_gram26_right 0 0 6 11 (-82387224324217) true = box12268_13_gram32_right := by decide +kernel

private def box12268_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram32_left.bind (run row12268Orientation.signs 5 0xa9b7a8b6a7b697b6b986))).map Grid.toRows)
private def box12268_13_gram33_run0 : Option (Grid 12) := box12268_13_gram33_run0Rows.map Grid.ofRows
private theorem box12268_13_gram33_run0_eq : (box12268_13_gram32_left.bind (run row12268Orientation.signs 5 0xa9b7a8b6a7b697b6b986)) = box12268_13_gram33_run0 := by decide +kernel

private theorem box12268_13_gram33_run : box12268_13_gram32_left.bind (run row12268Orientation.signs 5 0xa9b7a8b6a7b697b6b986) = box12268_13_gram33_run0 :=
  box12268_13_gram33_run0_eq

private def box12268_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram33_run0 0 0 6 8 (-60505251435462) false).map Grid.toRows)
private def box12268_13_gram33_left : Option (Grid 12) := box12268_13_gram33_leftRows.map Grid.ofRows
private theorem box12268_13_gram33_left_eq : splitChild? row12268Orientation.signs box12268_13_gram33_run0 0 0 6 8 (-60505251435462) false = box12268_13_gram33_left := by decide +kernel

private def box12268_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram33_run0 0 0 6 8 (-60505251435462) true).map Grid.toRows)
private def box12268_13_gram33_right : Option (Grid 12) := box12268_13_gram33_rightRows.map Grid.ofRows
private theorem box12268_13_gram33_right_eq : splitChild? row12268Orientation.signs box12268_13_gram33_run0 0 0 6 8 (-60505251435462) true = box12268_13_gram33_right := by decide +kernel

private def box12268_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram33_left.bind (run row12268Orientation.signs 21 0x312032a8219772b697a67296a2869286826591a4a183817365b8a3b7b387a9b6a8b687b682b6b986b386))).map Grid.toRows)
private def box12268_13_gram34_run0 : Option (Grid 12) := box12268_13_gram34_run0Rows.map Grid.ofRows
private theorem box12268_13_gram34_run0_eq : (box12268_13_gram33_left.bind (run row12268Orientation.signs 21 0x312032a8219772b697a67296a2869286826591a4a183817365b8a3b7b387a9b6a8b687b682b6b986b386)) = box12268_13_gram34_run0 := by decide +kernel

private theorem box12268_13_gram34_run : box12268_13_gram33_left.bind (run row12268Orientation.signs 21 0x312032a8219772b697a67296a2869286826591a4a183817365b8a3b7b387a9b6a8b687b682b6b986b386) = box12268_13_gram34_run0 :=
  box12268_13_gram34_run0_eq

def box12268_13_gram34 : Tree 12 := .close 21 0x312032a8219772b697a67296a2869286826591a4a183817365b8a3b7b387a9b6a8b687b682b6b986b386
private theorem box12268_13_gram34_checked : box12268_13_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram34_run (by decide +kernel)

private def box12268_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram33_right.bind (run row12268Orientation.signs 27 0x217661a4a194a183617381a29172213064a932a8a3b763b772b67296a986b386b286a28692868265a19465b8b387a8b687b697a6a986))).map Grid.toRows)
private def box12268_13_gram35_run0 : Option (Grid 12) := box12268_13_gram35_run0Rows.map Grid.ofRows
private theorem box12268_13_gram35_run0_eq : (box12268_13_gram33_right.bind (run row12268Orientation.signs 27 0x217661a4a194a183617381a29172213064a932a8a3b763b772b67296a986b386b286a28692868265a19465b8b387a8b687b697a6a986)) = box12268_13_gram35_run0 := by decide +kernel

private theorem box12268_13_gram35_run : box12268_13_gram33_right.bind (run row12268Orientation.signs 27 0x217661a4a194a183617381a29172213064a932a8a3b763b772b67296a986b386b286a28692868265a19465b8b387a8b687b697a6a986) = box12268_13_gram35_run0 :=
  box12268_13_gram35_run0_eq

def box12268_13_gram35 : Tree 12 := .close 27 0x217661a4a194a183617381a29172213064a932a8a3b763b772b67296a986b386b286a28692868265a19465b8b387a8b687b697a6a986
private theorem box12268_13_gram35_checked : box12268_13_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram35_run (by decide +kernel)

def box12268_13_gram33 : Tree 12 := .split 5 0xa9b7a8b6a7b697b6b986 6 8 (-60505251435462) box12268_13_gram34 box12268_13_gram35
private theorem box12268_13_gram33_checked : box12268_13_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram33_run box12268_13_gram33_left_eq box12268_13_gram33_right_eq box12268_13_gram34_checked box12268_13_gram35_checked

private def box12268_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8826565b8a9b7a3b7a8b6a7b6))).map Grid.toRows)
private def box12268_13_gram36_run0 : Option (Grid 12) := box12268_13_gram36_run0Rows.map Grid.ofRows
private theorem box12268_13_gram36_run0_eq : (box12268_13_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8826565b8a9b7a3b7a8b6a7b6)) = box12268_13_gram36_run0 := by decide +kernel

private theorem box12268_13_gram36_run : box12268_13_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8826565b8a9b7a3b7a8b6a7b6) = box12268_13_gram36_run0 :=
  box12268_13_gram36_run0_eq

private def box12268_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram36_run0 0 0 6 8 (-60505251435462) false).map Grid.toRows)
private def box12268_13_gram36_left : Option (Grid 12) := box12268_13_gram36_leftRows.map Grid.ofRows
private theorem box12268_13_gram36_left_eq : splitChild? row12268Orientation.signs box12268_13_gram36_run0 0 0 6 8 (-60505251435462) false = box12268_13_gram36_left := by decide +kernel

private def box12268_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram36_run0 0 0 6 8 (-60505251435462) true).map Grid.toRows)
private def box12268_13_gram36_right : Option (Grid 12) := box12268_13_gram36_rightRows.map Grid.ofRows
private theorem box12268_13_gram36_right_eq : splitChild? row12268Orientation.signs box12268_13_gram36_run0 0 0 6 8 (-60505251435462) true = box12268_13_gram36_right := by decide +kernel

private def box12268_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram36_left.bind (run row12268Orientation.signs 18 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b98682653210))).map Grid.toRows)
private def box12268_13_gram37_run0 : Option (Grid 12) := box12268_13_gram37_run0Rows.map Grid.ofRows
private theorem box12268_13_gram37_run0_eq : (box12268_13_gram36_left.bind (run row12268Orientation.signs 18 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b98682653210)) = box12268_13_gram37_run0 := by decide +kernel

private theorem box12268_13_gram37_run : box12268_13_gram36_left.bind (run row12268Orientation.signs 18 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b98682653210) = box12268_13_gram37_run0 :=
  box12268_13_gram37_run0_eq

def box12268_13_gram37 : Tree 12 := .close 18 0x219772b697a69286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b98682653210
private theorem box12268_13_gram37_checked : box12268_13_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram37_run (by decide +kernel)

private def box12268_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram36_right.bind (run row12268Orientation.signs 20 0x219772b697a672969286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b986a28682653210))).map Grid.toRows)
private def box12268_13_gram38_run0 : Option (Grid 12) := box12268_13_gram38_run0Rows.map Grid.ofRows
private theorem box12268_13_gram38_run0_eq : (box12268_13_gram36_right.bind (run row12268Orientation.signs 20 0x219772b697a672969286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b986a28682653210)) = box12268_13_gram38_run0 := by decide +kernel

private theorem box12268_13_gram38_run : box12268_13_gram36_right.bind (run row12268Orientation.signs 20 0x219772b697a672969286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b986a28682653210) = box12268_13_gram38_run0 :=
  box12268_13_gram38_run0_eq

def box12268_13_gram38 : Tree 12 := .close 20 0x219772b697a672969286826591a4a132213065b832a8a3b7b387a9b6a8b687b6b986a28682653210
private theorem box12268_13_gram38_checked : box12268_13_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram38_run (by decide +kernel)

def box12268_13_gram36 : Tree 12 := .split 8 0x213032a8826565b8a9b7a3b7a8b6a7b6 6 8 (-60505251435462) box12268_13_gram37 box12268_13_gram38
private theorem box12268_13_gram36_checked : box12268_13_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram36_run box12268_13_gram36_left_eq box12268_13_gram36_right_eq box12268_13_gram37_checked box12268_13_gram38_checked

def box12268_13_gram32 : Tree 12 := .split 0 0x0 6 11 (-82387224324217) box12268_13_gram33 box12268_13_gram36
private theorem box12268_13_gram32_checked : box12268_13_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram32_run box12268_13_gram32_left_eq box12268_13_gram32_right_eq box12268_13_gram33_checked box12268_13_gram36_checked

def box12268_13_gram26 : Tree 12 := .split 1 0xb386 6 11 (-93328210768595) box12268_13_gram27 box12268_13_gram32
private theorem box12268_13_gram26_checked : box12268_13_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram26_run box12268_13_gram26_left_eq box12268_13_gram26_right_eq box12268_13_gram27_checked box12268_13_gram32_checked

private def box12268_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram25_right.bind (run row12268Orientation.signs 1 0x87a6))).map Grid.toRows)
private def box12268_13_gram39_run0 : Option (Grid 12) := box12268_13_gram39_run0Rows.map Grid.ofRows
private theorem box12268_13_gram39_run0_eq : (box12268_13_gram25_right.bind (run row12268Orientation.signs 1 0x87a6)) = box12268_13_gram39_run0 := by decide +kernel

private theorem box12268_13_gram39_run : box12268_13_gram25_right.bind (run row12268Orientation.signs 1 0x87a6) = box12268_13_gram39_run0 :=
  box12268_13_gram39_run0_eq

private def box12268_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram39_run0 0 0 6 11 (-93328210768595) false).map Grid.toRows)
private def box12268_13_gram39_left : Option (Grid 12) := box12268_13_gram39_leftRows.map Grid.ofRows
private theorem box12268_13_gram39_left_eq : splitChild? row12268Orientation.signs box12268_13_gram39_run0 0 0 6 11 (-93328210768595) false = box12268_13_gram39_left := by decide +kernel

private def box12268_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram39_run0 0 0 6 11 (-93328210768595) true).map Grid.toRows)
private def box12268_13_gram39_right : Option (Grid 12) := box12268_13_gram39_rightRows.map Grid.ofRows
private theorem box12268_13_gram39_right_eq : splitChild? row12268Orientation.signs box12268_13_gram39_run0 0 0 6 11 (-93328210768595) true = box12268_13_gram39_right := by decide +kernel

private def box12268_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_13_gram40_run0 : Option (Grid 12) := box12268_13_gram40_run0Rows.map Grid.ofRows
private theorem box12268_13_gram40_run0_eq : (box12268_13_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_13_gram40_run0 := by decide +kernel

private theorem box12268_13_gram40_run : box12268_13_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_13_gram40_run0 :=
  box12268_13_gram40_run0_eq

private def box12268_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram40_run0 0 0 6 8 (-38623278546706) false).map Grid.toRows)
private def box12268_13_gram40_left : Option (Grid 12) := box12268_13_gram40_leftRows.map Grid.ofRows
private theorem box12268_13_gram40_left_eq : splitChild? row12268Orientation.signs box12268_13_gram40_run0 0 0 6 8 (-38623278546706) false = box12268_13_gram40_left := by decide +kernel

private def box12268_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram40_run0 0 0 6 8 (-38623278546706) true).map Grid.toRows)
private def box12268_13_gram40_right : Option (Grid 12) := box12268_13_gram40_rightRows.map Grid.ofRows
private theorem box12268_13_gram40_right_eq : splitChild? row12268Orientation.signs box12268_13_gram40_run0 0 0 6 8 (-38623278546706) true = box12268_13_gram40_right := by decide +kernel

private def box12268_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram40_left.bind (run row12268Orientation.signs 4 0x63b782b6b386a386))).map Grid.toRows)
private def box12268_13_gram41_run0 : Option (Grid 12) := box12268_13_gram41_run0Rows.map Grid.ofRows
private theorem box12268_13_gram41_run0_eq : (box12268_13_gram40_left.bind (run row12268Orientation.signs 4 0x63b782b6b386a386)) = box12268_13_gram41_run0 := by decide +kernel

private theorem box12268_13_gram41_run : box12268_13_gram40_left.bind (run row12268Orientation.signs 4 0x63b782b6b386a386) = box12268_13_gram41_run0 :=
  box12268_13_gram41_run0_eq

private def box12268_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram41_run0 0 0 6 11 (-104269197212973) false).map Grid.toRows)
private def box12268_13_gram41_left : Option (Grid 12) := box12268_13_gram41_leftRows.map Grid.ofRows
private theorem box12268_13_gram41_left_eq : splitChild? row12268Orientation.signs box12268_13_gram41_run0 0 0 6 11 (-104269197212973) false = box12268_13_gram41_left := by decide +kernel

private def box12268_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram41_run0 0 0 6 11 (-104269197212973) true).map Grid.toRows)
private def box12268_13_gram41_right : Option (Grid 12) := box12268_13_gram41_rightRows.map Grid.ofRows
private theorem box12268_13_gram41_right_eq : splitChild? row12268Orientation.signs box12268_13_gram41_run0 0 0 6 11 (-104269197212973) true = box12268_13_gram41_right := by decide +kernel

private def box12268_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram41_left.bind (run row12268Orientation.signs 32 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a3864031213075b872a8a3b763b787a674a643a654964296a9869586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b697b687b692b682b672b6b386))).map Grid.toRows)
private def box12268_13_gram42_run0 : Option (Grid 12) := box12268_13_gram42_run0Rows.map Grid.ofRows
private theorem box12268_13_gram42_run0_eq : (box12268_13_gram41_left.bind (run row12268Orientation.signs 32 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a3864031213075b872a8a3b763b787a674a643a654964296a9869586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b697b687b692b682b672b6b386)) = box12268_13_gram42_run0 := by decide +kernel

private def box12268_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram42_run0.bind (run row12268Orientation.signs 32 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a386))).map Grid.toRows)
private def box12268_13_gram42_run32 : Option (Grid 12) := box12268_13_gram42_run32Rows.map Grid.ofRows
private theorem box12268_13_gram42_run32_eq : (box12268_13_gram42_run0.bind (run row12268Orientation.signs 32 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a386)) = box12268_13_gram42_run32 := by decide +kernel

private def box12268_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram42_run32.bind (run row12268Orientation.signs 11 0xb19491b2b4a2b1a2b192a142a13292714271423142a0))).map Grid.toRows)
private def box12268_13_gram42_run64 : Option (Grid 12) := box12268_13_gram42_run64Rows.map Grid.ofRows
private theorem box12268_13_gram42_run64_eq : (box12268_13_gram42_run32.bind (run row12268Orientation.signs 11 0xb19491b2b4a2b1a2b192a142a13292714271423142a0)) = box12268_13_gram42_run64 := by decide +kernel

private theorem box12268_13_gram42_run : box12268_13_gram41_left.bind (run row12268Orientation.signs 75 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a3864031213075b872a8a3b763b787a674a643a654964296a9869586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b697b687b692b682b672b6b386) = box12268_13_gram42_run64 :=
  run_from_eq row12268Orientation.signs 32 43 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a3864031213075b872a8a3b763b787a674a643a654964296a9869586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b697b687b692b682b672b6b386 box12268_13_gram42_run0_eq (run_from_eq row12268Orientation.signs 32 11 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a386 box12268_13_gram42_run32_eq (box12268_13_gram42_run64_eq))

def box12268_13_gram42 : Tree 12 := .close 75 0xb19491b2b4a2b1a2b192a142a13292714271423142a02130321021b9b1973286a08691747453a042a041403121304310321053b863b7b3863286b1a491a4b173a1326032403121304310321063b7549743a6b386a3864031213075b872a8a3b763b787a674a643a654964296a9869586b386a28692863286b285826564ba64b965b8a3b763b7a8b6a7b697b687b692b682b672b6b386
private theorem box12268_13_gram42_checked : box12268_13_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram42_run (by decide +kernel)

private def box12268_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram41_right.bind (run row12268Orientation.signs 27 0x91a7a197a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_13_gram43_run0 : Option (Grid 12) := box12268_13_gram43_run0Rows.map Grid.ofRows
private theorem box12268_13_gram43_run0_eq : (box12268_13_gram41_right.bind (run row12268Orientation.signs 27 0x91a7a197a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386)) = box12268_13_gram43_run0 := by decide +kernel

private theorem box12268_13_gram43_run : box12268_13_gram41_right.bind (run row12268Orientation.signs 27 0x91a7a197a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386) = box12268_13_gram43_run0 :=
  box12268_13_gram43_run0_eq

def box12268_13_gram43 : Tree 12 := .close 27 0x91a7a197a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386
private theorem box12268_13_gram43_checked : box12268_13_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram43_run (by decide +kernel)

def box12268_13_gram41 : Tree 12 := .split 4 0x63b782b6b386a386 6 11 (-104269197212973) box12268_13_gram42 box12268_13_gram43
private theorem box12268_13_gram41_checked : box12268_13_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram41_run box12268_13_gram41_left_eq box12268_13_gram41_right_eq box12268_13_gram42_checked box12268_13_gram43_checked

private theorem box12268_13_gram44_run : box12268_13_gram40_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram40_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram40_right

private def box12268_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram40_right 0 0 6 11 (-104269197212973) false).map Grid.toRows)
private def box12268_13_gram44_left : Option (Grid 12) := box12268_13_gram44_leftRows.map Grid.ofRows
private theorem box12268_13_gram44_left_eq : splitChild? row12268Orientation.signs box12268_13_gram40_right 0 0 6 11 (-104269197212973) false = box12268_13_gram44_left := by decide +kernel

private def box12268_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram40_right 0 0 6 11 (-104269197212973) true).map Grid.toRows)
private def box12268_13_gram44_right : Option (Grid 12) := box12268_13_gram44_rightRows.map Grid.ofRows
private theorem box12268_13_gram44_right_eq : splitChild? row12268Orientation.signs box12268_13_gram40_right 0 0 6 11 (-104269197212973) true = box12268_13_gram44_right := by decide +kernel

private def box12268_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram44_left.bind (run row12268Orientation.signs 32 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a132213054ba75b853b8a3b763b7549797a687a684a674a64296a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b6b386))).map Grid.toRows)
private def box12268_13_gram45_run0 : Option (Grid 12) := box12268_13_gram45_run0Rows.map Grid.ofRows
private theorem box12268_13_gram45_run0_eq : (box12268_13_gram44_left.bind (run row12268Orientation.signs 32 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a132213054ba75b853b8a3b763b7549797a687a684a674a64296a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b6b386)) = box12268_13_gram45_run0 := by decide +kernel

private def box12268_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram45_run0.bind (run row12268Orientation.signs 32 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a1322130))).map Grid.toRows)
private def box12268_13_gram45_run32 : Option (Grid 12) := box12268_13_gram45_run32Rows.map Grid.ofRows
private theorem box12268_13_gram45_run32_eq : (box12268_13_gram45_run0.bind (run row12268Orientation.signs 32 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a1322130)) = box12268_13_gram45_run32 := by decide +kernel

private def box12268_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram45_run32.bind (run row12268Orientation.signs 30 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2))).map Grid.toRows)
private def box12268_13_gram45_run64 : Option (Grid 12) := box12268_13_gram45_run64Rows.map Grid.ofRows
private theorem box12268_13_gram45_run64_eq : (box12268_13_gram45_run32.bind (run row12268Orientation.signs 30 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2)) = box12268_13_gram45_run64 := by decide +kernel

private theorem box12268_13_gram45_run : box12268_13_gram44_left.bind (run row12268Orientation.signs 94 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a132213054ba75b853b8a3b763b7549797a687a684a674a64296a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b6b386) = box12268_13_gram45_run64 :=
  run_from_eq row12268Orientation.signs 32 62 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a132213054ba75b853b8a3b763b7549797a687a684a674a64296a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b6b386 box12268_13_gram45_run0_eq (run_from_eq row12268Orientation.signs 32 30 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a1322130 box12268_13_gram45_run32_eq (box12268_13_gram45_run64_eq))

def box12268_13_gram45 : Tree 12 := .close 94 0x2196619491747183745391b254a243a2b1a281a2a142423142b0648021304310321053b8549774a643a6429632867453b4a2403142a06480613043a2a132403142a0213043103210a3b763b7b19743a6b3863286b086a08691a4b063b1a26082a1326032a041403121303210a3b763b7b386a38632864375a132213054ba75b853b8a3b763b7549797a687a684a674a64296a986a5869586b386b286a286928632868265b073706364ba64b975b865b863b7a8b6a7b687b682b6b386
private theorem box12268_13_gram45_checked : box12268_13_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram45_run (by decide +kernel)

private def box12268_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram44_right.bind (run row12268Orientation.signs 32 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197b386a38691a491b2b1a2a13221303210a3b763b7b3866082213032a8a3b763b7a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386))).map Grid.toRows)
private def box12268_13_gram46_run0 : Option (Grid 12) := box12268_13_gram46_run0Rows.map Grid.ofRows
private theorem box12268_13_gram46_run0_eq : (box12268_13_gram44_right.bind (run row12268Orientation.signs 32 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197b386a38691a491b2b1a2a13221303210a3b763b7b3866082213032a8a3b763b7a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386)) = box12268_13_gram46_run0 := by decide +kernel

private def box12268_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram46_run0.bind (run row12268Orientation.signs 15 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197))).map Grid.toRows)
private def box12268_13_gram46_run32 : Option (Grid 12) := box12268_13_gram46_run32Rows.map Grid.ofRows
private theorem box12268_13_gram46_run32_eq : (box12268_13_gram46_run0.bind (run row12268Orientation.signs 15 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197)) = box12268_13_gram46_run32 := by decide +kernel

private theorem box12268_13_gram46_run : box12268_13_gram44_right.bind (run row12268Orientation.signs 47 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197b386a38691a491b2b1a2a13221303210a3b763b7b3866082213032a8a3b763b7a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386) = box12268_13_gram46_run32 :=
  run_from_eq row12268Orientation.signs 32 15 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197b386a38691a491b2b1a2a13221303210a3b763b7b3866082213032a8a3b763b7a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386 box12268_13_gram46_run0_eq (box12268_13_gram46_run32_eq)

def box12268_13_gram46 : Tree 12 := .close 47 0x3120219691a4619491b2b192a132927161302130321032a8a3b763b7b197b386a38691a491b2b1a2a13221303210a3b763b7b3866082213032a8a3b763b7a986b386b286a2869286826564b965b863b7b197a8b6a7b697b672b6b986b386
private theorem box12268_13_gram46_checked : box12268_13_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram46_run (by decide +kernel)

def box12268_13_gram44 : Tree 12 := .split 0 0x0 6 11 (-104269197212973) box12268_13_gram45 box12268_13_gram46
private theorem box12268_13_gram44_checked : box12268_13_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram44_run box12268_13_gram44_left_eq box12268_13_gram44_right_eq box12268_13_gram45_checked box12268_13_gram46_checked

def box12268_13_gram40 : Tree 12 := .split 2 0x63b7b386 6 8 (-38623278546706) box12268_13_gram41 box12268_13_gram44
private theorem box12268_13_gram40_checked : box12268_13_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram40_run box12268_13_gram40_left_eq box12268_13_gram40_right_eq box12268_13_gram41_checked box12268_13_gram44_checked

private def box12268_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_13_gram47_run0 : Option (Grid 12) := box12268_13_gram47_run0Rows.map Grid.ofRows
private theorem box12268_13_gram47_run0_eq : (box12268_13_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_13_gram47_run0 := by decide +kernel

private theorem box12268_13_gram47_run : box12268_13_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_13_gram47_run0 :=
  box12268_13_gram47_run0_eq

private def box12268_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram47_run0 0 0 6 8 (-38623278546706) false).map Grid.toRows)
private def box12268_13_gram47_left : Option (Grid 12) := box12268_13_gram47_leftRows.map Grid.ofRows
private theorem box12268_13_gram47_left_eq : splitChild? row12268Orientation.signs box12268_13_gram47_run0 0 0 6 8 (-38623278546706) false = box12268_13_gram47_left := by decide +kernel

private def box12268_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram47_run0 0 0 6 8 (-38623278546706) true).map Grid.toRows)
private def box12268_13_gram47_right : Option (Grid 12) := box12268_13_gram47_rightRows.map Grid.ofRows
private theorem box12268_13_gram47_right_eq : splitChild? row12268Orientation.signs box12268_13_gram47_run0 0 0 6 8 (-38623278546706) true = box12268_13_gram47_right := by decide +kernel

private def box12268_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram47_left.bind (run row12268Orientation.signs 11 0x21303210213032a8a2869286826565b8a3b7a8b6b386))).map Grid.toRows)
private def box12268_13_gram48_run0 : Option (Grid 12) := box12268_13_gram48_run0Rows.map Grid.ofRows
private theorem box12268_13_gram48_run0_eq : (box12268_13_gram47_left.bind (run row12268Orientation.signs 11 0x21303210213032a8a2869286826565b8a3b7a8b6b386)) = box12268_13_gram48_run0 := by decide +kernel

private theorem box12268_13_gram48_run : box12268_13_gram47_left.bind (run row12268Orientation.signs 11 0x21303210213032a8a2869286826565b8a3b7a8b6b386) = box12268_13_gram48_run0 :=
  box12268_13_gram48_run0_eq

private def box12268_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram48_run0 0 0 6 11 (-82387224324217) false).map Grid.toRows)
private def box12268_13_gram48_left : Option (Grid 12) := box12268_13_gram48_leftRows.map Grid.ofRows
private theorem box12268_13_gram48_left_eq : splitChild? row12268Orientation.signs box12268_13_gram48_run0 0 0 6 11 (-82387224324217) false = box12268_13_gram48_left := by decide +kernel

private def box12268_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram48_run0 0 0 6 11 (-82387224324217) true).map Grid.toRows)
private def box12268_13_gram48_right : Option (Grid 12) := box12268_13_gram48_rightRows.map Grid.ofRows
private theorem box12268_13_gram48_right_eq : splitChild? row12268Orientation.signs box12268_13_gram48_run0 0 0 6 11 (-82387224324217) true = box12268_13_gram48_right := by decide +kernel

private def box12268_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram48_left.bind (run row12268Orientation.signs 28 0x97212130321072a832a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3863210))).map Grid.toRows)
private def box12268_13_gram49_run0 : Option (Grid 12) := box12268_13_gram49_run0Rows.map Grid.ofRows
private theorem box12268_13_gram49_run0_eq : (box12268_13_gram48_left.bind (run row12268Orientation.signs 28 0x97212130321072a832a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3863210)) = box12268_13_gram49_run0 := by decide +kernel

private theorem box12268_13_gram49_run : box12268_13_gram48_left.bind (run row12268Orientation.signs 28 0x97212130321072a832a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3863210) = box12268_13_gram49_run0 :=
  box12268_13_gram49_run0_eq

def box12268_13_gram49 : Tree 12 := .close 28 0x97212130321072a832a8a3b7b386a2869286826591a49172a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986b3863210
private theorem box12268_13_gram49_checked : box12268_13_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram49_run (by decide +kernel)

private def box12268_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram48_right.bind (run row12268Orientation.signs 21 0x97212130321072a832a89286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b986))).map Grid.toRows)
private def box12268_13_gram50_run0 : Option (Grid 12) := box12268_13_gram50_run0Rows.map Grid.ofRows
private theorem box12268_13_gram50_run0_eq : (box12268_13_gram48_right.bind (run row12268Orientation.signs 21 0x97212130321072a832a89286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b986)) = box12268_13_gram50_run0 := by decide +kernel

private theorem box12268_13_gram50_run : box12268_13_gram48_right.bind (run row12268Orientation.signs 21 0x97212130321072a832a89286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b986) = box12268_13_gram50_run0 :=
  box12268_13_gram50_run0_eq

def box12268_13_gram50 : Tree 12 := .close 21 0x97212130321072a832a89286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b986
private theorem box12268_13_gram50_checked : box12268_13_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram50_run (by decide +kernel)

def box12268_13_gram48 : Tree 12 := .split 11 0x21303210213032a8a2869286826565b8a3b7a8b6b386 6 11 (-82387224324217) box12268_13_gram49 box12268_13_gram50
private theorem box12268_13_gram48_checked : box12268_13_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram48_run box12268_13_gram48_left_eq box12268_13_gram48_right_eq box12268_13_gram49_checked box12268_13_gram50_checked

private def box12268_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram47_right.bind (run row12268Orientation.signs 18 0x213032102130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6))).map Grid.toRows)
private def box12268_13_gram51_run0 : Option (Grid 12) := box12268_13_gram51_run0Rows.map Grid.ofRows
private theorem box12268_13_gram51_run0_eq : (box12268_13_gram47_right.bind (run row12268Orientation.signs 18 0x213032102130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6)) = box12268_13_gram51_run0 := by decide +kernel

private theorem box12268_13_gram51_run : box12268_13_gram47_right.bind (run row12268Orientation.signs 18 0x213032102130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6) = box12268_13_gram51_run0 :=
  box12268_13_gram51_run0_eq

private def box12268_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram51_run0 0 0 6 11 (-82387224324217) false).map Grid.toRows)
private def box12268_13_gram51_left : Option (Grid 12) := box12268_13_gram51_leftRows.map Grid.ofRows
private theorem box12268_13_gram51_left_eq : splitChild? row12268Orientation.signs box12268_13_gram51_run0 0 0 6 11 (-82387224324217) false = box12268_13_gram51_left := by decide +kernel

private def box12268_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram51_run0 0 0 6 11 (-82387224324217) true).map Grid.toRows)
private def box12268_13_gram51_right : Option (Grid 12) := box12268_13_gram51_rightRows.map Grid.ofRows
private theorem box12268_13_gram51_right_eq : splitChild? row12268Orientation.signs box12268_13_gram51_run0 0 0 6 11 (-82387224324217) true = box12268_13_gram51_right := by decide +kernel

private def box12268_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram51_left.bind (run row12268Orientation.signs 32 0x619491b2b1a26152a142a13251322130321032a8a3b751974296b386b286a2869286826591a4a132213064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b3863210))).map Grid.toRows)
private def box12268_13_gram52_run0 : Option (Grid 12) := box12268_13_gram52_run0Rows.map Grid.ofRows
private theorem box12268_13_gram52_run0_eq : (box12268_13_gram51_left.bind (run row12268Orientation.signs 32 0x619491b2b1a26152a142a13251322130321032a8a3b751974296b386b286a2869286826591a4a132213064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b3863210)) = box12268_13_gram52_run0 := by decide +kernel

private def box12268_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram52_run0.bind (run row12268Orientation.signs 5 0x619491b2b1a26152a142))).map Grid.toRows)
private def box12268_13_gram52_run32 : Option (Grid 12) := box12268_13_gram52_run32Rows.map Grid.ofRows
private theorem box12268_13_gram52_run32_eq : (box12268_13_gram52_run0.bind (run row12268Orientation.signs 5 0x619491b2b1a26152a142)) = box12268_13_gram52_run32 := by decide +kernel

private theorem box12268_13_gram52_run : box12268_13_gram51_left.bind (run row12268Orientation.signs 37 0x619491b2b1a26152a142a13251322130321032a8a3b751974296b386b286a2869286826591a4a132213064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b3863210) = box12268_13_gram52_run32 :=
  run_from_eq row12268Orientation.signs 32 5 0x619491b2b1a26152a142a13251322130321032a8a3b751974296b386b286a2869286826591a4a132213064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b3863210 box12268_13_gram52_run0_eq (box12268_13_gram52_run32_eq)

def box12268_13_gram52 : Tree 12 := .close 37 0x619491b2b1a26152a142a13251322130321032a8a3b751974296b386b286a2869286826591a4a132213064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b3863210
private theorem box12268_13_gram52_checked : box12268_13_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram52_run (by decide +kernel)

private def box12268_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram51_right.bind (run row12268Orientation.signs 32 0x91626152513292712130321032a8a3b75197b386a2869286826591a461a4a19491b2a1322130b12064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b286b0863210))).map Grid.toRows)
private def box12268_13_gram53_run0 : Option (Grid 12) := box12268_13_gram53_run0Rows.map Grid.ofRows
private theorem box12268_13_gram53_run0_eq : (box12268_13_gram51_right.bind (run row12268Orientation.signs 32 0x91626152513292712130321032a8a3b75197b386a2869286826591a461a4a19491b2a1322130b12064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b286b0863210)) = box12268_13_gram53_run0 := by decide +kernel

private def box12268_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram53_run0.bind (run row12268Orientation.signs 5 0x91626152513292712130))).map Grid.toRows)
private def box12268_13_gram53_run32 : Option (Grid 12) := box12268_13_gram53_run32Rows.map Grid.ofRows
private theorem box12268_13_gram53_run32_eq : (box12268_13_gram53_run0.bind (run row12268Orientation.signs 5 0x91626152513292712130)) = box12268_13_gram53_run32 := by decide +kernel

private theorem box12268_13_gram53_run : box12268_13_gram51_right.bind (run row12268Orientation.signs 37 0x91626152513292712130321032a8a3b75197b386a2869286826591a461a4a19491b2a1322130b12064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b286b0863210) = box12268_13_gram53_run32 :=
  run_from_eq row12268Orientation.signs 32 5 0x91626152513292712130321032a8a3b75197b386a2869286826591a461a4a19491b2a1322130b12064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b286b0863210 box12268_13_gram53_run0_eq (box12268_13_gram53_run32_eq)

def box12268_13_gram53 : Tree 12 := .close 37 0x91626152513292712130321032a8a3b75197b386a2869286826591a461a4a19491b2a1322130b12064b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b286b0863210
private theorem box12268_13_gram53_checked : box12268_13_gram53.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram53_run (by decide +kernel)

def box12268_13_gram51 : Tree 12 := .split 18 0x213032102130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6 6 11 (-82387224324217) box12268_13_gram52 box12268_13_gram53
private theorem box12268_13_gram51_checked : box12268_13_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram51_run box12268_13_gram51_left_eq box12268_13_gram51_right_eq box12268_13_gram52_checked box12268_13_gram53_checked

def box12268_13_gram47 : Tree 12 := .split 1 0xa7b6 6 8 (-38623278546706) box12268_13_gram48 box12268_13_gram51
private theorem box12268_13_gram47_checked : box12268_13_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram47_run box12268_13_gram47_left_eq box12268_13_gram47_right_eq box12268_13_gram48_checked box12268_13_gram51_checked

def box12268_13_gram39 : Tree 12 := .split 1 0x87a6 6 11 (-93328210768595) box12268_13_gram40 box12268_13_gram47
private theorem box12268_13_gram39_checked : box12268_13_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram39_run box12268_13_gram39_left_eq box12268_13_gram39_right_eq box12268_13_gram40_checked box12268_13_gram47_checked

def box12268_13_gram25 : Tree 12 := .split 2 0xa7b6b386 6 8 (-49564264991084) box12268_13_gram26 box12268_13_gram39
private theorem box12268_13_gram25_checked : box12268_13_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram25_run box12268_13_gram25_left_eq box12268_13_gram25_right_eq box12268_13_gram26_checked box12268_13_gram39_checked

private def box12268_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram24_right.bind (run row12268Orientation.signs 4 0xb6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_13_gram54_run0 : Option (Grid 12) := box12268_13_gram54_run0Rows.map Grid.ofRows
private theorem box12268_13_gram54_run0_eq : (box12268_13_gram24_right.bind (run row12268Orientation.signs 4 0xb6a7a7b6b6a7a7b6)) = box12268_13_gram54_run0 := by decide +kernel

private theorem box12268_13_gram54_run : box12268_13_gram24_right.bind (run row12268Orientation.signs 4 0xb6a7a7b6b6a7a7b6) = box12268_13_gram54_run0 :=
  box12268_13_gram54_run0_eq

def box12268_13_gram54 : Tree 12 := .close 4 0xb6a7a7b6b6a7a7b6
private theorem box12268_13_gram54_checked : box12268_13_gram54.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram54_run (by decide +kernel)

def box12268_13_gram24 : Tree 12 := .split 0 0x0 6 11 (-71446237879839) box12268_13_gram25 box12268_13_gram54
theorem box12268_13_gram24_checked : box12268_13_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram24_run box12268_13_gram24_left_eq box12268_13_gram24_right_eq box12268_13_gram25_checked box12268_13_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
