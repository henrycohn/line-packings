module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

/-! # Gram checks for row 12268 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_12_gram24_run : box12268_12_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_12_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_12_gram12_right

private def box12268_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram12_right 0 0 6 11 (-70861200318567) false).map Grid.toRows)
private def box12268_12_gram24_left : Option (Grid 12) := box12268_12_gram24_leftRows.map Grid.ofRows
private theorem box12268_12_gram24_left_eq : splitChild? row12268Orientation.signs box12268_12_gram12_right 0 0 6 11 (-70861200318567) false = box12268_12_gram24_left := by decide +kernel

private def box12268_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram12_right 0 0 6 11 (-70861200318567) true).map Grid.toRows)
private def box12268_12_gram24_right : Option (Grid 12) := box12268_12_gram24_rightRows.map Grid.ofRows
private theorem box12268_12_gram24_right_eq : splitChild? row12268Orientation.signs box12268_12_gram12_right 0 0 6 11 (-70861200318567) true = box12268_12_gram24_right := by decide +kernel

private def box12268_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12268_12_gram25_run0 : Option (Grid 12) := box12268_12_gram25_run0Rows.map Grid.ofRows
private theorem box12268_12_gram25_run0_eq : (box12268_12_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_12_gram25_run0 := by decide +kernel

private theorem box12268_12_gram25_run : box12268_12_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_12_gram25_run0 :=
  box12268_12_gram25_run0_eq

private def box12268_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram25_run0 0 0 6 8 (-48724680901513) false).map Grid.toRows)
private def box12268_12_gram25_left : Option (Grid 12) := box12268_12_gram25_leftRows.map Grid.ofRows
private theorem box12268_12_gram25_left_eq : splitChild? row12268Orientation.signs box12268_12_gram25_run0 0 0 6 8 (-48724680901513) false = box12268_12_gram25_left := by decide +kernel

private def box12268_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram25_run0 0 0 6 8 (-48724680901513) true).map Grid.toRows)
private def box12268_12_gram25_right : Option (Grid 12) := box12268_12_gram25_rightRows.map Grid.ofRows
private theorem box12268_12_gram25_right_eq : splitChild? row12268Orientation.signs box12268_12_gram25_run0 0 0 6 8 (-48724680901513) true = box12268_12_gram25_right := by decide +kernel

private def box12268_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_12_gram26_run0 : Option (Grid 12) := box12268_12_gram26_run0Rows.map Grid.ofRows
private theorem box12268_12_gram26_run0_eq : (box12268_12_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_12_gram26_run0 := by decide +kernel

private theorem box12268_12_gram26_run : box12268_12_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_12_gram26_run0 :=
  box12268_12_gram26_run0_eq

private def box12268_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram26_run0 0 0 6 11 (-92997719735622) false).map Grid.toRows)
private def box12268_12_gram26_left : Option (Grid 12) := box12268_12_gram26_leftRows.map Grid.ofRows
private theorem box12268_12_gram26_left_eq : splitChild? row12268Orientation.signs box12268_12_gram26_run0 0 0 6 11 (-92997719735622) false = box12268_12_gram26_left := by decide +kernel

private def box12268_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram26_run0 0 0 6 11 (-92997719735622) true).map Grid.toRows)
private def box12268_12_gram26_right : Option (Grid 12) := box12268_12_gram26_rightRows.map Grid.ofRows
private theorem box12268_12_gram26_right_eq : splitChild? row12268Orientation.signs box12268_12_gram26_run0 0 0 6 11 (-92997719735622) true = box12268_12_gram26_right := by decide +kernel

private def box12268_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram26_left.bind (run row12268Orientation.signs 12 0x82b5b28582b5b28582b5b28564b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_12_gram27_run0 : Option (Grid 12) := box12268_12_gram27_run0Rows.map Grid.ofRows
private theorem box12268_12_gram27_run0_eq : (box12268_12_gram26_left.bind (run row12268Orientation.signs 12 0x82b5b28582b5b28582b5b28564b963b7a7b692b682b6b386)) = box12268_12_gram27_run0 := by decide +kernel

private theorem box12268_12_gram27_run : box12268_12_gram26_left.bind (run row12268Orientation.signs 12 0x82b5b28582b5b28582b5b28564b963b7a7b692b682b6b386) = box12268_12_gram27_run0 :=
  box12268_12_gram27_run0_eq

private def box12268_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram27_run0 0 0 6 8 (-59792940610040) false).map Grid.toRows)
private def box12268_12_gram27_left : Option (Grid 12) := box12268_12_gram27_leftRows.map Grid.ofRows
private theorem box12268_12_gram27_left_eq : splitChild? row12268Orientation.signs box12268_12_gram27_run0 0 0 6 8 (-59792940610040) false = box12268_12_gram27_left := by decide +kernel

private def box12268_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram27_run0 0 0 6 8 (-59792940610040) true).map Grid.toRows)
private def box12268_12_gram27_right : Option (Grid 12) := box12268_12_gram27_rightRows.map Grid.ofRows
private theorem box12268_12_gram27_right_eq : splitChild? row12268Orientation.signs box12268_12_gram27_run0 0 0 6 8 (-59792940610040) true = box12268_12_gram27_right := by decide +kernel

private def box12268_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram27_left.bind (run row12268Orientation.signs 32 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6b386a386))).map Grid.toRows)
private def box12268_12_gram28_run0 : Option (Grid 12) := box12268_12_gram28_run0Rows.map Grid.ofRows
private theorem box12268_12_gram28_run0_eq : (box12268_12_gram27_left.bind (run row12268Orientation.signs 32 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6b386a386)) = box12268_12_gram28_run0 := by decide +kernel

private def box12268_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram28_run0.bind (run row12268Orientation.signs 24 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4))).map Grid.toRows)
private def box12268_12_gram28_run32 : Option (Grid 12) := box12268_12_gram28_run32Rows.map Grid.ofRows
private theorem box12268_12_gram28_run32_eq : (box12268_12_gram28_run0.bind (run row12268Orientation.signs 24 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4)) = box12268_12_gram28_run32 := by decide +kernel

private theorem box12268_12_gram28_run : box12268_12_gram27_left.bind (run row12268Orientation.signs 56 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6b386a386) = box12268_12_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 24 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6b386a386 box12268_12_gram28_run0_eq (box12268_12_gram28_run32_eq)

def box12268_12_gram28 : Tree 12 := .close 56 0xa17661a4a194a1838163a9b291b2b1a281a2b1526132a3212130321032b8a3b75197b386a286928682b5b28591a461a4a194a9b291b2b1a251a2a1322130321032b8a3b763b7b386a286928682b5b285213032b863b7a5869586b38682b5b285b173617365b863b7a8b682b6b386a386
private theorem box12268_12_gram28_checked : box12268_12_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram28_run (by decide +kernel)

private theorem box12268_12_gram29_run : box12268_12_gram27_right.bind (run row12268Orientation.signs 0 0x0) = box12268_12_gram27_right :=
  run_from_zero row12268Orientation.signs 0 box12268_12_gram27_right

private def box12268_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram27_right 0 0 6 11 (-104065979444149) false).map Grid.toRows)
private def box12268_12_gram29_left : Option (Grid 12) := box12268_12_gram29_leftRows.map Grid.ofRows
private theorem box12268_12_gram29_left_eq : splitChild? row12268Orientation.signs box12268_12_gram27_right 0 0 6 11 (-104065979444149) false = box12268_12_gram29_left := by decide +kernel

private def box12268_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram27_right 0 0 6 11 (-104065979444149) true).map Grid.toRows)
private def box12268_12_gram29_right : Option (Grid 12) := box12268_12_gram29_rightRows.map Grid.ofRows
private theorem box12268_12_gram29_right_eq : splitChild? row12268Orientation.signs box12268_12_gram27_right 0 0 6 11 (-104065979444149) true = box12268_12_gram29_right := by decide +kernel

private def box12268_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram29_left.bind (run row12268Orientation.signs 32 0x21a772b671a62196a276b28591a461a4a194a9b291b2b1a2a1323241213032a8a3b772b643a64296b386a2869286328682b5b285b173617364ba64b972a8a3b763b7a8b6a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_12_gram30_run0 : Option (Grid 12) := box12268_12_gram30_run0Rows.map Grid.ofRows
private theorem box12268_12_gram30_run0_eq : (box12268_12_gram29_left.bind (run row12268Orientation.signs 32 0x21a772b671a62196a276b28591a461a4a194a9b291b2b1a2a1323241213032a8a3b772b643a64296b386a2869286328682b5b285b173617364ba64b972a8a3b763b7a8b6a7b687b692b682b6b386)) = box12268_12_gram30_run0 := by decide +kernel

private def box12268_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram30_run0.bind (run row12268Orientation.signs 7 0x21a772b671a62196a276b28591a4))).map Grid.toRows)
private def box12268_12_gram30_run32 : Option (Grid 12) := box12268_12_gram30_run32Rows.map Grid.ofRows
private theorem box12268_12_gram30_run32_eq : (box12268_12_gram30_run0.bind (run row12268Orientation.signs 7 0x21a772b671a62196a276b28591a4)) = box12268_12_gram30_run32 := by decide +kernel

private theorem box12268_12_gram30_run : box12268_12_gram29_left.bind (run row12268Orientation.signs 39 0x21a772b671a62196a276b28591a461a4a194a9b291b2b1a2a1323241213032a8a3b772b643a64296b386a2869286328682b5b285b173617364ba64b972a8a3b763b7a8b6a7b687b692b682b6b386) = box12268_12_gram30_run32 :=
  run_from_eq row12268Orientation.signs 32 7 0x21a772b671a62196a276b28591a461a4a194a9b291b2b1a2a1323241213032a8a3b772b643a64296b386a2869286328682b5b285b173617364ba64b972a8a3b763b7a8b6a7b687b692b682b6b386 box12268_12_gram30_run0_eq (box12268_12_gram30_run32_eq)

def box12268_12_gram30 : Tree 12 := .close 39 0x21a772b671a62196a276b28591a461a4a194a9b291b2b1a2a1323241213032a8a3b772b643a64296b386a2869286328682b5b285b173617364ba64b972a8a3b763b7a8b6a7b687b692b682b6b386
private theorem box12268_12_gram30_checked : box12268_12_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram30_run (by decide +kernel)

private def box12268_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram29_right.bind (run row12268Orientation.signs 28 0xa17661a4a19461739172a132213064a972a832a8a296a986a3869286826564b965b8a9b7a3b763b7a8b6a7b697b687b692b672b6b986b386))).map Grid.toRows)
private def box12268_12_gram31_run0 : Option (Grid 12) := box12268_12_gram31_run0Rows.map Grid.ofRows
private theorem box12268_12_gram31_run0_eq : (box12268_12_gram29_right.bind (run row12268Orientation.signs 28 0xa17661a4a19461739172a132213064a972a832a8a296a986a3869286826564b965b8a9b7a3b763b7a8b6a7b697b687b692b672b6b986b386)) = box12268_12_gram31_run0 := by decide +kernel

private theorem box12268_12_gram31_run : box12268_12_gram29_right.bind (run row12268Orientation.signs 28 0xa17661a4a19461739172a132213064a972a832a8a296a986a3869286826564b965b8a9b7a3b763b7a8b6a7b697b687b692b672b6b986b386) = box12268_12_gram31_run0 :=
  box12268_12_gram31_run0_eq

def box12268_12_gram31 : Tree 12 := .close 28 0xa17661a4a19461739172a132213064a972a832a8a296a986a3869286826564b965b8a9b7a3b763b7a8b6a7b697b687b692b672b6b986b386
private theorem box12268_12_gram31_checked : box12268_12_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram31_run (by decide +kernel)

def box12268_12_gram29 : Tree 12 := .split 0 0x0 6 11 (-104065979444149) box12268_12_gram30 box12268_12_gram31
private theorem box12268_12_gram29_checked : box12268_12_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram29_run box12268_12_gram29_left_eq box12268_12_gram29_right_eq box12268_12_gram30_checked box12268_12_gram31_checked

def box12268_12_gram27 : Tree 12 := .split 12 0x82b5b28582b5b28582b5b28564b963b7a7b692b682b6b386 6 8 (-59792940610040) box12268_12_gram28 box12268_12_gram29
private theorem box12268_12_gram27_checked : box12268_12_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram27_run box12268_12_gram27_left_eq box12268_12_gram27_right_eq box12268_12_gram28_checked box12268_12_gram29_checked

private def box12268_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram26_right.bind (run row12268Orientation.signs 2 0x87a6a7b6))).map Grid.toRows)
private def box12268_12_gram32_run0 : Option (Grid 12) := box12268_12_gram32_run0Rows.map Grid.ofRows
private theorem box12268_12_gram32_run0_eq : (box12268_12_gram26_right.bind (run row12268Orientation.signs 2 0x87a6a7b6)) = box12268_12_gram32_run0 := by decide +kernel

private theorem box12268_12_gram32_run : box12268_12_gram26_right.bind (run row12268Orientation.signs 2 0x87a6a7b6) = box12268_12_gram32_run0 :=
  box12268_12_gram32_run0_eq

private def box12268_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram32_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12268_12_gram32_left : Option (Grid 12) := box12268_12_gram32_leftRows.map Grid.ofRows
private theorem box12268_12_gram32_left_eq : splitChild? row12268Orientation.signs box12268_12_gram32_run0 0 0 6 11 (-81929460027095) false = box12268_12_gram32_left := by decide +kernel

private def box12268_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram32_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12268_12_gram32_right : Option (Grid 12) := box12268_12_gram32_rightRows.map Grid.ofRows
private theorem box12268_12_gram32_right_eq : splitChild? row12268Orientation.signs box12268_12_gram32_run0 0 0 6 11 (-81929460027095) true = box12268_12_gram32_right := by decide +kernel

private def box12268_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram32_left.bind (run row12268Orientation.signs 6 0x65b8a9b7a8b6a7b692b6b986))).map Grid.toRows)
private def box12268_12_gram33_run0 : Option (Grid 12) := box12268_12_gram33_run0Rows.map Grid.ofRows
private theorem box12268_12_gram33_run0_eq : (box12268_12_gram32_left.bind (run row12268Orientation.signs 6 0x65b8a9b7a8b6a7b692b6b986)) = box12268_12_gram33_run0 := by decide +kernel

private theorem box12268_12_gram33_run : box12268_12_gram32_left.bind (run row12268Orientation.signs 6 0x65b8a9b7a8b6a7b692b6b986) = box12268_12_gram33_run0 :=
  box12268_12_gram33_run0_eq

private def box12268_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram33_run0 0 0 6 8 (-59792940610040) false).map Grid.toRows)
private def box12268_12_gram33_left : Option (Grid 12) := box12268_12_gram33_leftRows.map Grid.ofRows
private theorem box12268_12_gram33_left_eq : splitChild? row12268Orientation.signs box12268_12_gram33_run0 0 0 6 8 (-59792940610040) false = box12268_12_gram33_left := by decide +kernel

private def box12268_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram33_run0 0 0 6 8 (-59792940610040) true).map Grid.toRows)
private def box12268_12_gram33_right : Option (Grid 12) := box12268_12_gram33_rightRows.map Grid.ofRows
private theorem box12268_12_gram33_right_eq : splitChild? row12268Orientation.signs box12268_12_gram33_run0 0 0 6 8 (-59792940610040) true = box12268_12_gram33_right := by decide +kernel

private def box12268_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram33_left.bind (run row12268Orientation.signs 22 0x97212130321032a8219772b672969286826591a4213065b832a8a3b7a9b6a8b697a6a296b986a986b3868265))).map Grid.toRows)
private def box12268_12_gram34_run0 : Option (Grid 12) := box12268_12_gram34_run0Rows.map Grid.ofRows
private theorem box12268_12_gram34_run0_eq : (box12268_12_gram33_left.bind (run row12268Orientation.signs 22 0x97212130321032a8219772b672969286826591a4213065b832a8a3b7a9b6a8b697a6a296b986a986b3868265)) = box12268_12_gram34_run0 := by decide +kernel

private theorem box12268_12_gram34_run : box12268_12_gram33_left.bind (run row12268Orientation.signs 22 0x97212130321032a8219772b672969286826591a4213065b832a8a3b7a9b6a8b697a6a296b986a986b3868265) = box12268_12_gram34_run0 :=
  box12268_12_gram34_run0_eq

def box12268_12_gram34 : Tree 12 := .close 22 0x97212130321032a8219772b672969286826591a4213065b832a8a3b7a9b6a8b697a6a296b986a986b3868265
private theorem box12268_12_gram34_checked : box12268_12_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram34_run (by decide +kernel)

private def box12268_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram33_right.bind (run row12268Orientation.signs 19 0xa194a18391a281a2a132213032a8a3b7b386a28692868265a19465b8b387a9b6a8b687b6b986))).map Grid.toRows)
private def box12268_12_gram35_run0 : Option (Grid 12) := box12268_12_gram35_run0Rows.map Grid.ofRows
private theorem box12268_12_gram35_run0_eq : (box12268_12_gram33_right.bind (run row12268Orientation.signs 19 0xa194a18391a281a2a132213032a8a3b7b386a28692868265a19465b8b387a9b6a8b687b6b986)) = box12268_12_gram35_run0 := by decide +kernel

private theorem box12268_12_gram35_run : box12268_12_gram33_right.bind (run row12268Orientation.signs 19 0xa194a18391a281a2a132213032a8a3b7b386a28692868265a19465b8b387a9b6a8b687b6b986) = box12268_12_gram35_run0 :=
  box12268_12_gram35_run0_eq

def box12268_12_gram35 : Tree 12 := .close 19 0xa194a18391a281a2a132213032a8a3b7b386a28692868265a19465b8b387a9b6a8b687b6b986
private theorem box12268_12_gram35_checked : box12268_12_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram35_run (by decide +kernel)

def box12268_12_gram33 : Tree 12 := .split 6 0x65b8a9b7a8b6a7b692b6b986 6 8 (-59792940610040) box12268_12_gram34 box12268_12_gram35
private theorem box12268_12_gram33_checked : box12268_12_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram33_run box12268_12_gram33_left_eq box12268_12_gram33_right_eq box12268_12_gram34_checked box12268_12_gram35_checked

private def box12268_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram32_right.bind (run row12268Orientation.signs 32 0x312021b932a8b197a296b18691a461a4a194b183a18391a281a29271a32191a4a19491a2a13221303210a1949172213064a932a8a9b67296b2869286826565b8a9b7a3b7b387a8b6a7b697b687b692b672b6b986))).map Grid.toRows)
private def box12268_12_gram36_run0 : Option (Grid 12) := box12268_12_gram36_run0Rows.map Grid.ofRows
private theorem box12268_12_gram36_run0_eq : (box12268_12_gram32_right.bind (run row12268Orientation.signs 32 0x312021b932a8b197a296b18691a461a4a194b183a18391a281a29271a32191a4a19491a2a13221303210a1949172213064a932a8a9b67296b2869286826565b8a9b7a3b7b387a8b6a7b697b687b692b672b6b986)) = box12268_12_gram36_run0 := by decide +kernel

private def box12268_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram36_run0.bind (run row12268Orientation.signs 10 0x312021b932a8b197a296b18691a461a4a194b183))).map Grid.toRows)
private def box12268_12_gram36_run32 : Option (Grid 12) := box12268_12_gram36_run32Rows.map Grid.ofRows
private theorem box12268_12_gram36_run32_eq : (box12268_12_gram36_run0.bind (run row12268Orientation.signs 10 0x312021b932a8b197a296b18691a461a4a194b183)) = box12268_12_gram36_run32 := by decide +kernel

private theorem box12268_12_gram36_run : box12268_12_gram32_right.bind (run row12268Orientation.signs 42 0x312021b932a8b197a296b18691a461a4a194b183a18391a281a29271a32191a4a19491a2a13221303210a1949172213064a932a8a9b67296b2869286826565b8a9b7a3b7b387a8b6a7b697b687b692b672b6b986) = box12268_12_gram36_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0x312021b932a8b197a296b18691a461a4a194b183a18391a281a29271a32191a4a19491a2a13221303210a1949172213064a932a8a9b67296b2869286826565b8a9b7a3b7b387a8b6a7b697b687b692b672b6b986 box12268_12_gram36_run0_eq (box12268_12_gram36_run32_eq)

def box12268_12_gram36 : Tree 12 := .close 42 0x312021b932a8b197a296b18691a461a4a194b183a18391a281a29271a32191a4a19491a2a13221303210a1949172213064a932a8a9b67296b2869286826565b8a9b7a3b7b387a8b6a7b697b687b692b672b6b986
private theorem box12268_12_gram36_checked : box12268_12_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram36_run (by decide +kernel)

def box12268_12_gram32 : Tree 12 := .split 2 0x87a6a7b6 6 11 (-81929460027095) box12268_12_gram33 box12268_12_gram36
private theorem box12268_12_gram32_checked : box12268_12_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram32_run box12268_12_gram32_left_eq box12268_12_gram32_right_eq box12268_12_gram33_checked box12268_12_gram36_checked

def box12268_12_gram26 : Tree 12 := .split 1 0xb386 6 11 (-92997719735622) box12268_12_gram27 box12268_12_gram32
private theorem box12268_12_gram26_checked : box12268_12_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram26_run box12268_12_gram26_left_eq box12268_12_gram26_right_eq box12268_12_gram27_checked box12268_12_gram32_checked

private def box12268_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram25_right.bind (run row12268Orientation.signs 1 0x87a6))).map Grid.toRows)
private def box12268_12_gram37_run0 : Option (Grid 12) := box12268_12_gram37_run0Rows.map Grid.ofRows
private theorem box12268_12_gram37_run0_eq : (box12268_12_gram25_right.bind (run row12268Orientation.signs 1 0x87a6)) = box12268_12_gram37_run0 := by decide +kernel

private theorem box12268_12_gram37_run : box12268_12_gram25_right.bind (run row12268Orientation.signs 1 0x87a6) = box12268_12_gram37_run0 :=
  box12268_12_gram37_run0_eq

private def box12268_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram37_run0 0 0 6 11 (-92997719735622) false).map Grid.toRows)
private def box12268_12_gram37_left : Option (Grid 12) := box12268_12_gram37_leftRows.map Grid.ofRows
private theorem box12268_12_gram37_left_eq : splitChild? row12268Orientation.signs box12268_12_gram37_run0 0 0 6 11 (-92997719735622) false = box12268_12_gram37_left := by decide +kernel

private def box12268_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram37_run0 0 0 6 11 (-92997719735622) true).map Grid.toRows)
private def box12268_12_gram37_right : Option (Grid 12) := box12268_12_gram37_rightRows.map Grid.ofRows
private theorem box12268_12_gram37_right_eq : splitChild? row12268Orientation.signs box12268_12_gram37_run0 0 0 6 11 (-92997719735622) true = box12268_12_gram37_right := by decide +kernel

private def box12268_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_12_gram38_run0 : Option (Grid 12) := box12268_12_gram38_run0Rows.map Grid.ofRows
private theorem box12268_12_gram38_run0_eq : (box12268_12_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_12_gram38_run0 := by decide +kernel

private theorem box12268_12_gram38_run : box12268_12_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_12_gram38_run0 :=
  box12268_12_gram38_run0_eq

private def box12268_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram38_run0 0 0 6 8 (-37656421192986) false).map Grid.toRows)
private def box12268_12_gram38_left : Option (Grid 12) := box12268_12_gram38_leftRows.map Grid.ofRows
private theorem box12268_12_gram38_left_eq : splitChild? row12268Orientation.signs box12268_12_gram38_run0 0 0 6 8 (-37656421192986) false = box12268_12_gram38_left := by decide +kernel

private def box12268_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram38_run0 0 0 6 8 (-37656421192986) true).map Grid.toRows)
private def box12268_12_gram38_right : Option (Grid 12) := box12268_12_gram38_rightRows.map Grid.ofRows
private theorem box12268_12_gram38_right_eq : splitChild? row12268Orientation.signs box12268_12_gram38_run0 0 0 6 8 (-37656421192986) true = box12268_12_gram38_right := by decide +kernel

private def box12268_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram38_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_12_gram39_run0 : Option (Grid 12) := box12268_12_gram39_run0Rows.map Grid.ofRows
private theorem box12268_12_gram39_run0_eq : (box12268_12_gram38_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_12_gram39_run0 := by decide +kernel

private theorem box12268_12_gram39_run : box12268_12_gram38_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_12_gram39_run0 :=
  box12268_12_gram39_run0_eq

private def box12268_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram39_run0 0 0 6 11 (-104065979444149) false).map Grid.toRows)
private def box12268_12_gram39_left : Option (Grid 12) := box12268_12_gram39_leftRows.map Grid.ofRows
private theorem box12268_12_gram39_left_eq : splitChild? row12268Orientation.signs box12268_12_gram39_run0 0 0 6 11 (-104065979444149) false = box12268_12_gram39_left := by decide +kernel

private def box12268_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram39_run0 0 0 6 11 (-104065979444149) true).map Grid.toRows)
private def box12268_12_gram39_right : Option (Grid 12) := box12268_12_gram39_rightRows.map Grid.ofRows
private theorem box12268_12_gram39_right_eq : splitChild? row12268Orientation.signs box12268_12_gram39_run0 0 0 6 11 (-104065979444149) true = box12268_12_gram39_right := by decide +kernel

private def box12268_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram39_left.bind (run row12268Orientation.signs 32 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6b386a386328640312130a3b763b774a643a654969586b386a38692863286b2858265617364ba64b975b865b8a9b7a3b763b7a7b697b687b692b682b672b6b386))).map Grid.toRows)
private def box12268_12_gram40_run0 : Option (Grid 12) := box12268_12_gram40_run0Rows.map Grid.ofRows
private theorem box12268_12_gram40_run0_eq : (box12268_12_gram39_left.bind (run row12268Orientation.signs 32 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6b386a386328640312130a3b763b774a643a654969586b386a38692863286b2858265617364ba64b975b865b8a9b7a3b763b7a7b697b687b692b682b672b6b386)) = box12268_12_gram40_run0 := by decide +kernel

private def box12268_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram40_run0.bind (run row12268Orientation.signs 28 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6))).map Grid.toRows)
private def box12268_12_gram40_run32 : Option (Grid 12) := box12268_12_gram40_run32Rows.map Grid.ofRows
private theorem box12268_12_gram40_run32_eq : (box12268_12_gram40_run0.bind (run row12268Orientation.signs 28 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6)) = box12268_12_gram40_run32 := by decide +kernel

private theorem box12268_12_gram40_run : box12268_12_gram39_left.bind (run row12268Orientation.signs 60 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6b386a386328640312130a3b763b774a643a654969586b386a38692863286b2858265617364ba64b975b865b8a9b7a3b763b7a7b697b687b692b682b672b6b386) = box12268_12_gram40_run32 :=
  run_from_eq row12268Orientation.signs 32 28 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6b386a386328640312130a3b763b774a643a654969586b386a38692863286b2858265617364ba64b975b865b8a9b7a3b763b7a7b697b687b692b682b672b6b386 box12268_12_gram40_run0_eq (box12268_12_gram40_run32_eq)

def box12268_12_gram40 : Tree 12 := .close 60 0x9721213032102196328661949174745391b2613221304310321053b863b75497b197b3863286b1a491a4a132403121304310321063b743a6b386a386328640312130a3b763b774a643a654969586b386a38692863286b2858265617364ba64b975b865b8a9b7a3b763b7a7b697b687b692b682b672b6b386
private theorem box12268_12_gram40_checked : box12268_12_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram40_run (by decide +kernel)

private def box12268_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram39_right.bind (run row12268Orientation.signs 26 0x21a7a19491b2b1a2a132213072a832a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_12_gram41_run0 : Option (Grid 12) := box12268_12_gram41_run0Rows.map Grid.ofRows
private theorem box12268_12_gram41_run0_eq : (box12268_12_gram39_right.bind (run row12268Orientation.signs 26 0x21a7a19491b2b1a2a132213072a832a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b687b672b6b986b386)) = box12268_12_gram41_run0 := by decide +kernel

private theorem box12268_12_gram41_run : box12268_12_gram39_right.bind (run row12268Orientation.signs 26 0x21a7a19491b2b1a2a132213072a832a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b687b672b6b986b386) = box12268_12_gram41_run0 :=
  box12268_12_gram41_run0_eq

def box12268_12_gram41 : Tree 12 := .close 26 0x21a7a19491b2b1a2a132213072a832a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b687b672b6b986b386
private theorem box12268_12_gram41_checked : box12268_12_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram41_run (by decide +kernel)

def box12268_12_gram39 : Tree 12 := .split 2 0x63b7b386 6 11 (-104065979444149) box12268_12_gram40 box12268_12_gram41
private theorem box12268_12_gram39_checked : box12268_12_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram39_run box12268_12_gram39_left_eq box12268_12_gram39_right_eq box12268_12_gram40_checked box12268_12_gram41_checked

private def box12268_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram38_right.bind (run row12268Orientation.signs 1 0xa986))).map Grid.toRows)
private def box12268_12_gram42_run0 : Option (Grid 12) := box12268_12_gram42_run0Rows.map Grid.ofRows
private theorem box12268_12_gram42_run0_eq : (box12268_12_gram38_right.bind (run row12268Orientation.signs 1 0xa986)) = box12268_12_gram42_run0 := by decide +kernel

private theorem box12268_12_gram42_run : box12268_12_gram38_right.bind (run row12268Orientation.signs 1 0xa986) = box12268_12_gram42_run0 :=
  box12268_12_gram42_run0_eq

private def box12268_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram42_run0 0 0 6 11 (-104065979444149) false).map Grid.toRows)
private def box12268_12_gram42_left : Option (Grid 12) := box12268_12_gram42_leftRows.map Grid.ofRows
private theorem box12268_12_gram42_left_eq : splitChild? row12268Orientation.signs box12268_12_gram42_run0 0 0 6 11 (-104065979444149) false = box12268_12_gram42_left := by decide +kernel

private def box12268_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram42_run0 0 0 6 11 (-104065979444149) true).map Grid.toRows)
private def box12268_12_gram42_right : Option (Grid 12) := box12268_12_gram42_rightRows.map Grid.ofRows
private theorem box12268_12_gram42_right_eq : splitChild? row12268Orientation.signs box12268_12_gram42_run0 0 0 6 11 (-104065979444149) true = box12268_12_gram42_right := by decide +kernel

private def box12268_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram42_left.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba75b853b8a3b763b75497b19797a687a684a674a64296a986a5869586b386b286a28692863286826564ba64b975b865b863b7b387a8b6a7b687b682b6b986b386))).map Grid.toRows)
private def box12268_12_gram43_run0 : Option (Grid 12) := box12268_12_gram43_run0Rows.map Grid.ofRows
private theorem box12268_12_gram43_run0_eq : (box12268_12_gram42_left.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba75b853b8a3b763b75497b19797a687a684a674a64296a986a5869586b386b286a28692863286826564ba64b975b865b863b7b387a8b6a7b687b682b6b986b386)) = box12268_12_gram43_run0 := by decide +kernel

private def box12268_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram43_run0.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba))).map Grid.toRows)
private def box12268_12_gram43_run32 : Option (Grid 12) := box12268_12_gram43_run32Rows.map Grid.ofRows
private theorem box12268_12_gram43_run32_eq : (box12268_12_gram43_run0.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba)) = box12268_12_gram43_run32 := by decide +kernel

private def box12268_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram43_run32.bind (run row12268Orientation.signs 16 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b7))).map Grid.toRows)
private def box12268_12_gram43_run64 : Option (Grid 12) := box12268_12_gram43_run64Rows.map Grid.ofRows
private theorem box12268_12_gram43_run64_eq : (box12268_12_gram43_run32.bind (run row12268Orientation.signs 16 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b7)) = box12268_12_gram43_run64 := by decide +kernel

private theorem box12268_12_gram43_run : box12268_12_gram42_left.bind (run row12268Orientation.signs 80 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba75b853b8a3b763b75497b19797a687a684a674a64296a986a5869586b386b286a28692863286826564ba64b975b865b863b7b387a8b6a7b687b682b6b986b386) = box12268_12_gram43_run64 :=
  run_from_eq row12268Orientation.signs 32 48 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba75b853b8a3b763b75497b19797a687a684a674a64296a986a5869586b386b286a28692863286826564ba64b975b865b863b7b387a8b6a7b687b682b6b986b386 box12268_12_gram43_run0_eq (run_from_eq row12268Orientation.signs 32 16 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba box12268_12_gram43_run32_eq (box12268_12_gram43_run64_eq))

def box12268_12_gram43 : Tree 12 := .close 80 0x219661949174745391b2b1a2a142a132423142b064806130213043103210a3b774a64296b386b4a243a2403142a064802130431032103286b086a086b06360826032a041403121303210a3b763b7b386a3863286437591a4b073a132213054ba75b853b8a3b763b75497b19797a687a684a674a64296a986a5869586b386b286a28692863286826564ba64b975b865b863b7b387a8b6a7b687b682b6b986b386
private theorem box12268_12_gram43_checked : box12268_12_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram43_run (by decide +kernel)

private def box12268_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram42_right.bind (run row12268Orientation.signs 32 0x9174718381a29162615251322130321061ba81b974a9b197a197519797a674a691a4a19491b2b1a251a2a132213032a8a3b7a9b69586b386a386b286a2869286826574b964b975b865b8a9b763b7b197a8b6a7b697b687b6b986b386))).map Grid.toRows)
private def box12268_12_gram44_run0 : Option (Grid 12) := box12268_12_gram44_run0Rows.map Grid.ofRows
private theorem box12268_12_gram44_run0_eq : (box12268_12_gram42_right.bind (run row12268Orientation.signs 32 0x9174718381a29162615251322130321061ba81b974a9b197a197519797a674a691a4a19491b2b1a251a2a132213032a8a3b7a9b69586b386a386b286a2869286826574b964b975b865b8a9b763b7b197a8b6a7b697b687b6b986b386)) = box12268_12_gram44_run0 := by decide +kernel

private def box12268_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram44_run0.bind (run row12268Orientation.signs 14 0x9174718381a29162615251322130321061ba81b974a9b197a1975197))).map Grid.toRows)
private def box12268_12_gram44_run32 : Option (Grid 12) := box12268_12_gram44_run32Rows.map Grid.ofRows
private theorem box12268_12_gram44_run32_eq : (box12268_12_gram44_run0.bind (run row12268Orientation.signs 14 0x9174718381a29162615251322130321061ba81b974a9b197a1975197)) = box12268_12_gram44_run32 := by decide +kernel

private theorem box12268_12_gram44_run : box12268_12_gram42_right.bind (run row12268Orientation.signs 46 0x9174718381a29162615251322130321061ba81b974a9b197a197519797a674a691a4a19491b2b1a251a2a132213032a8a3b7a9b69586b386a386b286a2869286826574b964b975b865b8a9b763b7b197a8b6a7b697b687b6b986b386) = box12268_12_gram44_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x9174718381a29162615251322130321061ba81b974a9b197a197519797a674a691a4a19491b2b1a251a2a132213032a8a3b7a9b69586b386a386b286a2869286826574b964b975b865b8a9b763b7b197a8b6a7b697b687b6b986b386 box12268_12_gram44_run0_eq (box12268_12_gram44_run32_eq)

def box12268_12_gram44 : Tree 12 := .close 46 0x9174718381a29162615251322130321061ba81b974a9b197a197519797a674a691a4a19491b2b1a251a2a132213032a8a3b7a9b69586b386a386b286a2869286826574b964b975b865b8a9b763b7b197a8b6a7b697b687b6b986b386
private theorem box12268_12_gram44_checked : box12268_12_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram44_run (by decide +kernel)

def box12268_12_gram42 : Tree 12 := .split 1 0xa986 6 11 (-104065979444149) box12268_12_gram43 box12268_12_gram44
private theorem box12268_12_gram42_checked : box12268_12_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram42_run box12268_12_gram42_left_eq box12268_12_gram42_right_eq box12268_12_gram43_checked box12268_12_gram44_checked

def box12268_12_gram38 : Tree 12 := .split 2 0x63b7b386 6 8 (-37656421192986) box12268_12_gram39 box12268_12_gram42
private theorem box12268_12_gram38_checked : box12268_12_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram38_run box12268_12_gram38_left_eq box12268_12_gram38_right_eq box12268_12_gram39_checked box12268_12_gram42_checked

private def box12268_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram37_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_12_gram45_run0 : Option (Grid 12) := box12268_12_gram45_run0Rows.map Grid.ofRows
private theorem box12268_12_gram45_run0_eq : (box12268_12_gram37_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_12_gram45_run0 := by decide +kernel

private theorem box12268_12_gram45_run : box12268_12_gram37_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_12_gram45_run0 :=
  box12268_12_gram45_run0_eq

private def box12268_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram45_run0 0 0 6 8 (-37656421192986) false).map Grid.toRows)
private def box12268_12_gram45_left : Option (Grid 12) := box12268_12_gram45_leftRows.map Grid.ofRows
private theorem box12268_12_gram45_left_eq : splitChild? row12268Orientation.signs box12268_12_gram45_run0 0 0 6 8 (-37656421192986) false = box12268_12_gram45_left := by decide +kernel

private def box12268_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram45_run0 0 0 6 8 (-37656421192986) true).map Grid.toRows)
private def box12268_12_gram45_right : Option (Grid 12) := box12268_12_gram45_rightRows.map Grid.ofRows
private theorem box12268_12_gram45_right_eq : splitChild? row12268Orientation.signs box12268_12_gram45_run0 0 0 6 8 (-37656421192986) true = box12268_12_gram45_right := by decide +kernel

private def box12268_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram45_left.bind (run row12268Orientation.signs 14 0x2130321021303210213032a8a2869286826565b8a3b7a8b6a986b386))).map Grid.toRows)
private def box12268_12_gram46_run0 : Option (Grid 12) := box12268_12_gram46_run0Rows.map Grid.ofRows
private theorem box12268_12_gram46_run0_eq : (box12268_12_gram45_left.bind (run row12268Orientation.signs 14 0x2130321021303210213032a8a2869286826565b8a3b7a8b6a986b386)) = box12268_12_gram46_run0 := by decide +kernel

private theorem box12268_12_gram46_run : box12268_12_gram45_left.bind (run row12268Orientation.signs 14 0x2130321021303210213032a8a2869286826565b8a3b7a8b6a986b386) = box12268_12_gram46_run0 :=
  box12268_12_gram46_run0_eq

private def box12268_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram46_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12268_12_gram46_left : Option (Grid 12) := box12268_12_gram46_leftRows.map Grid.ofRows
private theorem box12268_12_gram46_left_eq : splitChild? row12268Orientation.signs box12268_12_gram46_run0 0 0 6 11 (-81929460027095) false = box12268_12_gram46_left := by decide +kernel

private def box12268_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram46_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12268_12_gram46_right : Option (Grid 12) := box12268_12_gram46_rightRows.map Grid.ofRows
private theorem box12268_12_gram46_right_eq : splitChild? row12268Orientation.signs box12268_12_gram46_run0 0 0 6 11 (-81929460027095) true = box12268_12_gram46_right := by decide +kernel

private def box12268_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram46_left.bind (run row12268Orientation.signs 30 0x321021a932a8a3b7a9b6b386a2869286826591a4a19491b2b1a2a132213065b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b386b2863210))).map Grid.toRows)
private def box12268_12_gram47_run0 : Option (Grid 12) := box12268_12_gram47_run0Rows.map Grid.ofRows
private theorem box12268_12_gram47_run0_eq : (box12268_12_gram46_left.bind (run row12268Orientation.signs 30 0x321021a932a8a3b7a9b6b386a2869286826591a4a19491b2b1a2a132213065b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b386b2863210)) = box12268_12_gram47_run0 := by decide +kernel

private theorem box12268_12_gram47_run : box12268_12_gram46_left.bind (run row12268Orientation.signs 30 0x321021a932a8a3b7a9b6b386a2869286826591a4a19491b2b1a2a132213065b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b386b2863210) = box12268_12_gram47_run0 :=
  box12268_12_gram47_run0_eq

def box12268_12_gram47 : Tree 12 := .close 30 0x321021a932a8a3b7a9b6b386a2869286826591a4a19491b2b1a2a132213065b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b386b2863210
private theorem box12268_12_gram47_checked : box12268_12_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram47_run (by decide +kernel)

private def box12268_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram46_right.bind (run row12268Orientation.signs 24 0x321032a8a3b721977296b386a2869286826591a4a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986))).map Grid.toRows)
private def box12268_12_gram48_run0 : Option (Grid 12) := box12268_12_gram48_run0Rows.map Grid.ofRows
private theorem box12268_12_gram48_run0_eq : (box12268_12_gram46_right.bind (run row12268Orientation.signs 24 0x321032a8a3b721977296b386a2869286826591a4a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986)) = box12268_12_gram48_run0 := by decide +kernel

private theorem box12268_12_gram48_run : box12268_12_gram46_right.bind (run row12268Orientation.signs 24 0x321032a8a3b721977296b386a2869286826591a4a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986) = box12268_12_gram48_run0 :=
  box12268_12_gram48_run0_eq

def box12268_12_gram48 : Tree 12 := .close 24 0x321032a8a3b721977296b386a2869286826591a4a132213065b832a8a9b7a3b763b7b387a8b6a7b697b687b672b6b986
private theorem box12268_12_gram48_checked : box12268_12_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram48_run (by decide +kernel)

def box12268_12_gram46 : Tree 12 := .split 14 0x2130321021303210213032a8a2869286826565b8a3b7a8b6a986b386 6 11 (-81929460027095) box12268_12_gram47 box12268_12_gram48
private theorem box12268_12_gram46_checked : box12268_12_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram46_run box12268_12_gram46_left_eq box12268_12_gram46_right_eq box12268_12_gram47_checked box12268_12_gram48_checked

private def box12268_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram45_right.bind (run row12268Orientation.signs 23 0x213032102130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6a986))).map Grid.toRows)
private def box12268_12_gram49_run0 : Option (Grid 12) := box12268_12_gram49_run0Rows.map Grid.ofRows
private theorem box12268_12_gram49_run0_eq : (box12268_12_gram45_right.bind (run row12268Orientation.signs 23 0x213032102130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6a986)) = box12268_12_gram49_run0 := by decide +kernel

private theorem box12268_12_gram49_run : box12268_12_gram45_right.bind (run row12268Orientation.signs 23 0x213032102130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6a986) = box12268_12_gram49_run0 :=
  box12268_12_gram49_run0_eq

private def box12268_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram49_run0 0 0 6 11 (-81929460027095) false).map Grid.toRows)
private def box12268_12_gram49_left : Option (Grid 12) := box12268_12_gram49_leftRows.map Grid.ofRows
private theorem box12268_12_gram49_left_eq : splitChild? row12268Orientation.signs box12268_12_gram49_run0 0 0 6 11 (-81929460027095) false = box12268_12_gram49_left := by decide +kernel

private def box12268_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram49_run0 0 0 6 11 (-81929460027095) true).map Grid.toRows)
private def box12268_12_gram49_right : Option (Grid 12) := box12268_12_gram49_rightRows.map Grid.ofRows
private theorem box12268_12_gram49_right_eq : splitChild? row12268Orientation.signs box12268_12_gram49_run0 0 0 6 11 (-81929460027095) true = box12268_12_gram49_right := by decide +kernel

private def box12268_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram49_left.bind (run row12268Orientation.signs 32 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197a9b674a6b386b286a2869286826591a461a4a19491b2a132213074b964b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b986b386b2863210))).map Grid.toRows)
private def box12268_12_gram50_run0 : Option (Grid 12) := box12268_12_gram50_run0Rows.map Grid.ofRows
private theorem box12268_12_gram50_run0_eq : (box12268_12_gram49_left.bind (run row12268Orientation.signs 32 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197a9b674a6b386b286a2869286826591a461a4a19491b2a132213074b964b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b986b386b2863210)) = box12268_12_gram50_run0 := by decide +kernel

private def box12268_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram50_run0.bind (run row12268Orientation.signs 18 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197))).map Grid.toRows)
private def box12268_12_gram50_run32 : Option (Grid 12) := box12268_12_gram50_run32Rows.map Grid.ofRows
private theorem box12268_12_gram50_run32_eq : (box12268_12_gram50_run0.bind (run row12268Orientation.signs 18 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197)) = box12268_12_gram50_run32 := by decide +kernel

private theorem box12268_12_gram50_run : box12268_12_gram49_left.bind (run row12268Orientation.signs 50 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197a9b674a6b386b286a2869286826591a461a4a19491b2a132213074b964b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b986b386b2863210) = box12268_12_gram50_run32 :=
  run_from_eq row12268Orientation.signs 32 18 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197a9b674a6b386b286a2869286826591a461a4a19491b2a132213074b964b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b986b386b2863210 box12268_12_gram50_run0_eq (box12268_12_gram50_run32_eq)

def box12268_12_gram50 : Tree 12 := .close 50 0x9174718381b281a2b192916261525132927197212130321072ba74a932a8a3b7b1975197a9b674a6b386b286a2869286826591a461a4a19491b2a132213074b964b975b865b832a8a9b7a3b763b7b197b387a8b6a7b697b687b672b6b986b386b2863210
private theorem box12268_12_gram50_checked : box12268_12_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram50_run (by decide +kernel)

private def box12268_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram49_right.bind (run row12268Orientation.signs 31 0x321032a8a3b72196b386a2869286826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b2863210))).map Grid.toRows)
private def box12268_12_gram51_run0 : Option (Grid 12) := box12268_12_gram51_run0Rows.map Grid.ofRows
private theorem box12268_12_gram51_run0_eq : (box12268_12_gram49_right.bind (run row12268Orientation.signs 31 0x321032a8a3b72196b386a2869286826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b2863210)) = box12268_12_gram51_run0 := by decide +kernel

private theorem box12268_12_gram51_run : box12268_12_gram49_right.bind (run row12268Orientation.signs 31 0x321032a8a3b72196b386a2869286826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b2863210) = box12268_12_gram51_run0 :=
  box12268_12_gram51_run0_eq

def box12268_12_gram51 : Tree 12 := .close 31 0x321032a8a3b72196b386a2869286826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b763b7b197b387a8b6a7b697b687b6b986b2863210
private theorem box12268_12_gram51_checked : box12268_12_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram51_run (by decide +kernel)

def box12268_12_gram49 : Tree 12 := .split 23 0x213032102130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a3b7a8b6a986 6 11 (-81929460027095) box12268_12_gram50 box12268_12_gram51
private theorem box12268_12_gram49_checked : box12268_12_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram49_run box12268_12_gram49_left_eq box12268_12_gram49_right_eq box12268_12_gram50_checked box12268_12_gram51_checked

def box12268_12_gram45 : Tree 12 := .split 1 0xa7b6 6 8 (-37656421192986) box12268_12_gram46 box12268_12_gram49
private theorem box12268_12_gram45_checked : box12268_12_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram45_run box12268_12_gram45_left_eq box12268_12_gram45_right_eq box12268_12_gram46_checked box12268_12_gram49_checked

def box12268_12_gram37 : Tree 12 := .split 1 0x87a6 6 11 (-92997719735622) box12268_12_gram38 box12268_12_gram45
private theorem box12268_12_gram37_checked : box12268_12_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram37_run box12268_12_gram37_left_eq box12268_12_gram37_right_eq box12268_12_gram38_checked box12268_12_gram45_checked

def box12268_12_gram25 : Tree 12 := .split 2 0xa7b6b386 6 8 (-48724680901513) box12268_12_gram26 box12268_12_gram37
private theorem box12268_12_gram25_checked : box12268_12_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram25_run box12268_12_gram25_left_eq box12268_12_gram25_right_eq box12268_12_gram26_checked box12268_12_gram37_checked

private def box12268_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram24_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_12_gram52_run0 : Option (Grid 12) := box12268_12_gram52_run0Rows.map Grid.ofRows
private theorem box12268_12_gram52_run0_eq : (box12268_12_gram24_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6)) = box12268_12_gram52_run0 := by decide +kernel

private theorem box12268_12_gram52_run : box12268_12_gram24_right.bind (run row12268Orientation.signs 4 0xa6b7a7b6b6a7a7b6) = box12268_12_gram52_run0 :=
  box12268_12_gram52_run0_eq

def box12268_12_gram52 : Tree 12 := .close 4 0xa6b7a7b6b6a7a7b6
private theorem box12268_12_gram52_checked : box12268_12_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram52_run (by decide +kernel)

def box12268_12_gram24 : Tree 12 := .split 0 0x0 6 11 (-70861200318567) box12268_12_gram25 box12268_12_gram52
theorem box12268_12_gram24_checked : box12268_12_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram24_run box12268_12_gram24_left_eq box12268_12_gram24_right_eq box12268_12_gram25_checked box12268_12_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
