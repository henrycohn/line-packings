module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram77_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_7_gram125_run0 : Option (Grid 12) := box12133_7_gram125_run0Rows.map Grid.ofRows
private theorem box12133_7_gram125_run0_eq : (box12133_7_gram77_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_7_gram125_run0 := by decide +kernel

private theorem box12133_7_gram125_run : box12133_7_gram77_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_7_gram125_run0 :=
  box12133_7_gram125_run0_eq

private def box12133_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram125_run0 0 0 4 8 (63801890960899) false).map Grid.toRows)
private def box12133_7_gram125_left : Option (Grid 12) := box12133_7_gram125_leftRows.map Grid.ofRows
private theorem box12133_7_gram125_left_eq : splitChild? row12133Orientation.signs box12133_7_gram125_run0 0 0 4 8 (63801890960899) false = box12133_7_gram125_left := by decide +kernel

private def box12133_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram125_run0 0 0 4 8 (63801890960899) true).map Grid.toRows)
private def box12133_7_gram125_right : Option (Grid 12) := box12133_7_gram125_rightRows.map Grid.ofRows
private theorem box12133_7_gram125_right_eq : splitChild? row12133Orientation.signs box12133_7_gram125_run0 0 0 4 8 (63801890960899) true = box12133_7_gram125_right := by decide +kernel

private def box12133_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram125_left.bind (run row12133Orientation.signs 12 0x40814031b580b0318031b19881434381b498918481434381))).map Grid.toRows)
private def box12133_7_gram126_run0 : Option (Grid 12) := box12133_7_gram126_run0Rows.map Grid.ofRows
private theorem box12133_7_gram126_run0_eq : (box12133_7_gram125_left.bind (run row12133Orientation.signs 12 0x40814031b580b0318031b19881434381b498918481434381)) = box12133_7_gram126_run0 := by decide +kernel

private theorem box12133_7_gram126_run : box12133_7_gram125_left.bind (run row12133Orientation.signs 12 0x40814031b580b0318031b19881434381b498918481434381) = box12133_7_gram126_run0 :=
  box12133_7_gram126_run0_eq

private def box12133_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram126_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram126_left : Option (Grid 12) := box12133_7_gram126_leftRows.map Grid.ofRows
private theorem box12133_7_gram126_left_eq : splitChild? row12133Orientation.signs box12133_7_gram126_run0 0 0 1 10 (44346197587929) false = box12133_7_gram126_left := by decide +kernel

private def box12133_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram126_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram126_right : Option (Grid 12) := box12133_7_gram126_rightRows.map Grid.ofRows
private theorem box12133_7_gram126_right_eq : splitChild? row12133Orientation.signs box12133_7_gram126_run0 0 0 1 10 (44346197587929) true = box12133_7_gram126_right := by decide +kernel

private def box12133_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram126_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_7_gram127_run0 : Option (Grid 12) := box12133_7_gram127_run0Rows.map Grid.ofRows
private theorem box12133_7_gram127_run0_eq : (box12133_7_gram126_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_7_gram127_run0 := by decide +kernel

private theorem box12133_7_gram127_run : box12133_7_gram126_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_7_gram127_run0 :=
  box12133_7_gram127_run0_eq

private def box12133_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram127_run0 0 0 4 8 (46526526062585) false).map Grid.toRows)
private def box12133_7_gram127_left : Option (Grid 12) := box12133_7_gram127_leftRows.map Grid.ofRows
private theorem box12133_7_gram127_left_eq : splitChild? row12133Orientation.signs box12133_7_gram127_run0 0 0 4 8 (46526526062585) false = box12133_7_gram127_left := by decide +kernel

private def box12133_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram127_run0 0 0 4 8 (46526526062585) true).map Grid.toRows)
private def box12133_7_gram127_right : Option (Grid 12) := box12133_7_gram127_rightRows.map Grid.ofRows
private theorem box12133_7_gram127_right_eq : splitChild? row12133Orientation.signs box12133_7_gram127_run0 0 0 4 8 (46526526062585) true = box12133_7_gram127_right := by decide +kernel

private def box12133_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram127_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3324021304210b198b38442b3b493814343b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381))).map Grid.toRows)
private def box12133_7_gram128_run0 : Option (Grid 12) := box12133_7_gram128_run0Rows.map Grid.ofRows
private theorem box12133_7_gram128_run0_eq : (box12133_7_gram127_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3324021304210b198b38442b3b493814343b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381)) = box12133_7_gram128_run0 := by decide +kernel

private theorem box12133_7_gram128_run : box12133_7_gram127_left.bind (run row12133Orientation.signs 32 0xb3212130321021b3324021304210b198b38442b3b493814343b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381) = box12133_7_gram128_run0 :=
  box12133_7_gram128_run0_eq

def box12133_7_gram128 : Tree 12 := .close 32 0xb3212130321021b3324021304210b198b38442b3b493814343b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381
private theorem box12133_7_gram128_checked : box12133_7_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram128_run (by decide +kernel)

private def box12133_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram127_right.bind (run row12133Orientation.signs 12 0x814343b14031b198b384b184814343b1b498b384b1849184))).map Grid.toRows)
private def box12133_7_gram129_run0 : Option (Grid 12) := box12133_7_gram129_run0Rows.map Grid.ofRows
private theorem box12133_7_gram129_run0_eq : (box12133_7_gram127_right.bind (run row12133Orientation.signs 12 0x814343b14031b198b384b184814343b1b498b384b1849184)) = box12133_7_gram129_run0 := by decide +kernel

private theorem box12133_7_gram129_run : box12133_7_gram127_right.bind (run row12133Orientation.signs 12 0x814343b14031b198b384b184814343b1b498b384b1849184) = box12133_7_gram129_run0 :=
  box12133_7_gram129_run0_eq

private def box12133_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram129_run0 0 0 1 8 (173552807681974) false).map Grid.toRows)
private def box12133_7_gram129_left : Option (Grid 12) := box12133_7_gram129_leftRows.map Grid.ofRows
private theorem box12133_7_gram129_left_eq : splitChild? row12133Orientation.signs box12133_7_gram129_run0 0 0 1 8 (173552807681974) false = box12133_7_gram129_left := by decide +kernel

private def box12133_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram129_run0 0 0 1 8 (173552807681974) true).map Grid.toRows)
private def box12133_7_gram129_right : Option (Grid 12) := box12133_7_gram129_rightRows.map Grid.ofRows
private theorem box12133_7_gram129_right_eq : splitChild? row12133Orientation.signs box12133_7_gram129_run0 0 0 1 8 (173552807681974) true = box12133_7_gram129_right := by decide +kernel

private def box12133_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram129_left.bind (run row12133Orientation.signs 28 0xb0626032b231321021b332402140421042b332402130421042a5b384403132402130421054b843b14031b580b198b384b084438140818031))).map Grid.toRows)
private def box12133_7_gram130_run0 : Option (Grid 12) := box12133_7_gram130_run0Rows.map Grid.ofRows
private theorem box12133_7_gram130_run0_eq : (box12133_7_gram129_left.bind (run row12133Orientation.signs 28 0xb0626032b231321021b332402140421042b332402130421042a5b384403132402130421054b843b14031b580b198b384b084438140818031)) = box12133_7_gram130_run0 := by decide +kernel

private theorem box12133_7_gram130_run : box12133_7_gram129_left.bind (run row12133Orientation.signs 28 0xb0626032b231321021b332402140421042b332402130421042a5b384403132402130421054b843b14031b580b198b384b084438140818031) = box12133_7_gram130_run0 :=
  box12133_7_gram130_run0_eq

def box12133_7_gram130 : Tree 12 := .close 28 0xb0626032b231321021b332402140421042b332402130421042a5b384403132402130421054b843b14031b580b198b384b084438140818031
private theorem box12133_7_gram130_checked : box12133_7_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram130_run (by decide +kernel)

private def box12133_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram129_right.bind (run row12133Orientation.signs 19 0xb062603232b1b2312130321021b3324042b3b04343b1b2313240b198b3849184408384318031))).map Grid.toRows)
private def box12133_7_gram131_run0 : Option (Grid 12) := box12133_7_gram131_run0Rows.map Grid.ofRows
private theorem box12133_7_gram131_run0_eq : (box12133_7_gram129_right.bind (run row12133Orientation.signs 19 0xb062603232b1b2312130321021b3324042b3b04343b1b2313240b198b3849184408384318031)) = box12133_7_gram131_run0 := by decide +kernel

private theorem box12133_7_gram131_run : box12133_7_gram129_right.bind (run row12133Orientation.signs 19 0xb062603232b1b2312130321021b3324042b3b04343b1b2313240b198b3849184408384318031) = box12133_7_gram131_run0 :=
  box12133_7_gram131_run0_eq

def box12133_7_gram131 : Tree 12 := .close 19 0xb062603232b1b2312130321021b3324042b3b04343b1b2313240b198b3849184408384318031
private theorem box12133_7_gram131_checked : box12133_7_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram131_run (by decide +kernel)

def box12133_7_gram129 : Tree 12 := .split 12 0x814343b14031b198b384b184814343b1b498b384b1849184 1 8 (173552807681974) box12133_7_gram130 box12133_7_gram131
private theorem box12133_7_gram129_checked : box12133_7_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram129_run box12133_7_gram129_left_eq box12133_7_gram129_right_eq box12133_7_gram130_checked box12133_7_gram131_checked

def box12133_7_gram127 : Tree 12 := .split 1 0x42a1 4 8 (46526526062585) box12133_7_gram128 box12133_7_gram129
private theorem box12133_7_gram127_checked : box12133_7_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram126_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram127_run box12133_7_gram127_left_eq box12133_7_gram127_right_eq box12133_7_gram128_checked box12133_7_gram129_checked

private theorem box12133_7_gram132_run : box12133_7_gram126_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram126_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram126_right

private def box12133_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram126_right 0 0 4 8 (46526526062585) false).map Grid.toRows)
private def box12133_7_gram132_left : Option (Grid 12) := box12133_7_gram132_leftRows.map Grid.ofRows
private theorem box12133_7_gram132_left_eq : splitChild? row12133Orientation.signs box12133_7_gram126_right 0 0 4 8 (46526526062585) false = box12133_7_gram132_left := by decide +kernel

private def box12133_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram126_right 0 0 4 8 (46526526062585) true).map Grid.toRows)
private def box12133_7_gram132_right : Option (Grid 12) := box12133_7_gram132_rightRows.map Grid.ofRows
private theorem box12133_7_gram132_right_eq : splitChild? row12133Orientation.signs box12133_7_gram126_right 0 0 4 8 (46526526062585) true = box12133_7_gram132_right := by decide +kernel

private def box12133_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram132_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a490814081a9419031803154b8b49891848143))).map Grid.toRows)
private def box12133_7_gram133_run0 : Option (Grid 12) := box12133_7_gram133_run0Rows.map Grid.ofRows
private theorem box12133_7_gram133_run0_eq : (box12133_7_gram132_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a490814081a9419031803154b8b49891848143)) = box12133_7_gram133_run0 := by decide +kernel

private theorem box12133_7_gram133_run : box12133_7_gram132_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a490814081a9419031803154b8b49891848143) = box12133_7_gram133_run0 :=
  box12133_7_gram133_run0_eq

def box12133_7_gram133 : Tree 12 := .close 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a490814081a9419031803154b8b49891848143
private theorem box12133_7_gram133_checked : box12133_7_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram133_run (by decide +kernel)

private def box12133_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram132_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b4985398b198b38493849184b08481434381))).map Grid.toRows)
private def box12133_7_gram134_run0 : Option (Grid 12) := box12133_7_gram134_run0Rows.map Grid.ofRows
private theorem box12133_7_gram134_run0_eq : (box12133_7_gram132_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b4985398b198b38493849184b08481434381)) = box12133_7_gram134_run0 := by decide +kernel

private theorem box12133_7_gram134_run : box12133_7_gram132_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b4985398b198b38493849184b08481434381) = box12133_7_gram134_run0 :=
  box12133_7_gram134_run0_eq

def box12133_7_gram134 : Tree 12 := .close 26 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b4985398b198b38493849184b08481434381
private theorem box12133_7_gram134_checked : box12133_7_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram134_run (by decide +kernel)

def box12133_7_gram132 : Tree 12 := .split 0 0x0 4 8 (46526526062585) box12133_7_gram133 box12133_7_gram134
private theorem box12133_7_gram132_checked : box12133_7_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram126_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram132_run box12133_7_gram132_left_eq box12133_7_gram132_right_eq box12133_7_gram133_checked box12133_7_gram134_checked

def box12133_7_gram126 : Tree 12 := .split 12 0x40814031b580b0318031b19881434381b498918481434381 1 10 (44346197587929) box12133_7_gram127 box12133_7_gram132
private theorem box12133_7_gram126_checked : box12133_7_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram125_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram126_run box12133_7_gram126_left_eq box12133_7_gram126_right_eq box12133_7_gram127_checked box12133_7_gram132_checked

private def box12133_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram125_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_7_gram135_run0 : Option (Grid 12) := box12133_7_gram135_run0Rows.map Grid.ofRows
private theorem box12133_7_gram135_run0_eq : (box12133_7_gram125_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_7_gram135_run0 := by decide +kernel

private theorem box12133_7_gram135_run : box12133_7_gram125_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_7_gram135_run0 :=
  box12133_7_gram135_run0_eq

private def box12133_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram135_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram135_left : Option (Grid 12) := box12133_7_gram135_leftRows.map Grid.ofRows
private theorem box12133_7_gram135_left_eq : splitChild? row12133Orientation.signs box12133_7_gram135_run0 0 0 1 10 (44346197587929) false = box12133_7_gram135_left := by decide +kernel

private def box12133_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram135_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram135_right : Option (Grid 12) := box12133_7_gram135_rightRows.map Grid.ofRows
private theorem box12133_7_gram135_right_eq : splitChild? row12133Orientation.signs box12133_7_gram135_run0 0 0 1 10 (44346197587929) true = box12133_7_gram135_right := by decide +kernel

private def box12133_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram135_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_7_gram136_run0 : Option (Grid 12) := box12133_7_gram136_run0Rows.map Grid.ofRows
private theorem box12133_7_gram136_run0_eq : (box12133_7_gram135_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_7_gram136_run0 := by decide +kernel

private theorem box12133_7_gram136_run : box12133_7_gram135_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_7_gram136_run0 :=
  box12133_7_gram136_run0_eq

private def box12133_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram136_run0 0 0 1 8 (184092476015230) false).map Grid.toRows)
private def box12133_7_gram136_left : Option (Grid 12) := box12133_7_gram136_leftRows.map Grid.ofRows
private theorem box12133_7_gram136_left_eq : splitChild? row12133Orientation.signs box12133_7_gram136_run0 0 0 1 8 (184092476015230) false = box12133_7_gram136_left := by decide +kernel

private def box12133_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram136_run0 0 0 1 8 (184092476015230) true).map Grid.toRows)
private def box12133_7_gram136_right : Option (Grid 12) := box12133_7_gram136_rightRows.map Grid.ofRows
private theorem box12133_7_gram136_right_eq : splitChild? row12133Orientation.signs box12133_7_gram136_run0 0 0 1 8 (184092476015230) true = box12133_7_gram136_right := by decide +kernel

private def box12133_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram136_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_7_gram137_run0 : Option (Grid 12) := box12133_7_gram137_run0Rows.map Grid.ofRows
private theorem box12133_7_gram137_run0_eq : (box12133_7_gram136_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_7_gram137_run0 := by decide +kernel

private theorem box12133_7_gram137_run : box12133_7_gram136_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_7_gram137_run0 :=
  box12133_7_gram137_run0_eq

private def box12133_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram137_run0 0 0 4 8 (81077255859212) false).map Grid.toRows)
private def box12133_7_gram137_left : Option (Grid 12) := box12133_7_gram137_leftRows.map Grid.ofRows
private theorem box12133_7_gram137_left_eq : splitChild? row12133Orientation.signs box12133_7_gram137_run0 0 0 4 8 (81077255859212) false = box12133_7_gram137_left := by decide +kernel

private def box12133_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram137_run0 0 0 4 8 (81077255859212) true).map Grid.toRows)
private def box12133_7_gram137_right : Option (Grid 12) := box12133_7_gram137_rightRows.map Grid.ofRows
private theorem box12133_7_gram137_right_eq : splitChild? row12133Orientation.signs box12133_7_gram137_run0 0 0 4 8 (81077255859212) true = box12133_7_gram137_right := by decide +kernel

private def box12133_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram137_left.bind (run row12133Orientation.signs 21 0x54b8b243b58042105183b04340315398b384938443b1b731b384b18443b1b498b198ba84b38491844381))).map Grid.toRows)
private def box12133_7_gram138_run0 : Option (Grid 12) := box12133_7_gram138_run0Rows.map Grid.ofRows
private theorem box12133_7_gram138_run0_eq : (box12133_7_gram137_left.bind (run row12133Orientation.signs 21 0x54b8b243b58042105183b04340315398b384938443b1b731b384b18443b1b498b198ba84b38491844381)) = box12133_7_gram138_run0 := by decide +kernel

private theorem box12133_7_gram138_run : box12133_7_gram137_left.bind (run row12133Orientation.signs 21 0x54b8b243b58042105183b04340315398b384938443b1b731b384b18443b1b498b198ba84b38491844381) = box12133_7_gram138_run0 :=
  box12133_7_gram138_run0_eq

private def box12133_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram138_run0 0 0 1 10 (32746399530354) false).map Grid.toRows)
private def box12133_7_gram138_left : Option (Grid 12) := box12133_7_gram138_leftRows.map Grid.ofRows
private theorem box12133_7_gram138_left_eq : splitChild? row12133Orientation.signs box12133_7_gram138_run0 0 0 1 10 (32746399530354) false = box12133_7_gram138_left := by decide +kernel

private def box12133_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram138_run0 0 0 1 10 (32746399530354) true).map Grid.toRows)
private def box12133_7_gram138_right : Option (Grid 12) := box12133_7_gram138_rightRows.map Grid.ofRows
private theorem box12133_7_gram138_right_eq : splitChild? row12133Orientation.signs box12133_7_gram138_run0 0 0 1 10 (32746399530354) true = box12133_7_gram138_right := by decide +kernel

private def box12133_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram138_left.bind (run row12133Orientation.signs 23 0xb08440b3b062b27172b66072b27172b670b3b7a1b27172b6ba85a871b27172b687b3b7a1b5a1ba71ba51ba41a841))).map Grid.toRows)
private def box12133_7_gram139_run0 : Option (Grid 12) := box12133_7_gram139_run0Rows.map Grid.ofRows
private theorem box12133_7_gram139_run0_eq : (box12133_7_gram138_left.bind (run row12133Orientation.signs 23 0xb08440b3b062b27172b66072b27172b670b3b7a1b27172b6ba85a871b27172b687b3b7a1b5a1ba71ba51ba41a841)) = box12133_7_gram139_run0 := by decide +kernel

private theorem box12133_7_gram139_run : box12133_7_gram138_left.bind (run row12133Orientation.signs 23 0xb08440b3b062b27172b66072b27172b670b3b7a1b27172b6ba85a871b27172b687b3b7a1b5a1ba71ba51ba41a841) = box12133_7_gram139_run0 :=
  box12133_7_gram139_run0_eq

def box12133_7_gram139 : Tree 12 := .close 23 0xb08440b3b062b27172b66072b27172b670b3b7a1b27172b6ba85a871b27172b687b3b7a1b5a1ba71ba51ba41a841
private theorem box12133_7_gram139_checked : box12133_7_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram139_run (by decide +kernel)

private def box12133_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram138_right.bind (run row12133Orientation.signs 26 0x71522130321072b62175518375a1b2a15371a25172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a175a1ba51ba8551a4ba84a841))).map Grid.toRows)
private def box12133_7_gram140_run0 : Option (Grid 12) := box12133_7_gram140_run0Rows.map Grid.ofRows
private theorem box12133_7_gram140_run0_eq : (box12133_7_gram138_right.bind (run row12133Orientation.signs 26 0x71522130321072b62175518375a1b2a15371a25172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a175a1ba51ba8551a4ba84a841)) = box12133_7_gram140_run0 := by decide +kernel

private theorem box12133_7_gram140_run : box12133_7_gram138_right.bind (run row12133Orientation.signs 26 0x71522130321072b62175518375a1b2a15371a25172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a175a1ba51ba8551a4ba84a841) = box12133_7_gram140_run0 :=
  box12133_7_gram140_run0_eq

def box12133_7_gram140 : Tree 12 := .close 26 0x71522130321072b62175518375a1b2a15371a25172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a175a1ba51ba8551a4ba84a841
private theorem box12133_7_gram140_checked : box12133_7_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram140_run (by decide +kernel)

def box12133_7_gram138 : Tree 12 := .split 21 0x54b8b243b58042105183b04340315398b384938443b1b731b384b18443b1b498b198ba84b38491844381 1 10 (32746399530354) box12133_7_gram139 box12133_7_gram140
private theorem box12133_7_gram138_checked : box12133_7_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram137_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram138_run box12133_7_gram138_left_eq box12133_7_gram138_right_eq box12133_7_gram139_checked box12133_7_gram140_checked

private def box12133_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram137_right.bind (run row12133Orientation.signs 31 0xb3212130321021b3321021b772b6b7a6ba71b271a6b772b6b7a6b7a1b2a1ba51a6b75183ba71ba41b731b5805398b198ba84b38493849184b08443814081))).map Grid.toRows)
private def box12133_7_gram141_run0 : Option (Grid 12) := box12133_7_gram141_run0Rows.map Grid.ofRows
private theorem box12133_7_gram141_run0_eq : (box12133_7_gram137_right.bind (run row12133Orientation.signs 31 0xb3212130321021b3321021b772b6b7a6ba71b271a6b772b6b7a6b7a1b2a1ba51a6b75183ba71ba41b731b5805398b198ba84b38493849184b08443814081)) = box12133_7_gram141_run0 := by decide +kernel

private theorem box12133_7_gram141_run : box12133_7_gram137_right.bind (run row12133Orientation.signs 31 0xb3212130321021b3321021b772b6b7a6ba71b271a6b772b6b7a6b7a1b2a1ba51a6b75183ba71ba41b731b5805398b198ba84b38493849184b08443814081) = box12133_7_gram141_run0 :=
  box12133_7_gram141_run0_eq

def box12133_7_gram141 : Tree 12 := .close 31 0xb3212130321021b3321021b772b6b7a6ba71b271a6b772b6b7a6b7a1b2a1ba51a6b75183ba71ba41b731b5805398b198ba84b38493849184b08443814081
private theorem box12133_7_gram141_checked : box12133_7_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram141_run (by decide +kernel)

def box12133_7_gram137 : Tree 12 := .split 1 0x8031 4 8 (81077255859212) box12133_7_gram138 box12133_7_gram141
private theorem box12133_7_gram137_checked : box12133_7_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram137_run box12133_7_gram137_left_eq box12133_7_gram137_right_eq box12133_7_gram138_checked box12133_7_gram141_checked

private def box12133_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram136_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_7_gram142_run0 : Option (Grid 12) := box12133_7_gram142_run0Rows.map Grid.ofRows
private theorem box12133_7_gram142_run0_eq : (box12133_7_gram136_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_7_gram142_run0 := by decide +kernel

private theorem box12133_7_gram142_run : box12133_7_gram136_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_7_gram142_run0 :=
  box12133_7_gram142_run0_eq

private def box12133_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram142_run0 0 0 4 8 (81077255859212) false).map Grid.toRows)
private def box12133_7_gram142_left : Option (Grid 12) := box12133_7_gram142_leftRows.map Grid.ofRows
private theorem box12133_7_gram142_left_eq : splitChild? row12133Orientation.signs box12133_7_gram142_run0 0 0 4 8 (81077255859212) false = box12133_7_gram142_left := by decide +kernel

private def box12133_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram142_run0 0 0 4 8 (81077255859212) true).map Grid.toRows)
private def box12133_7_gram142_right : Option (Grid 12) := box12133_7_gram142_rightRows.map Grid.ofRows
private theorem box12133_7_gram142_right_eq : splitChild? row12133Orientation.signs box12133_7_gram142_run0 0 0 4 8 (81077255859212) true = box12133_7_gram142_right := by decide +kernel

private def box12133_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram142_left.bind (run row12133Orientation.signs 32 0xb0626032b23121303210b19821b3b0433240213042b3408343b1b2318031403132404210b3844083814343b180314031b198b384814343b1b498b198b1849184))).map Grid.toRows)
private def box12133_7_gram143_run0 : Option (Grid 12) := box12133_7_gram143_run0Rows.map Grid.ofRows
private theorem box12133_7_gram143_run0_eq : (box12133_7_gram142_left.bind (run row12133Orientation.signs 32 0xb0626032b23121303210b19821b3b0433240213042b3408343b1b2318031403132404210b3844083814343b180314031b198b384814343b1b498b198b1849184)) = box12133_7_gram143_run0 := by decide +kernel

private theorem box12133_7_gram143_run : box12133_7_gram142_left.bind (run row12133Orientation.signs 32 0xb0626032b23121303210b19821b3b0433240213042b3408343b1b2318031403132404210b3844083814343b180314031b198b384814343b1b498b198b1849184) = box12133_7_gram143_run0 :=
  box12133_7_gram143_run0_eq

def box12133_7_gram143 : Tree 12 := .close 32 0xb0626032b23121303210b19821b3b0433240213042b3408343b1b2318031403132404210b3844083814343b180314031b198b384814343b1b498b198b1849184
private theorem box12133_7_gram143_checked : box12133_7_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram142_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram143_run (by decide +kernel)

private def box12133_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram142_right.bind (run row12133Orientation.signs 20 0x213054b853989384b243b04343b14031b580b384b04343b14031b38443b19031b498b19851989184))).map Grid.toRows)
private def box12133_7_gram144_run0 : Option (Grid 12) := box12133_7_gram144_run0Rows.map Grid.ofRows
private theorem box12133_7_gram144_run0_eq : (box12133_7_gram142_right.bind (run row12133Orientation.signs 20 0x213054b853989384b243b04343b14031b580b384b04343b14031b38443b19031b498b19851989184)) = box12133_7_gram144_run0 := by decide +kernel

private theorem box12133_7_gram144_run : box12133_7_gram142_right.bind (run row12133Orientation.signs 20 0x213054b853989384b243b04343b14031b580b384b04343b14031b38443b19031b498b19851989184) = box12133_7_gram144_run0 :=
  box12133_7_gram144_run0_eq

private def box12133_7_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram144_run0 0 0 1 10 (32746399530354) false).map Grid.toRows)
private def box12133_7_gram144_left : Option (Grid 12) := box12133_7_gram144_leftRows.map Grid.ofRows
private theorem box12133_7_gram144_left_eq : splitChild? row12133Orientation.signs box12133_7_gram144_run0 0 0 1 10 (32746399530354) false = box12133_7_gram144_left := by decide +kernel

private def box12133_7_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram144_run0 0 0 1 10 (32746399530354) true).map Grid.toRows)
private def box12133_7_gram144_right : Option (Grid 12) := box12133_7_gram144_rightRows.map Grid.ofRows
private theorem box12133_7_gram144_right_eq : splitChild? row12133Orientation.signs box12133_7_gram144_run0 0 0 1 10 (32746399530354) true = box12133_7_gram144_right := by decide +kernel

private def box12133_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram144_left.bind (run row12133Orientation.signs 13 0xa07370a1a073a3b470b3b7a1ba85ba8474a142a1a841a341a041))).map Grid.toRows)
private def box12133_7_gram145_run0 : Option (Grid 12) := box12133_7_gram145_run0Rows.map Grid.ofRows
private theorem box12133_7_gram145_run0_eq : (box12133_7_gram144_left.bind (run row12133Orientation.signs 13 0xa07370a1a073a3b470b3b7a1ba85ba8474a142a1a841a341a041)) = box12133_7_gram145_run0 := by decide +kernel

private theorem box12133_7_gram145_run : box12133_7_gram144_left.bind (run row12133Orientation.signs 13 0xa07370a1a073a3b470b3b7a1ba85ba8474a142a1a841a341a041) = box12133_7_gram145_run0 :=
  box12133_7_gram145_run0_eq

private def box12133_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram145_run0 0 0 1 8 (195417923204603) false).map Grid.toRows)
private def box12133_7_gram145_left : Option (Grid 12) := box12133_7_gram145_leftRows.map Grid.ofRows
private theorem box12133_7_gram145_left_eq : splitChild? row12133Orientation.signs box12133_7_gram145_run0 0 0 1 8 (195417923204603) false = box12133_7_gram145_left := by decide +kernel

private def box12133_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram145_run0 0 0 1 8 (195417923204603) true).map Grid.toRows)
private def box12133_7_gram145_right : Option (Grid 12) := box12133_7_gram145_rightRows.map Grid.ofRows
private theorem box12133_7_gram145_right_eq : splitChild? row12133Orientation.signs box12133_7_gram145_run0 0 0 1 8 (195417923204603) true = box12133_7_gram145_right := by decide +kernel

private def box12133_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram145_left.bind (run row12133Orientation.signs 32 0xb062b041b231b480324040b8b07670b3b043607243b1b7a142a170a1a271ba51a04140315198518772b687b4b384a07374b1a3b143b1b7a175a1b2a1ba71ba51b7319580a250b1985198509891849084518340838031))).map Grid.toRows)
private def box12133_7_gram146_run0 : Option (Grid 12) := box12133_7_gram146_run0Rows.map Grid.ofRows
private theorem box12133_7_gram146_run0_eq : (box12133_7_gram145_left.bind (run row12133Orientation.signs 32 0xb062b041b231b480324040b8b07670b3b043607243b1b7a142a170a1a271ba51a04140315198518772b687b4b384a07374b1a3b143b1b7a175a1b2a1ba71ba51b7319580a250b1985198509891849084518340838031)) = box12133_7_gram146_run0 := by decide +kernel

private def box12133_7_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram146_run0.bind (run row12133Orientation.signs 11 0xb062b041b231b480324040b8b07670b3b043607243b1))).map Grid.toRows)
private def box12133_7_gram146_run32 : Option (Grid 12) := box12133_7_gram146_run32Rows.map Grid.ofRows
private theorem box12133_7_gram146_run32_eq : (box12133_7_gram146_run0.bind (run row12133Orientation.signs 11 0xb062b041b231b480324040b8b07670b3b043607243b1)) = box12133_7_gram146_run32 := by decide +kernel

private theorem box12133_7_gram146_run : box12133_7_gram145_left.bind (run row12133Orientation.signs 43 0xb062b041b231b480324040b8b07670b3b043607243b1b7a142a170a1a271ba51a04140315198518772b687b4b384a07374b1a3b143b1b7a175a1b2a1ba71ba51b7319580a250b1985198509891849084518340838031) = box12133_7_gram146_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xb062b041b231b480324040b8b07670b3b043607243b1b7a142a170a1a271ba51a04140315198518772b687b4b384a07374b1a3b143b1b7a175a1b2a1ba71ba51b7319580a250b1985198509891849084518340838031 box12133_7_gram146_run0_eq (box12133_7_gram146_run32_eq)

def box12133_7_gram146 : Tree 12 := .close 43 0xb062b041b231b480324040b8b07670b3b043607243b1b7a142a170a1a271ba51a04140315198518772b687b4b384a07374b1a3b143b1b7a175a1b2a1ba71ba51b7319580a250b1985198509891849084518340838031
private theorem box12133_7_gram146_checked : box12133_7_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram145_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram146_run (by decide +kernel)

private def box12133_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram145_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b3b043403132402130b38442b343b132404210b198918440838031))).map Grid.toRows)
private def box12133_7_gram147_run0 : Option (Grid 12) := box12133_7_gram147_run0Rows.map Grid.ofRows
private theorem box12133_7_gram147_run0_eq : (box12133_7_gram145_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b3b043403132402130b38442b343b132404210b198918440838031)) = box12133_7_gram147_run0 := by decide +kernel

private theorem box12133_7_gram147_run : box12133_7_gram145_right.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b3b043403132402130b38442b343b132404210b198918440838031) = box12133_7_gram147_run0 :=
  box12133_7_gram147_run0_eq

def box12133_7_gram147 : Tree 12 := .close 19 0xb0626032b2312130321021b3b043403132402130b38442b343b132404210b198918440838031
private theorem box12133_7_gram147_checked : box12133_7_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram145_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram147_run (by decide +kernel)

def box12133_7_gram145 : Tree 12 := .split 13 0xa07370a1a073a3b470b3b7a1ba85ba8474a142a1a841a341a041 1 8 (195417923204603) box12133_7_gram146 box12133_7_gram147
private theorem box12133_7_gram145_checked : box12133_7_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram144_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram145_run box12133_7_gram145_left_eq box12133_7_gram145_right_eq box12133_7_gram146_checked box12133_7_gram147_checked

private def box12133_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram144_right.bind (run row12133Orientation.signs 26 0x32b1b3212130321021b772b6b7a6b1a4b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1ba85a8b4b1a4b5a1ba8551a4ba84a841))).map Grid.toRows)
private def box12133_7_gram148_run0 : Option (Grid 12) := box12133_7_gram148_run0Rows.map Grid.ofRows
private theorem box12133_7_gram148_run0_eq : (box12133_7_gram144_right.bind (run row12133Orientation.signs 26 0x32b1b3212130321021b772b6b7a6b1a4b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1ba85a8b4b1a4b5a1ba8551a4ba84a841)) = box12133_7_gram148_run0 := by decide +kernel

private theorem box12133_7_gram148_run : box12133_7_gram144_right.bind (run row12133Orientation.signs 26 0x32b1b3212130321021b772b6b7a6b1a4b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1ba85a8b4b1a4b5a1ba8551a4ba84a841) = box12133_7_gram148_run0 :=
  box12133_7_gram148_run0_eq

def box12133_7_gram148 : Tree 12 := .close 26 0x32b1b3212130321021b772b6b7a6b1a4b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1ba85a8b4b1a4b5a1ba8551a4ba84a841
private theorem box12133_7_gram148_checked : box12133_7_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram144_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram148_run (by decide +kernel)

def box12133_7_gram144 : Tree 12 := .split 20 0x213054b853989384b243b04343b14031b580b384b04343b14031b38443b19031b498b19851989184 1 10 (32746399530354) box12133_7_gram145 box12133_7_gram148
private theorem box12133_7_gram144_checked : box12133_7_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram142_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram144_run box12133_7_gram144_left_eq box12133_7_gram144_right_eq box12133_7_gram145_checked box12133_7_gram148_checked

def box12133_7_gram142 : Tree 12 := .split 1 0x8031 4 8 (81077255859212) box12133_7_gram143 box12133_7_gram144
private theorem box12133_7_gram142_checked : box12133_7_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram142_run box12133_7_gram142_left_eq box12133_7_gram142_right_eq box12133_7_gram143_checked box12133_7_gram144_checked

def box12133_7_gram136 : Tree 12 := .split 1 0x42a1 1 8 (184092476015230) box12133_7_gram137 box12133_7_gram142
private theorem box12133_7_gram136_checked : box12133_7_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram136_run box12133_7_gram136_left_eq box12133_7_gram136_right_eq box12133_7_gram137_checked box12133_7_gram142_checked

private theorem box12133_7_gram149_run : box12133_7_gram135_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram135_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram135_right

private def box12133_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram135_right 0 0 1 8 (184092476015230) false).map Grid.toRows)
private def box12133_7_gram149_left : Option (Grid 12) := box12133_7_gram149_leftRows.map Grid.ofRows
private theorem box12133_7_gram149_left_eq : splitChild? row12133Orientation.signs box12133_7_gram135_right 0 0 1 8 (184092476015230) false = box12133_7_gram149_left := by decide +kernel

private def box12133_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram135_right 0 0 1 8 (184092476015230) true).map Grid.toRows)
private def box12133_7_gram149_right : Option (Grid 12) := box12133_7_gram149_rightRows.map Grid.ofRows
private theorem box12133_7_gram149_right_eq : splitChild? row12133Orientation.signs box12133_7_gram135_right 0 0 1 8 (184092476015230) true = box12133_7_gram149_right := by decide +kernel

private def box12133_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram149_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031))).map Grid.toRows)
private def box12133_7_gram150_run0 : Option (Grid 12) := box12133_7_gram150_run0Rows.map Grid.ofRows
private theorem box12133_7_gram150_run0_eq : (box12133_7_gram149_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031)) = box12133_7_gram150_run0 := by decide +kernel

private theorem box12133_7_gram150_run : box12133_7_gram149_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031) = box12133_7_gram150_run0 :=
  box12133_7_gram150_run0_eq

private def box12133_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram150_run0 0 0 4 8 (81077255859212) false).map Grid.toRows)
private def box12133_7_gram150_left : Option (Grid 12) := box12133_7_gram150_leftRows.map Grid.ofRows
private theorem box12133_7_gram150_left_eq : splitChild? row12133Orientation.signs box12133_7_gram150_run0 0 0 4 8 (81077255859212) false = box12133_7_gram150_left := by decide +kernel

private def box12133_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram150_run0 0 0 4 8 (81077255859212) true).map Grid.toRows)
private def box12133_7_gram150_right : Option (Grid 12) := box12133_7_gram150_rightRows.map Grid.ofRows
private theorem box12133_7_gram150_right_eq : splitChild? row12133Orientation.signs box12133_7_gram150_run0 0 0 4 8 (81077255859212) true = box12133_7_gram150_right := by decide +kernel

private def box12133_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram150_left.bind (run row12133Orientation.signs 30 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b18491844381a841))).map Grid.toRows)
private def box12133_7_gram151_run0 : Option (Grid 12) := box12133_7_gram151_run0Rows.map Grid.ofRows
private theorem box12133_7_gram151_run0_eq : (box12133_7_gram150_left.bind (run row12133Orientation.signs 30 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b18491844381a841)) = box12133_7_gram151_run0 := by decide +kernel

private theorem box12133_7_gram151_run : box12133_7_gram150_left.bind (run row12133Orientation.signs 30 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b18491844381a841) = box12133_7_gram151_run0 :=
  box12133_7_gram151_run0_eq

def box12133_7_gram151 : Tree 12 := .close 30 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b18491844381a841
private theorem box12133_7_gram151_checked : box12133_7_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram150_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram151_run (by decide +kernel)

private def box12133_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram150_right.bind (run row12133Orientation.signs 28 0xb3212130321021b772b6b7a6b1a4b384b7a1b271a6b772b6b7a6ba85a8b4b7a1b5a1b2a1ba85a8b4b5a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_7_gram152_run0 : Option (Grid 12) := box12133_7_gram152_run0Rows.map Grid.ofRows
private theorem box12133_7_gram152_run0_eq : (box12133_7_gram150_right.bind (run row12133Orientation.signs 28 0xb3212130321021b772b6b7a6b1a4b384b7a1b271a6b772b6b7a6ba85a8b4b7a1b5a1b2a1ba85a8b4b5a1ba41b498b198ba85ba849184a841)) = box12133_7_gram152_run0 := by decide +kernel

private theorem box12133_7_gram152_run : box12133_7_gram150_right.bind (run row12133Orientation.signs 28 0xb3212130321021b772b6b7a6b1a4b384b7a1b271a6b772b6b7a6ba85a8b4b7a1b5a1b2a1ba85a8b4b5a1ba41b498b198ba85ba849184a841) = box12133_7_gram152_run0 :=
  box12133_7_gram152_run0_eq

def box12133_7_gram152 : Tree 12 := .close 28 0xb3212130321021b772b6b7a6b1a4b384b7a1b271a6b772b6b7a6ba85a8b4b7a1b5a1b2a1ba85a8b4b5a1ba41b498b198ba85ba849184a841
private theorem box12133_7_gram152_checked : box12133_7_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram150_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram152_run (by decide +kernel)

def box12133_7_gram150 : Tree 12 := .split 8 0xb580b084518353989384438140818031 4 8 (81077255859212) box12133_7_gram151 box12133_7_gram152
private theorem box12133_7_gram150_checked : box12133_7_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram150_run box12133_7_gram150_left_eq box12133_7_gram150_right_eq box12133_7_gram151_checked box12133_7_gram152_checked

private def box12133_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram149_right.bind (run row12133Orientation.signs 11 0x51a454b8b580b043403143b1b198b384918443818031))).map Grid.toRows)
private def box12133_7_gram153_run0 : Option (Grid 12) := box12133_7_gram153_run0Rows.map Grid.ofRows
private theorem box12133_7_gram153_run0_eq : (box12133_7_gram149_right.bind (run row12133Orientation.signs 11 0x51a454b8b580b043403143b1b198b384918443818031)) = box12133_7_gram153_run0 := by decide +kernel

private theorem box12133_7_gram153_run : box12133_7_gram149_right.bind (run row12133Orientation.signs 11 0x51a454b8b580b043403143b1b198b384918443818031) = box12133_7_gram153_run0 :=
  box12133_7_gram153_run0_eq

private def box12133_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram153_run0 0 0 4 8 (81077255859212) false).map Grid.toRows)
private def box12133_7_gram153_left : Option (Grid 12) := box12133_7_gram153_leftRows.map Grid.ofRows
private theorem box12133_7_gram153_left_eq : splitChild? row12133Orientation.signs box12133_7_gram153_run0 0 0 4 8 (81077255859212) false = box12133_7_gram153_left := by decide +kernel

private def box12133_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram153_run0 0 0 4 8 (81077255859212) true).map Grid.toRows)
private def box12133_7_gram153_right : Option (Grid 12) := box12133_7_gram153_rightRows.map Grid.ofRows
private theorem box12133_7_gram153_right_eq : splitChild? row12133Orientation.signs box12133_7_gram153_run0 0 0 4 8 (81077255859212) true = box12133_7_gram153_right := by decide +kernel

private def box12133_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram153_left.bind (run row12133Orientation.signs 21 0xb1a5a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba848143b58054b8b4989184b0844081a841))).map Grid.toRows)
private def box12133_7_gram154_run0 : Option (Grid 12) := box12133_7_gram154_run0Rows.map Grid.ofRows
private theorem box12133_7_gram154_run0_eq : (box12133_7_gram153_left.bind (run row12133Orientation.signs 21 0xb1a5a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba848143b58054b8b4989184b0844081a841)) = box12133_7_gram154_run0 := by decide +kernel

private theorem box12133_7_gram154_run : box12133_7_gram153_left.bind (run row12133Orientation.signs 21 0xb1a5a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba848143b58054b8b4989184b0844081a841) = box12133_7_gram154_run0 :=
  box12133_7_gram154_run0_eq

def box12133_7_gram154 : Tree 12 := .close 21 0xb1a5a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba848143b58054b8b4989184b0844081a841
private theorem box12133_7_gram154_checked : box12133_7_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram154_run (by decide +kernel)

private def box12133_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram153_right.bind (run row12133Orientation.signs 24 0xb1a5a1b4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b593b4985398b1985198ba8593849184a841))).map Grid.toRows)
private def box12133_7_gram155_run0 : Option (Grid 12) := box12133_7_gram155_run0Rows.map Grid.ofRows
private theorem box12133_7_gram155_run0_eq : (box12133_7_gram153_right.bind (run row12133Orientation.signs 24 0xb1a5a1b4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b593b4985398b1985198ba8593849184a841)) = box12133_7_gram155_run0 := by decide +kernel

private theorem box12133_7_gram155_run : box12133_7_gram153_right.bind (run row12133Orientation.signs 24 0xb1a5a1b4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b593b4985398b1985198ba8593849184a841) = box12133_7_gram155_run0 :=
  box12133_7_gram155_run0_eq

def box12133_7_gram155 : Tree 12 := .close 24 0xb1a5a1b4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b593b4985398b1985198ba8593849184a841
private theorem box12133_7_gram155_checked : box12133_7_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram155_run (by decide +kernel)

def box12133_7_gram153 : Tree 12 := .split 11 0x51a454b8b580b043403143b1b198b384918443818031 4 8 (81077255859212) box12133_7_gram154 box12133_7_gram155
private theorem box12133_7_gram153_checked : box12133_7_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram153_run box12133_7_gram153_left_eq box12133_7_gram153_right_eq box12133_7_gram154_checked box12133_7_gram155_checked

def box12133_7_gram149 : Tree 12 := .split 0 0x0 1 8 (184092476015230) box12133_7_gram150 box12133_7_gram153
private theorem box12133_7_gram149_checked : box12133_7_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram149_run box12133_7_gram149_left_eq box12133_7_gram149_right_eq box12133_7_gram150_checked box12133_7_gram153_checked

def box12133_7_gram135 : Tree 12 := .split 1 0xb498 1 10 (44346197587929) box12133_7_gram136 box12133_7_gram149
private theorem box12133_7_gram135_checked : box12133_7_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram135_run box12133_7_gram135_left_eq box12133_7_gram135_right_eq box12133_7_gram136_checked box12133_7_gram149_checked

def box12133_7_gram125 : Tree 12 := .split 1 0x8431 4 8 (63801890960899) box12133_7_gram126 box12133_7_gram135
theorem box12133_7_gram125_checked : box12133_7_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram77_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram125_run box12133_7_gram125_left_eq box12133_7_gram125_right_eq box12133_7_gram126_checked box12133_7_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
