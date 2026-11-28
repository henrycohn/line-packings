module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram151_left.bind (run row12133Orientation.signs 7 0x938181434381b498918481434381))).map Grid.toRows)
private def box12133_13_gram152_run0 : Option (Grid 12) := box12133_13_gram152_run0Rows.map Grid.ofRows
private theorem box12133_13_gram152_run0_eq : (box12133_13_gram151_left.bind (run row12133Orientation.signs 7 0x938181434381b498918481434381)) = box12133_13_gram152_run0 := by decide +kernel

private theorem box12133_13_gram152_run : box12133_13_gram151_left.bind (run row12133Orientation.signs 7 0x938181434381b498918481434381) = box12133_13_gram152_run0 :=
  box12133_13_gram152_run0_eq

private def box12133_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram152_run0 0 0 1 10 (50342003818983) false).map Grid.toRows)
private def box12133_13_gram152_left : Option (Grid 12) := box12133_13_gram152_leftRows.map Grid.ofRows
private theorem box12133_13_gram152_left_eq : splitChild? row12133Orientation.signs box12133_13_gram152_run0 0 0 1 10 (50342003818983) false = box12133_13_gram152_left := by decide +kernel

private def box12133_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram152_run0 0 0 1 10 (50342003818983) true).map Grid.toRows)
private def box12133_13_gram152_right : Option (Grid 12) := box12133_13_gram152_rightRows.map Grid.ofRows
private theorem box12133_13_gram152_right_eq : splitChild? row12133Orientation.signs box12133_13_gram152_run0 0 0 1 10 (50342003818983) true = box12133_13_gram152_right := by decide +kernel

private def box12133_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram152_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_13_gram153_run0 : Option (Grid 12) := box12133_13_gram153_run0Rows.map Grid.ofRows
private theorem box12133_13_gram153_run0_eq : (box12133_13_gram152_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_13_gram153_run0 := by decide +kernel

private theorem box12133_13_gram153_run : box12133_13_gram152_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_13_gram153_run0 :=
  box12133_13_gram153_run0_eq

private def box12133_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram153_run0 0 0 4 8 (51505009467393) false).map Grid.toRows)
private def box12133_13_gram153_left : Option (Grid 12) := box12133_13_gram153_leftRows.map Grid.ofRows
private theorem box12133_13_gram153_left_eq : splitChild? row12133Orientation.signs box12133_13_gram153_run0 0 0 4 8 (51505009467393) false = box12133_13_gram153_left := by decide +kernel

private def box12133_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram153_run0 0 0 4 8 (51505009467393) true).map Grid.toRows)
private def box12133_13_gram153_right : Option (Grid 12) := box12133_13_gram153_rightRows.map Grid.ofRows
private theorem box12133_13_gram153_right_eq : splitChild? row12133Orientation.signs box12133_13_gram153_run0 0 0 4 8 (51505009467393) true = box12133_13_gram153_right := by decide +kernel

private def box12133_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram153_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b03121303210b398b198938421b332402130421042b3b493814343b1b231403132404210b398b1989384b493814343b19381408180314031b398b493814343b19381b498b398b1989384918481434381))).map Grid.toRows)
private def box12133_13_gram154_run0 : Option (Grid 12) := box12133_13_gram154_run0Rows.map Grid.ofRows
private theorem box12133_13_gram154_run0_eq : (box12133_13_gram153_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b03121303210b398b198938421b332402130421042b3b493814343b1b231403132404210b398b1989384b493814343b19381408180314031b398b493814343b19381b498b398b1989384918481434381)) = box12133_13_gram154_run0 := by decide +kernel

private def box12133_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram154_run0.bind (run row12133Orientation.signs 12 0xb062603232b1b231b03121303210b398b198938421b33240))).map Grid.toRows)
private def box12133_13_gram154_run32 : Option (Grid 12) := box12133_13_gram154_run32Rows.map Grid.ofRows
private theorem box12133_13_gram154_run32_eq : (box12133_13_gram154_run0.bind (run row12133Orientation.signs 12 0xb062603232b1b231b03121303210b398b198938421b33240)) = box12133_13_gram154_run32 := by decide +kernel

private theorem box12133_13_gram154_run : box12133_13_gram153_left.bind (run row12133Orientation.signs 44 0xb062603232b1b231b03121303210b398b198938421b332402130421042b3b493814343b1b231403132404210b398b1989384b493814343b19381408180314031b398b493814343b19381b498b398b1989384918481434381) = box12133_13_gram154_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb062603232b1b231b03121303210b398b198938421b332402130421042b3b493814343b1b231403132404210b398b1989384b493814343b19381408180314031b398b493814343b19381b498b398b1989384918481434381 box12133_13_gram154_run0_eq (box12133_13_gram154_run32_eq)

def box12133_13_gram154 : Tree 12 := .close 44 0xb062603232b1b231b03121303210b398b198938421b332402130421042b3b493814343b1b231403132404210b398b1989384b493814343b19381408180314031b398b493814343b19381b498b398b1989384918481434381
private theorem box12133_13_gram154_checked : box12133_13_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram153_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram154_run (by decide +kernel)

private def box12133_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram153_right.bind (run row12133Orientation.signs 12 0x814343b1b384b18443b14031b498b198b384918481434381))).map Grid.toRows)
private def box12133_13_gram155_run0 : Option (Grid 12) := box12133_13_gram155_run0Rows.map Grid.ofRows
private theorem box12133_13_gram155_run0_eq : (box12133_13_gram153_right.bind (run row12133Orientation.signs 12 0x814343b1b384b18443b14031b498b198b384918481434381)) = box12133_13_gram155_run0 := by decide +kernel

private theorem box12133_13_gram155_run : box12133_13_gram153_right.bind (run row12133Orientation.signs 12 0x814343b1b384b18443b14031b498b198b384918481434381) = box12133_13_gram155_run0 :=
  box12133_13_gram155_run0_eq

private def box12133_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram155_run0 0 0 1 8 (176722431149798) false).map Grid.toRows)
private def box12133_13_gram155_left : Option (Grid 12) := box12133_13_gram155_leftRows.map Grid.ofRows
private theorem box12133_13_gram155_left_eq : splitChild? row12133Orientation.signs box12133_13_gram155_run0 0 0 1 8 (176722431149798) false = box12133_13_gram155_left := by decide +kernel

private def box12133_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram155_run0 0 0 1 8 (176722431149798) true).map Grid.toRows)
private def box12133_13_gram155_right : Option (Grid 12) := box12133_13_gram155_rightRows.map Grid.ofRows
private theorem box12133_13_gram155_right_eq : splitChild? row12133Orientation.signs box12133_13_gram155_run0 0 0 1 8 (176722431149798) true = box12133_13_gram155_right := by decide +kernel

private def box12133_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram155_left.bind (run row12133Orientation.signs 32 0x42a121303240421042a121303240421042a1213040313240421054b843b142a14031b5802130b384b084518343b15380324042105398b38443b1b7314031b198b3849384438140818031))).map Grid.toRows)
private def box12133_13_gram156_run0 : Option (Grid 12) := box12133_13_gram156_run0Rows.map Grid.ofRows
private theorem box12133_13_gram156_run0_eq : (box12133_13_gram155_left.bind (run row12133Orientation.signs 32 0x42a121303240421042a121303240421042a1213040313240421054b843b142a14031b5802130b384b084518343b15380324042105398b38443b1b7314031b198b3849384438140818031)) = box12133_13_gram156_run0 := by decide +kernel

private def box12133_13_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram156_run0.bind (run row12133Orientation.signs 5 0x42a121303240421042a1))).map Grid.toRows)
private def box12133_13_gram156_run32 : Option (Grid 12) := box12133_13_gram156_run32Rows.map Grid.ofRows
private theorem box12133_13_gram156_run32_eq : (box12133_13_gram156_run0.bind (run row12133Orientation.signs 5 0x42a121303240421042a1)) = box12133_13_gram156_run32 := by decide +kernel

private theorem box12133_13_gram156_run : box12133_13_gram155_left.bind (run row12133Orientation.signs 37 0x42a121303240421042a121303240421042a1213040313240421054b843b142a14031b5802130b384b084518343b15380324042105398b38443b1b7314031b198b3849384438140818031) = box12133_13_gram156_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x42a121303240421042a121303240421042a1213040313240421054b843b142a14031b5802130b384b084518343b15380324042105398b38443b1b7314031b198b3849384438140818031 box12133_13_gram156_run0_eq (box12133_13_gram156_run32_eq)

private def box12133_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram156_run32 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram156_left : Option (Grid 12) := box12133_13_gram156_leftRows.map Grid.ofRows
private theorem box12133_13_gram156_left_eq : splitChild? row12133Orientation.signs box12133_13_gram156_run32 0 0 1 10 (39012147960655) false = box12133_13_gram156_left := by decide +kernel

private def box12133_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram156_run32 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram156_right : Option (Grid 12) := box12133_13_gram156_rightRows.map Grid.ofRows
private theorem box12133_13_gram156_right_eq : splitChild? row12133Orientation.signs box12133_13_gram156_run32 0 0 1 10 (39012147960655) true = box12133_13_gram156_right := by decide +kernel

private def box12133_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram156_left.bind (run row12133Orientation.signs 16 0x60b2b0626032b2312130321021b332402140213042b3324042b342a132404210))).map Grid.toRows)
private def box12133_13_gram157_run0 : Option (Grid 12) := box12133_13_gram157_run0Rows.map Grid.ofRows
private theorem box12133_13_gram157_run0_eq : (box12133_13_gram156_left.bind (run row12133Orientation.signs 16 0x60b2b0626032b2312130321021b332402140213042b3324042b342a132404210)) = box12133_13_gram157_run0 := by decide +kernel

private theorem box12133_13_gram157_run : box12133_13_gram156_left.bind (run row12133Orientation.signs 16 0x60b2b0626032b2312130321021b332402140213042b3324042b342a132404210) = box12133_13_gram157_run0 :=
  box12133_13_gram157_run0_eq

def box12133_13_gram157 : Tree 12 := .close 16 0x60b2b0626032b2312130321021b332402140213042b3324042b342a132404210
private theorem box12133_13_gram157_checked : box12133_13_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram157_run (by decide +kernel)

private def box12133_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram156_right.bind (run row12133Orientation.signs 31 0xb0626032b23121303210217551a421b3725132402140213054b872b642b3b7a1b5a175a1b2a1a25132402130ba8551a4ba8442b342a1a841b23132404210))).map Grid.toRows)
private def box12133_13_gram158_run0 : Option (Grid 12) := box12133_13_gram158_run0Rows.map Grid.ofRows
private theorem box12133_13_gram158_run0_eq : (box12133_13_gram156_right.bind (run row12133Orientation.signs 31 0xb0626032b23121303210217551a421b3725132402140213054b872b642b3b7a1b5a175a1b2a1a25132402130ba8551a4ba8442b342a1a841b23132404210)) = box12133_13_gram158_run0 := by decide +kernel

private theorem box12133_13_gram158_run : box12133_13_gram156_right.bind (run row12133Orientation.signs 31 0xb0626032b23121303210217551a421b3725132402140213054b872b642b3b7a1b5a175a1b2a1a25132402130ba8551a4ba8442b342a1a841b23132404210) = box12133_13_gram158_run0 :=
  box12133_13_gram158_run0_eq

def box12133_13_gram158 : Tree 12 := .close 31 0xb0626032b23121303210217551a421b3725132402140213054b872b642b3b7a1b5a175a1b2a1a25132402130ba8551a4ba8442b342a1a841b23132404210
private theorem box12133_13_gram158_checked : box12133_13_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram158_run (by decide +kernel)

def box12133_13_gram156 : Tree 12 := .split 37 0x42a121303240421042a121303240421042a1213040313240421054b843b142a14031b5802130b384b084518343b15380324042105398b38443b1b7314031b198b3849384438140818031 1 10 (39012147960655) box12133_13_gram157 box12133_13_gram158
private theorem box12133_13_gram156_checked : box12133_13_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram156_run box12133_13_gram156_left_eq box12133_13_gram156_right_eq box12133_13_gram157_checked box12133_13_gram158_checked

private def box12133_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram155_right.bind (run row12133Orientation.signs 32 0x60b363b260b2b0626032b2312130321021b3b0434031324021304210b38442b343b142a1b2314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031))).map Grid.toRows)
private def box12133_13_gram159_run0 : Option (Grid 12) := box12133_13_gram159_run0Rows.map Grid.ofRows
private theorem box12133_13_gram159_run0_eq : (box12133_13_gram155_right.bind (run row12133Orientation.signs 32 0x60b363b260b2b0626032b2312130321021b3b0434031324021304210b38442b343b142a1b2314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031)) = box12133_13_gram159_run0 := by decide +kernel

private def box12133_13_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram159_run0.bind (run row12133Orientation.signs 8 0x60b363b260b2b0626032b23121303210))).map Grid.toRows)
private def box12133_13_gram159_run32 : Option (Grid 12) := box12133_13_gram159_run32Rows.map Grid.ofRows
private theorem box12133_13_gram159_run32_eq : (box12133_13_gram159_run0.bind (run row12133Orientation.signs 8 0x60b363b260b2b0626032b23121303210)) = box12133_13_gram159_run32 := by decide +kernel

private theorem box12133_13_gram159_run : box12133_13_gram155_right.bind (run row12133Orientation.signs 40 0x60b363b260b2b0626032b2312130321021b3b0434031324021304210b38442b343b142a1b2314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031) = box12133_13_gram159_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x60b363b260b2b0626032b2312130321021b3b0434031324021304210b38442b343b142a1b2314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031 box12133_13_gram159_run0_eq (box12133_13_gram159_run32_eq)

def box12133_13_gram159 : Tree 12 := .close 40 0x60b363b260b2b0626032b2312130321021b3b0434031324021304210b38442b343b142a1b2314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031
private theorem box12133_13_gram159_checked : box12133_13_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram155_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram159_run (by decide +kernel)

def box12133_13_gram155 : Tree 12 := .split 12 0x814343b1b384b18443b14031b498b198b384918481434381 1 8 (176722431149798) box12133_13_gram156 box12133_13_gram159
private theorem box12133_13_gram155_checked : box12133_13_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram153_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram155_run box12133_13_gram155_left_eq box12133_13_gram155_right_eq box12133_13_gram156_checked box12133_13_gram159_checked

def box12133_13_gram153 : Tree 12 := .split 1 0x42a1 4 8 (51505009467393) box12133_13_gram154 box12133_13_gram155
private theorem box12133_13_gram153_checked : box12133_13_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram152_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram153_run box12133_13_gram153_left_eq box12133_13_gram153_right_eq box12133_13_gram154_checked box12133_13_gram155_checked

private theorem box12133_13_gram160_run : box12133_13_gram152_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram152_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram152_right

private def box12133_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram152_right 0 0 4 8 (51505009467393) false).map Grid.toRows)
private def box12133_13_gram160_left : Option (Grid 12) := box12133_13_gram160_leftRows.map Grid.ofRows
private theorem box12133_13_gram160_left_eq : splitChild? row12133Orientation.signs box12133_13_gram152_right 0 0 4 8 (51505009467393) false = box12133_13_gram160_left := by decide +kernel

private def box12133_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram152_right 0 0 4 8 (51505009467393) true).map Grid.toRows)
private def box12133_13_gram160_right : Option (Grid 12) := box12133_13_gram160_rightRows.map Grid.ofRows
private theorem box12133_13_gram160_right_eq : splitChild? row12133Orientation.signs box12133_13_gram152_right 0 0 4 8 (51505009467393) true = box12133_13_gram160_right := by decide +kernel

private def box12133_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram160_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098509851a4b4935483814343b19381a041903180314031b39853989384b493814343b1ba8193814081ba71a941a8418031b19891848143))).map Grid.toRows)
private def box12133_13_gram161_run0 : Option (Grid 12) := box12133_13_gram161_run0Rows.map Grid.ofRows
private theorem box12133_13_gram161_run0_eq : (box12133_13_gram160_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098509851a4b4935483814343b19381a041903180314031b39853989384b493814343b1ba8193814081ba71a941a8418031b19891848143)) = box12133_13_gram161_run0 := by decide +kernel

private def box12133_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram161_run0.bind (run row12133Orientation.signs 7 0xb052b5a1b2a1ba51a251ba41b580))).map Grid.toRows)
private def box12133_13_gram161_run32 : Option (Grid 12) := box12133_13_gram161_run32Rows.map Grid.ofRows
private theorem box12133_13_gram161_run32_eq : (box12133_13_gram161_run0.bind (run row12133Orientation.signs 7 0xb052b5a1b2a1ba51a251ba41b580)) = box12133_13_gram161_run32 := by decide +kernel

private theorem box12133_13_gram161_run : box12133_13_gram160_left.bind (run row12133Orientation.signs 39 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098509851a4b4935483814343b19381a041903180314031b39853989384b493814343b1ba8193814081ba71a941a8418031b19891848143) = box12133_13_gram161_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098509851a4b4935483814343b19381a041903180314031b39853989384b493814343b1ba8193814081ba71a941a8418031b19891848143 box12133_13_gram161_run0_eq (box12133_13_gram161_run32_eq)

def box12133_13_gram161 : Tree 12 := .close 39 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098509851a4b4935483814343b19381a041903180314031b39853989384b493814343b1ba8193814081ba71a941a8418031b19891848143
private theorem box12133_13_gram161_checked : box12133_13_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram161_run (by decide +kernel)

private def box12133_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram160_right.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b14031b58054b85398b1988143b04343b1903180314031b580b198b38493848143b04343b1408180314031b198b384b184814343b1b498b198b384b18481434381))).map Grid.toRows)
private def box12133_13_gram162_run0 : Option (Grid 12) := box12133_13_gram162_run0Rows.map Grid.ofRows
private theorem box12133_13_gram162_run0_eq : (box12133_13_gram160_right.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b14031b58054b85398b1988143b04343b1903180314031b580b198b38493848143b04343b1408180314031b198b384b184814343b1b498b198b384b18481434381)) = box12133_13_gram162_run0 := by decide +kernel

private def box12133_13_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram162_run0.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b1))).map Grid.toRows)
private def box12133_13_gram162_run32 : Option (Grid 12) := box12133_13_gram162_run32Rows.map Grid.ofRows
private theorem box12133_13_gram162_run32_eq : (box12133_13_gram162_run0.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b1)) = box12133_13_gram162_run32 := by decide +kernel

private def box12133_13_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram162_run32.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251))).map Grid.toRows)
private def box12133_13_gram162_run64 : Option (Grid 12) := box12133_13_gram162_run64Rows.map Grid.ofRows
private theorem box12133_13_gram162_run64_eq : (box12133_13_gram162_run32.bind (run row12133Orientation.signs 32 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251)) = box12133_13_gram162_run64 := by decide +kernel

private def box12133_13_gram162_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram162_run64.bind (run row12133Orientation.signs 11 0x405254a150a14251a041403142b02130321054b851a4))).map Grid.toRows)
private def box12133_13_gram162_run96 : Option (Grid 12) := box12133_13_gram162_run96Rows.map Grid.ofRows
private theorem box12133_13_gram162_run96_eq : (box12133_13_gram162_run64.bind (run row12133Orientation.signs 11 0x405254a150a14251a041403142b02130321054b851a4)) = box12133_13_gram162_run96 := by decide +kernel

private theorem box12133_13_gram162_run : box12133_13_gram160_right.bind (run row12133Orientation.signs 107 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b14031b58054b85398b1988143b04343b1903180314031b580b198b38493848143b04343b1408180314031b198b384b184814343b1b498b198b384b18481434381) = box12133_13_gram162_run96 :=
  run_from_eq row12133Orientation.signs 32 75 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b14031b58054b85398b1988143b04343b1903180314031b580b198b38493848143b04343b1408180314031b198b384b184814343b1b498b198b384b18481434381 box12133_13_gram162_run0_eq (run_from_eq row12133Orientation.signs 32 43 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b1 box12133_13_gram162_run32_eq (run_from_eq row12133Orientation.signs 32 11 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251 box12133_13_gram162_run64_eq (box12133_13_gram162_run96_eq)))

def box12133_13_gram162 : Tree 12 := .close 107 0x405254a150a14251a041403142b02130321054b851a4215442b340b35183b243b043b05243b154a1b58153815081425180314031324054b85398b19842a5918551a4b38493845183b243814343b154a1b58153714251403154b851a4b384518375a154a1b581537154b85398b19851a493845183814343b175a1b580531054b85398b198509851a4b3849384908451838143b04343b14031b58054b85398b1988143b04343b1903180314031b580b198b38493848143b04343b1408180314031b198b384b184814343b1b498b198b384b18481434381
private theorem box12133_13_gram162_checked : box12133_13_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram162_run (by decide +kernel)

def box12133_13_gram160 : Tree 12 := .split 0 0x0 4 8 (51505009467393) box12133_13_gram161 box12133_13_gram162
private theorem box12133_13_gram160_checked : box12133_13_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram152_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram160_run box12133_13_gram160_left_eq box12133_13_gram160_right_eq box12133_13_gram161_checked box12133_13_gram162_checked

def box12133_13_gram152 : Tree 12 := .split 7 0x938181434381b498918481434381 1 10 (50342003818983) box12133_13_gram153 box12133_13_gram160
theorem box12133_13_gram152_checked : box12133_13_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram152_run box12133_13_gram152_left_eq box12133_13_gram152_right_eq box12133_13_gram153_checked box12133_13_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
