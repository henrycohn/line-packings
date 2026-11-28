module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram149_left.bind (run row12133Orientation.signs 16 0x4031b580814343819081b03190318031b1989384814393814381918481434381))).map Grid.toRows)
private def box12133_12_gram150_run0 : Option (Grid 12) := box12133_12_gram150_run0Rows.map Grid.ofRows
private theorem box12133_12_gram150_run0_eq : (box12133_12_gram149_left.bind (run row12133Orientation.signs 16 0x4031b580814343819081b03190318031b1989384814393814381918481434381)) = box12133_12_gram150_run0 := by decide +kernel

private theorem box12133_12_gram150_run : box12133_12_gram149_left.bind (run row12133Orientation.signs 16 0x4031b580814343819081b03190318031b1989384814393814381918481434381) = box12133_12_gram150_run0 :=
  box12133_12_gram150_run0_eq

private def box12133_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram150_run0 0 0 1 10 (49338460039980) false).map Grid.toRows)
private def box12133_12_gram150_left : Option (Grid 12) := box12133_12_gram150_leftRows.map Grid.ofRows
private theorem box12133_12_gram150_left_eq : splitChild? row12133Orientation.signs box12133_12_gram150_run0 0 0 1 10 (49338460039980) false = box12133_12_gram150_left := by decide +kernel

private def box12133_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram150_run0 0 0 1 10 (49338460039980) true).map Grid.toRows)
private def box12133_12_gram150_right : Option (Grid 12) := box12133_12_gram150_rightRows.map Grid.ofRows
private theorem box12133_12_gram150_right_eq : splitChild? row12133Orientation.signs box12133_12_gram150_run0 0 0 1 10 (49338460039980) true = box12133_12_gram150_right := by decide +kernel

private def box12133_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram150_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_12_gram151_run0 : Option (Grid 12) := box12133_12_gram151_run0Rows.map Grid.ofRows
private theorem box12133_12_gram151_run0_eq : (box12133_12_gram150_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_12_gram151_run0 := by decide +kernel

private theorem box12133_12_gram151_run : box12133_12_gram150_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_12_gram151_run0 :=
  box12133_12_gram151_run0_eq

private def box12133_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram151_run0 0 0 4 8 (50667480467066) false).map Grid.toRows)
private def box12133_12_gram151_left : Option (Grid 12) := box12133_12_gram151_leftRows.map Grid.ofRows
private theorem box12133_12_gram151_left_eq : splitChild? row12133Orientation.signs box12133_12_gram151_run0 0 0 4 8 (50667480467066) false = box12133_12_gram151_left := by decide +kernel

private def box12133_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram151_run0 0 0 4 8 (50667480467066) true).map Grid.toRows)
private def box12133_12_gram151_right : Option (Grid 12) := box12133_12_gram151_rightRows.map Grid.ofRows
private theorem box12133_12_gram151_right_eq : splitChild? row12133Orientation.signs box12133_12_gram151_run0 0 0 4 8 (50667480467066) true = box12133_12_gram151_right := by decide +kernel

private def box12133_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram151_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b0312130321021b332402130b19842b3b49343b1b23132404210b3989384b4939381408180314031814343b1b498b398b198938491848143))).map Grid.toRows)
private def box12133_12_gram152_run0 : Option (Grid 12) := box12133_12_gram152_run0Rows.map Grid.ofRows
private theorem box12133_12_gram152_run0_eq : (box12133_12_gram151_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b0312130321021b332402130b19842b3b49343b1b23132404210b3989384b4939381408180314031814343b1b498b398b198938491848143)) = box12133_12_gram152_run0 := by decide +kernel

private theorem box12133_12_gram152_run : box12133_12_gram151_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b0312130321021b332402130b19842b3b49343b1b23132404210b3989384b4939381408180314031814343b1b498b398b198938491848143) = box12133_12_gram152_run0 :=
  box12133_12_gram152_run0_eq

def box12133_12_gram152 : Tree 12 := .close 32 0xb062603232b1b231b0312130321021b332402130b19842b3b49343b1b23132404210b3989384b4939381408180314031814343b1b498b398b198938491848143
private theorem box12133_12_gram152_checked : box12133_12_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram152_run (by decide +kernel)

private def box12133_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram151_right.bind (run row12133Orientation.signs 8 0x814343b14031b498b198918481434381))).map Grid.toRows)
private def box12133_12_gram153_run0 : Option (Grid 12) := box12133_12_gram153_run0Rows.map Grid.ofRows
private theorem box12133_12_gram153_run0_eq : (box12133_12_gram151_right.bind (run row12133Orientation.signs 8 0x814343b14031b498b198918481434381)) = box12133_12_gram153_run0 := by decide +kernel

private theorem box12133_12_gram153_run : box12133_12_gram151_right.bind (run row12133Orientation.signs 8 0x814343b14031b498b198918481434381) = box12133_12_gram153_run0 :=
  box12133_12_gram153_run0_eq

private def box12133_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram153_run0 0 0 1 8 (176191617759868) false).map Grid.toRows)
private def box12133_12_gram153_left : Option (Grid 12) := box12133_12_gram153_leftRows.map Grid.ofRows
private theorem box12133_12_gram153_left_eq : splitChild? row12133Orientation.signs box12133_12_gram153_run0 0 0 1 8 (176191617759868) false = box12133_12_gram153_left := by decide +kernel

private def box12133_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram153_run0 0 0 1 8 (176191617759868) true).map Grid.toRows)
private def box12133_12_gram153_right : Option (Grid 12) := box12133_12_gram153_rightRows.map Grid.ofRows
private theorem box12133_12_gram153_right_eq : splitChild? row12133Orientation.signs box12133_12_gram153_run0 0 0 1 8 (176191617759868) true = box12133_12_gram153_right := by decide +kernel

private def box12133_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram153_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b332402140213042b3324042b3b2313240421042a121303240421021303240421040312130b3843240421043b14031b198b384b084438140818031))).map Grid.toRows)
private def box12133_12_gram154_run0 : Option (Grid 12) := box12133_12_gram154_run0Rows.map Grid.ofRows
private theorem box12133_12_gram154_run0_eq : (box12133_12_gram153_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b332402140213042b3324042b3b2313240421042a121303240421021303240421040312130b3843240421043b14031b198b384b084438140818031)) = box12133_12_gram154_run0 := by decide +kernel

private def box12133_12_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram154_run0.bind (run row12133Orientation.signs 3 0xb0626032b231))).map Grid.toRows)
private def box12133_12_gram154_run32 : Option (Grid 12) := box12133_12_gram154_run32Rows.map Grid.ofRows
private theorem box12133_12_gram154_run32_eq : (box12133_12_gram154_run0.bind (run row12133Orientation.signs 3 0xb0626032b231)) = box12133_12_gram154_run32 := by decide +kernel

private theorem box12133_12_gram154_run : box12133_12_gram153_left.bind (run row12133Orientation.signs 35 0xb0626032b2312130321021b332402140213042b3324042b3b2313240421042a121303240421021303240421040312130b3843240421043b14031b198b384b084438140818031) = box12133_12_gram154_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb0626032b2312130321021b332402140213042b3324042b3b2313240421042a121303240421021303240421040312130b3843240421043b14031b198b384b084438140818031 box12133_12_gram154_run0_eq (box12133_12_gram154_run32_eq)

def box12133_12_gram154 : Tree 12 := .close 35 0xb0626032b2312130321021b332402140213042b3324042b3b2313240421042a121303240421021303240421040312130b3843240421043b14031b198b384b084438140818031
private theorem box12133_12_gram154_checked : box12133_12_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram154_run (by decide +kernel)

private def box12133_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram153_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b0434031324021304210b198b38442b34083814343b142a1b23180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031))).map Grid.toRows)
private def box12133_12_gram155_run0 : Option (Grid 12) := box12133_12_gram155_run0Rows.map Grid.ofRows
private theorem box12133_12_gram155_run0_eq : (box12133_12_gram153_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b0434031324021304210b198b38442b34083814343b142a1b23180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031)) = box12133_12_gram155_run0 := by decide +kernel

private def box12133_12_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram155_run0.bind (run row12133Orientation.signs 9 0xb0626032b2312130321021b3b04340313240))).map Grid.toRows)
private def box12133_12_gram155_run32 : Option (Grid 12) := box12133_12_gram155_run32Rows.map Grid.ofRows
private theorem box12133_12_gram155_run32_eq : (box12133_12_gram155_run0.bind (run row12133Orientation.signs 9 0xb0626032b2312130321021b3b04340313240)) = box12133_12_gram155_run32 := by decide +kernel

private theorem box12133_12_gram155_run : box12133_12_gram153_right.bind (run row12133Orientation.signs 41 0xb0626032b2312130321021b3b0434031324021304210b198b38442b34083814343b142a1b23180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031) = box12133_12_gram155_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb0626032b2312130321021b3b0434031324021304210b198b38442b34083814343b142a1b23180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031 box12133_12_gram155_run0_eq (box12133_12_gram155_run32_eq)

def box12133_12_gram155 : Tree 12 := .close 41 0xb0626032b2312130321021b3b0434031324021304210b198b38442b34083814343b142a1b23180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031
private theorem box12133_12_gram155_checked : box12133_12_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram153_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram155_run (by decide +kernel)

def box12133_12_gram153 : Tree 12 := .split 8 0x814343b14031b498b198918481434381 1 8 (176191617759868) box12133_12_gram154 box12133_12_gram155
private theorem box12133_12_gram153_checked : box12133_12_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram153_run box12133_12_gram153_left_eq box12133_12_gram153_right_eq box12133_12_gram154_checked box12133_12_gram155_checked

def box12133_12_gram151 : Tree 12 := .split 1 0x42a1 4 8 (50667480467066) box12133_12_gram152 box12133_12_gram153
private theorem box12133_12_gram151_checked : box12133_12_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram150_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram151_run box12133_12_gram151_left_eq box12133_12_gram151_right_eq box12133_12_gram152_checked box12133_12_gram153_checked

private theorem box12133_12_gram156_run : box12133_12_gram150_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram150_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram150_right

private def box12133_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram150_right 0 0 4 8 (50667480467066) false).map Grid.toRows)
private def box12133_12_gram156_left : Option (Grid 12) := box12133_12_gram156_leftRows.map Grid.ofRows
private theorem box12133_12_gram156_left_eq : splitChild? row12133Orientation.signs box12133_12_gram150_right 0 0 4 8 (50667480467066) false = box12133_12_gram156_left := by decide +kernel

private def box12133_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram150_right 0 0 4 8 (50667480467066) true).map Grid.toRows)
private def box12133_12_gram156_right : Option (Grid 12) := box12133_12_gram156_rightRows.map Grid.ofRows
private theorem box12133_12_gram156_right_eq : splitChild? row12133Orientation.signs box12133_12_gram150_right 0 0 4 8 (50667480467066) true = box12133_12_gram156_right := by decide +kernel

private def box12133_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram156_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b031b58051a951b8b398b198b0985098ba8551a4814343b1ba81938190814081a941a84190318031b58054b8b498b398b198b098938491849084814343814081))).map Grid.toRows)
private def box12133_12_gram157_run0 : Option (Grid 12) := box12133_12_gram157_run0Rows.map Grid.ofRows
private theorem box12133_12_gram157_run0_eq : (box12133_12_gram156_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b031b58051a951b8b398b198b0985098ba8551a4814343b1ba81938190814081a941a84190318031b58054b8b498b398b198b098938491849084814343814081)) = box12133_12_gram157_run0 := by decide +kernel

private def box12133_12_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram157_run0.bind (run row12133Orientation.signs 7 0xb052b5a1b2a150a1ba51ba41a041))).map Grid.toRows)
private def box12133_12_gram157_run32 : Option (Grid 12) := box12133_12_gram157_run32Rows.map Grid.ofRows
private theorem box12133_12_gram157_run32_eq : (box12133_12_gram157_run0.bind (run row12133Orientation.signs 7 0xb052b5a1b2a150a1ba51ba41a041)) = box12133_12_gram157_run32 := by decide +kernel

private theorem box12133_12_gram157_run : box12133_12_gram156_left.bind (run row12133Orientation.signs 39 0xb052b5a1b2a150a1ba51ba41a041b031b58051a951b8b398b198b0985098ba8551a4814343b1ba81938190814081a941a84190318031b58054b8b498b398b198b098938491849084814343814081) = box12133_12_gram157_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb052b5a1b2a150a1ba51ba41a041b031b58051a951b8b398b198b0985098ba8551a4814343b1ba81938190814081a941a84190318031b58054b8b498b398b198b098938491849084814343814081 box12133_12_gram157_run0_eq (box12133_12_gram157_run32_eq)

def box12133_12_gram157 : Tree 12 := .close 39 0xb052b5a1b2a150a1ba51ba41a041b031b58051a951b8b398b198b0985098ba8551a4814343b1ba81938190814081a941a84190318031b58054b8b498b398b198b098938491849084814343814081
private theorem box12133_12_gram157_checked : box12133_12_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram157_run (by decide +kernel)

private def box12133_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram156_right.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a154b8b581b19851a4b38490845183814354b853984031b5809384b04343b1408180314031b198ba85b384814343b1a841b198ba94b384b18481434381a941b498))).map Grid.toRows)
private def box12133_12_gram158_run0 : Option (Grid 12) := box12133_12_gram158_run0Rows.map Grid.ofRows
private theorem box12133_12_gram158_run0_eq : (box12133_12_gram156_right.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a154b8b581b19851a4b38490845183814354b853984031b5809384b04343b1408180314031b198ba85b384814343b1a841b198ba94b384b18481434381a941b498)) = box12133_12_gram158_run0 := by decide +kernel

private def box12133_12_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram158_run0.bind (run row12133Orientation.signs 14 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a1))).map Grid.toRows)
private def box12133_12_gram158_run32 : Option (Grid 12) := box12133_12_gram158_run32Rows.map Grid.ofRows
private theorem box12133_12_gram158_run32_eq : (box12133_12_gram158_run0.bind (run row12133Orientation.signs 14 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a1)) = box12133_12_gram158_run32 := by decide +kernel

private theorem box12133_12_gram158_run : box12133_12_gram156_right.bind (run row12133Orientation.signs 46 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a154b8b581b19851a4b38490845183814354b853984031b5809384b04343b1408180314031b198ba85b384814343b1a841b198ba94b384b18481434381a941b498) = box12133_12_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a154b8b581b19851a4b38490845183814354b853984031b5809384b04343b1408180314031b198ba85b384814343b1a841b198ba94b384b18481434381a941b498 box12133_12_gram158_run0_eq (box12133_12_gram158_run32_eq)

def box12133_12_gram158 : Tree 12 := .close 46 0xb052b2a1b5815081ba51a251ba41b541b1985098918551a4b04354a154b8b581b19851a4b38490845183814354b853984031b5809384b04343b1408180314031b198ba85b384814343b1a841b198ba94b384b18481434381a941b498
private theorem box12133_12_gram158_checked : box12133_12_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram158_run (by decide +kernel)

def box12133_12_gram156 : Tree 12 := .split 0 0x0 4 8 (50667480467066) box12133_12_gram157 box12133_12_gram158
private theorem box12133_12_gram156_checked : box12133_12_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram156_run box12133_12_gram156_left_eq box12133_12_gram156_right_eq box12133_12_gram157_checked box12133_12_gram158_checked

def box12133_12_gram150 : Tree 12 := .split 16 0x4031b580814343819081b03190318031b1989384814393814381918481434381 1 10 (49338460039980) box12133_12_gram151 box12133_12_gram156
theorem box12133_12_gram150_checked : box12133_12_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram149_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram150_run box12133_12_gram150_left_eq box12133_12_gram150_right_eq box12133_12_gram151_checked box12133_12_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
