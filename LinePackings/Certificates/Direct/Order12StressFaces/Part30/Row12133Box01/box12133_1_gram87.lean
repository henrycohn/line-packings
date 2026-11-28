module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram57_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_1_gram87_run0 : Option (Grid 12) := box12133_1_gram87_run0Rows.map Grid.ofRows
private theorem box12133_1_gram87_run0_eq : (box12133_1_gram57_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_1_gram87_run0 := by decide +kernel

private theorem box12133_1_gram87_run : box12133_1_gram57_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_1_gram87_run0 :=
  box12133_1_gram87_run0_eq

private def box12133_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram87_run0 0 0 4 8 (58986262868299) false).map Grid.toRows)
private def box12133_1_gram87_left : Option (Grid 12) := box12133_1_gram87_leftRows.map Grid.ofRows
private theorem box12133_1_gram87_left_eq : splitChild? row12133Orientation.signs box12133_1_gram87_run0 0 0 4 8 (58986262868299) false = box12133_1_gram87_left := by decide +kernel

private def box12133_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram87_run0 0 0 4 8 (58986262868299) true).map Grid.toRows)
private def box12133_1_gram87_right : Option (Grid 12) := box12133_1_gram87_rightRows.map Grid.ofRows
private theorem box12133_1_gram87_right_eq : splitChild? row12133Orientation.signs box12133_1_gram87_run0 0 0 4 8 (58986262868299) true = box12133_1_gram87_right := by decide +kernel

private def box12133_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram87_left.bind (run row12133Orientation.signs 19 0xb580b03180315398b198b384438181439381438181434381b18481434381b498918481434381))).map Grid.toRows)
private def box12133_1_gram88_run0 : Option (Grid 12) := box12133_1_gram88_run0Rows.map Grid.ofRows
private theorem box12133_1_gram88_run0_eq : (box12133_1_gram87_left.bind (run row12133Orientation.signs 19 0xb580b03180315398b198b384438181439381438181434381b18481434381b498918481434381)) = box12133_1_gram88_run0 := by decide +kernel

private theorem box12133_1_gram88_run : box12133_1_gram87_left.bind (run row12133Orientation.signs 19 0xb580b03180315398b198b384438181439381438181434381b18481434381b498918481434381) = box12133_1_gram88_run0 :=
  box12133_1_gram88_run0_eq

private def box12133_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram88_left : Option (Grid 12) := box12133_1_gram88_leftRows.map Grid.ofRows
private theorem box12133_1_gram88_left_eq : splitChild? row12133Orientation.signs box12133_1_gram88_run0 0 0 1 10 (38411486819982) false = box12133_1_gram88_left := by decide +kernel

private def box12133_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram88_right : Option (Grid 12) := box12133_1_gram88_rightRows.map Grid.ofRows
private theorem box12133_1_gram88_right_eq : splitChild? row12133Orientation.signs box12133_1_gram88_run0 0 0 1 10 (38411486819982) true = box12133_1_gram88_right := by decide +kernel

private theorem box12133_1_gram89_run : box12133_1_gram88_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram88_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram88_left

private def box12133_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_left 0 0 4 8 (41659747778548) false).map Grid.toRows)
private def box12133_1_gram89_left : Option (Grid 12) := box12133_1_gram89_leftRows.map Grid.ofRows
private theorem box12133_1_gram89_left_eq : splitChild? row12133Orientation.signs box12133_1_gram88_left 0 0 4 8 (41659747778548) false = box12133_1_gram89_left := by decide +kernel

private def box12133_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_left 0 0 4 8 (41659747778548) true).map Grid.toRows)
private def box12133_1_gram89_right : Option (Grid 12) := box12133_1_gram89_rightRows.map Grid.ofRows
private theorem box12133_1_gram89_right_eq : splitChild? row12133Orientation.signs box12133_1_gram88_left 0 0 4 8 (41659747778548) true = box12133_1_gram89_right := by decide +kernel

private def box12133_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram89_left.bind (run row12133Orientation.signs 32 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51b731b231b031803154b851b85398b198a6b7ba85b384b49351838143b7a1b5a193814381ba71ba41b73151b8b498b398b198ba8493849184518381434381a841))).map Grid.toRows)
private def box12133_1_gram90_run0 : Option (Grid 12) := box12133_1_gram90_run0Rows.map Grid.ofRows
private theorem box12133_1_gram90_run0_eq : (box12133_1_gram89_left.bind (run row12133Orientation.signs 32 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51b731b231b031803154b851b85398b198a6b7ba85b384b49351838143b7a1b5a193814381ba71ba41b73151b8b498b398b198ba8493849184518381434381a841)) = box12133_1_gram90_run0 := by decide +kernel

private def box12133_1_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram90_run0.bind (run row12133Orientation.signs 23 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51))).map Grid.toRows)
private def box12133_1_gram90_run32 : Option (Grid 12) := box12133_1_gram90_run32Rows.map Grid.ofRows
private theorem box12133_1_gram90_run32_eq : (box12133_1_gram90_run0.bind (run row12133Orientation.signs 23 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51)) = box12133_1_gram90_run32 := by decide +kernel

private theorem box12133_1_gram90_run : box12133_1_gram89_left.bind (run row12133Orientation.signs 55 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51b731b231b031803154b851b85398b198a6b7ba85b384b49351838143b7a1b5a193814381ba71ba41b73151b8b498b398b198ba8493849184518381434381a841) = box12133_1_gram90_run32 :=
  run_from_eq row12133Orientation.signs 32 23 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51b731b231b031803154b851b85398b198a6b7ba85b384b49351838143b7a1b5a193814381ba71ba41b73151b8b498b398b198ba8493849184518381434381a841 box12133_1_gram90_run0_eq (box12133_1_gram90_run32_eq)

def box12133_1_gram90 : Tree 12 := .close 55 0x90b8b07670b36072b7a1ba519041b03180314031b19872b6b7a651a4b38470b35183814343b1b7a14081ba71ba51b731b231b031803154b851b85398b198a6b7ba85b384b49351838143b7a1b5a193814381ba71ba41b73151b8b498b398b198ba8493849184518381434381a841
private theorem box12133_1_gram90_checked : box12133_1_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram90_run (by decide +kernel)

private def box12133_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram89_right.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b33210214042b3b24342a5b384403154b8b580b04343b14031b384b18443b14081b498b384b184))).map Grid.toRows)
private def box12133_1_gram91_run0 : Option (Grid 12) := box12133_1_gram91_run0Rows.map Grid.ofRows
private theorem box12133_1_gram91_run0_eq : (box12133_1_gram89_right.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b33210214042b3b24342a5b384403154b8b580b04343b14031b384b18443b14081b498b384b184)) = box12133_1_gram91_run0 := by decide +kernel

private theorem box12133_1_gram91_run : box12133_1_gram89_right.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b33210214042b3b24342a5b384403154b8b580b04343b14031b384b18443b14081b498b384b184) = box12133_1_gram91_run0 :=
  box12133_1_gram91_run0_eq

def box12133_1_gram91 : Tree 12 := .close 27 0xb0626032b2312130321021b3214042b33210214042b3b24342a5b384403154b8b580b04343b14031b384b18443b14081b498b384b184
private theorem box12133_1_gram91_checked : box12133_1_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram91_run (by decide +kernel)

def box12133_1_gram89 : Tree 12 := .split 0 0x0 4 8 (41659747778548) box12133_1_gram90 box12133_1_gram91
private theorem box12133_1_gram89_checked : box12133_1_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram89_run box12133_1_gram89_left_eq box12133_1_gram89_right_eq box12133_1_gram90_checked box12133_1_gram91_checked

private theorem box12133_1_gram92_run : box12133_1_gram88_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram88_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram88_right

private def box12133_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_right 0 0 4 8 (41659747778548) false).map Grid.toRows)
private def box12133_1_gram92_left : Option (Grid 12) := box12133_1_gram92_leftRows.map Grid.ofRows
private theorem box12133_1_gram92_left_eq : splitChild? row12133Orientation.signs box12133_1_gram88_right 0 0 4 8 (41659747778548) false = box12133_1_gram92_left := by decide +kernel

private def box12133_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram88_right 0 0 4 8 (41659747778548) true).map Grid.toRows)
private def box12133_1_gram92_right : Option (Grid 12) := box12133_1_gram92_rightRows.map Grid.ofRows
private theorem box12133_1_gram92_right_eq : splitChild? row12133Orientation.signs box12133_1_gram88_right 0 0 4 8 (41659747778548) true = box12133_1_gram92_right := by decide +kernel

private def box12133_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram92_left.bind (run row12133Orientation.signs 19 0xb052b2a1b5815081a25151a951b8b198b0985098ba8551a48143a941a841903154b893849184))).map Grid.toRows)
private def box12133_1_gram93_run0 : Option (Grid 12) := box12133_1_gram93_run0Rows.map Grid.ofRows
private theorem box12133_1_gram93_run0_eq : (box12133_1_gram92_left.bind (run row12133Orientation.signs 19 0xb052b2a1b5815081a25151a951b8b198b0985098ba8551a48143a941a841903154b893849184)) = box12133_1_gram93_run0 := by decide +kernel

private theorem box12133_1_gram93_run : box12133_1_gram92_left.bind (run row12133Orientation.signs 19 0xb052b2a1b5815081a25151a951b8b198b0985098ba8551a48143a941a841903154b893849184) = box12133_1_gram93_run0 :=
  box12133_1_gram93_run0_eq

def box12133_1_gram93 : Tree 12 := .close 19 0xb052b2a1b5815081a25151a951b8b198b0985098ba8551a48143a941a841903154b893849184
private theorem box12133_1_gram93_checked : box12133_1_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram93_run (by decide +kernel)

private def box12133_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram92_right.bind (run row12133Orientation.signs 32 0xa2b1ba51ba212130321021bab198ba855183814343b1b5a1b2a1a251ba4151a95398ba8551a4ba94b3849384b184518343b1a94154b8b4985398b384938491844381a841))).map Grid.toRows)
private def box12133_1_gram94_run0 : Option (Grid 12) := box12133_1_gram94_run0Rows.map Grid.ofRows
private theorem box12133_1_gram94_run0_eq : (box12133_1_gram92_right.bind (run row12133Orientation.signs 32 0xa2b1ba51ba212130321021bab198ba855183814343b1b5a1b2a1a251ba4151a95398ba8551a4ba94b3849384b184518343b1a94154b8b4985398b384938491844381a841)) = box12133_1_gram94_run0 := by decide +kernel

private def box12133_1_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram94_run0.bind (run row12133Orientation.signs 2 0xa2b1ba51))).map Grid.toRows)
private def box12133_1_gram94_run32 : Option (Grid 12) := box12133_1_gram94_run32Rows.map Grid.ofRows
private theorem box12133_1_gram94_run32_eq : (box12133_1_gram94_run0.bind (run row12133Orientation.signs 2 0xa2b1ba51)) = box12133_1_gram94_run32 := by decide +kernel

private theorem box12133_1_gram94_run : box12133_1_gram92_right.bind (run row12133Orientation.signs 34 0xa2b1ba51ba212130321021bab198ba855183814343b1b5a1b2a1a251ba4151a95398ba8551a4ba94b3849384b184518343b1a94154b8b4985398b384938491844381a841) = box12133_1_gram94_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xa2b1ba51ba212130321021bab198ba855183814343b1b5a1b2a1a251ba4151a95398ba8551a4ba94b3849384b184518343b1a94154b8b4985398b384938491844381a841 box12133_1_gram94_run0_eq (box12133_1_gram94_run32_eq)

def box12133_1_gram94 : Tree 12 := .close 34 0xa2b1ba51ba212130321021bab198ba855183814343b1b5a1b2a1a251ba4151a95398ba8551a4ba94b3849384b184518343b1a94154b8b4985398b384938491844381a841
private theorem box12133_1_gram94_checked : box12133_1_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram92_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram94_run (by decide +kernel)

def box12133_1_gram92 : Tree 12 := .split 0 0x0 4 8 (41659747778548) box12133_1_gram93 box12133_1_gram94
private theorem box12133_1_gram92_checked : box12133_1_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram92_run box12133_1_gram92_left_eq box12133_1_gram92_right_eq box12133_1_gram93_checked box12133_1_gram94_checked

def box12133_1_gram88 : Tree 12 := .split 19 0xb580b03180315398b198b384438181439381438181434381b18481434381b498918481434381 1 10 (38411486819982) box12133_1_gram89 box12133_1_gram92
private theorem box12133_1_gram88_checked : box12133_1_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram87_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram88_run box12133_1_gram88_left_eq box12133_1_gram88_right_eq box12133_1_gram89_checked box12133_1_gram92_checked

private def box12133_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram87_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_1_gram95_run0 : Option (Grid 12) := box12133_1_gram95_run0Rows.map Grid.ofRows
private theorem box12133_1_gram95_run0_eq : (box12133_1_gram87_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_1_gram95_run0 := by decide +kernel

private theorem box12133_1_gram95_run : box12133_1_gram87_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_1_gram95_run0 :=
  box12133_1_gram95_run0_eq

private def box12133_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram95_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram95_left : Option (Grid 12) := box12133_1_gram95_leftRows.map Grid.ofRows
private theorem box12133_1_gram95_left_eq : splitChild? row12133Orientation.signs box12133_1_gram95_run0 0 0 1 10 (38411486819982) false = box12133_1_gram95_left := by decide +kernel

private def box12133_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram95_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram95_right : Option (Grid 12) := box12133_1_gram95_rightRows.map Grid.ofRows
private theorem box12133_1_gram95_right_eq : splitChild? row12133Orientation.signs box12133_1_gram95_run0 0 0 1 10 (38411486819982) true = box12133_1_gram95_right := by decide +kernel

private def box12133_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram95_left.bind (run row12133Orientation.signs 2 0x97b442a1))).map Grid.toRows)
private def box12133_1_gram96_run0 : Option (Grid 12) := box12133_1_gram96_run0Rows.map Grid.ofRows
private theorem box12133_1_gram96_run0_eq : (box12133_1_gram95_left.bind (run row12133Orientation.signs 2 0x97b442a1)) = box12133_1_gram96_run0 := by decide +kernel

private theorem box12133_1_gram96_run : box12133_1_gram95_left.bind (run row12133Orientation.signs 2 0x97b442a1) = box12133_1_gram96_run0 :=
  box12133_1_gram96_run0_eq

private def box12133_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram96_run0 0 0 1 8 (181396356926838) false).map Grid.toRows)
private def box12133_1_gram96_left : Option (Grid 12) := box12133_1_gram96_leftRows.map Grid.ofRows
private theorem box12133_1_gram96_left_eq : splitChild? row12133Orientation.signs box12133_1_gram96_run0 0 0 1 8 (181396356926838) false = box12133_1_gram96_left := by decide +kernel

private def box12133_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram96_run0 0 0 1 8 (181396356926838) true).map Grid.toRows)
private def box12133_1_gram96_right : Option (Grid 12) := box12133_1_gram96_rightRows.map Grid.ofRows
private theorem box12133_1_gram96_right_eq : splitChild? row12133Orientation.signs box12133_1_gram96_run0 0 0 1 8 (181396356926838) true = box12133_1_gram96_right := by decide +kernel

private def box12133_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram96_left.bind (run row12133Orientation.signs 14 0x64a774818795975175a15183b580539893849184b084438140818031))).map Grid.toRows)
private def box12133_1_gram97_run0 : Option (Grid 12) := box12133_1_gram97_run0Rows.map Grid.ofRows
private theorem box12133_1_gram97_run0_eq : (box12133_1_gram96_left.bind (run row12133Orientation.signs 14 0x64a774818795975175a15183b580539893849184b084438140818031)) = box12133_1_gram97_run0 := by decide +kernel

private theorem box12133_1_gram97_run : box12133_1_gram96_left.bind (run row12133Orientation.signs 14 0x64a774818795975175a15183b580539893849184b084438140818031) = box12133_1_gram97_run0 :=
  box12133_1_gram97_run0_eq

private def box12133_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram97_run0 0 0 4 8 (76312777958049) false).map Grid.toRows)
private def box12133_1_gram97_left : Option (Grid 12) := box12133_1_gram97_leftRows.map Grid.ofRows
private theorem box12133_1_gram97_left_eq : splitChild? row12133Orientation.signs box12133_1_gram97_run0 0 0 4 8 (76312777958049) false = box12133_1_gram97_left := by decide +kernel

private def box12133_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram97_run0 0 0 4 8 (76312777958049) true).map Grid.toRows)
private def box12133_1_gram97_right : Option (Grid 12) := box12133_1_gram97_rightRows.map Grid.ofRows
private theorem box12133_1_gram97_right_eq : splitChild? row12133Orientation.signs box12133_1_gram97_run0 0 0 4 8 (76312777958049) true = box12133_1_gram97_right := by decide +kernel

private def box12133_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram97_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b271403172b660b3b243b04343b1b7a1ba51b7314031ba8563b4b384b184518343b1b5a1ba71b73164b9b4985398b198ba85ba84b3849384b1849184a871a841))).map Grid.toRows)
private def box12133_1_gram98_run0 : Option (Grid 12) := box12133_1_gram98_run0Rows.map Grid.ofRows
private theorem box12133_1_gram98_run0_eq : (box12133_1_gram97_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b271403172b660b3b243b04343b1b7a1ba51b7314031ba8563b4b384b184518343b1b5a1ba71b73164b9b4985398b198ba85ba84b3849384b1849184a871a841)) = box12133_1_gram98_run0 := by decide +kernel

private def box12133_1_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram98_run0.bind (run row12133Orientation.signs 3 0x80b440b3b062))).map Grid.toRows)
private def box12133_1_gram98_run32 : Option (Grid 12) := box12133_1_gram98_run32Rows.map Grid.ofRows
private theorem box12133_1_gram98_run32_eq : (box12133_1_gram98_run0.bind (run row12133Orientation.signs 3 0x80b440b3b062)) = box12133_1_gram98_run32 := by decide +kernel

private theorem box12133_1_gram98_run : box12133_1_gram97_left.bind (run row12133Orientation.signs 35 0x80b440b3b062b271403172b660b3b243b04343b1b7a1ba51b7314031ba8563b4b384b184518343b1b5a1ba71b73164b9b4985398b198ba85ba84b3849384b1849184a871a841) = box12133_1_gram98_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x80b440b3b062b271403172b660b3b243b04343b1b7a1ba51b7314031ba8563b4b384b184518343b1b5a1ba71b73164b9b4985398b198ba85ba84b3849384b1849184a871a841 box12133_1_gram98_run0_eq (box12133_1_gram98_run32_eq)

def box12133_1_gram98 : Tree 12 := .close 35 0x80b440b3b062b271403172b660b3b243b04343b1b7a1ba51b7314031ba8563b4b384b184518343b1b5a1ba71b73164b9b4985398b198ba85ba84b3849384b1849184a871a841
private theorem box12133_1_gram98_checked : box12133_1_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram98_run (by decide +kernel)

private def box12133_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram97_right.bind (run row12133Orientation.signs 27 0xb13232b1b2a1ba71ba51a2512130321021b7518772b6b7a68795b38443b1b2a1ba71b7519751ba41b731b498b1985198ba84b3849184))).map Grid.toRows)
private def box12133_1_gram99_run0 : Option (Grid 12) := box12133_1_gram99_run0Rows.map Grid.ofRows
private theorem box12133_1_gram99_run0_eq : (box12133_1_gram97_right.bind (run row12133Orientation.signs 27 0xb13232b1b2a1ba71ba51a2512130321021b7518772b6b7a68795b38443b1b2a1ba71b7519751ba41b731b498b1985198ba84b3849184)) = box12133_1_gram99_run0 := by decide +kernel

private theorem box12133_1_gram99_run : box12133_1_gram97_right.bind (run row12133Orientation.signs 27 0xb13232b1b2a1ba71ba51a2512130321021b7518772b6b7a68795b38443b1b2a1ba71b7519751ba41b731b498b1985198ba84b3849184) = box12133_1_gram99_run0 :=
  box12133_1_gram99_run0_eq

def box12133_1_gram99 : Tree 12 := .close 27 0xb13232b1b2a1ba71ba51a2512130321021b7518772b6b7a68795b38443b1b2a1ba71b7519751ba41b731b498b1985198ba84b3849184
private theorem box12133_1_gram99_checked : box12133_1_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram99_run (by decide +kernel)

def box12133_1_gram97 : Tree 12 := .split 14 0x64a774818795975175a15183b580539893849184b084438140818031 4 8 (76312777958049) box12133_1_gram98 box12133_1_gram99
private theorem box12133_1_gram97_checked : box12133_1_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram97_run box12133_1_gram97_left_eq box12133_1_gram97_right_eq box12133_1_gram98_checked box12133_1_gram99_checked

private def box12133_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram96_right.bind (run row12133Orientation.signs 10 0x43b14031b38443b1b198b3849184408343818031))).map Grid.toRows)
private def box12133_1_gram100_run0 : Option (Grid 12) := box12133_1_gram100_run0Rows.map Grid.ofRows
private theorem box12133_1_gram100_run0_eq : (box12133_1_gram96_right.bind (run row12133Orientation.signs 10 0x43b14031b38443b1b198b3849184408343818031)) = box12133_1_gram100_run0 := by decide +kernel

private theorem box12133_1_gram100_run : box12133_1_gram96_right.bind (run row12133Orientation.signs 10 0x43b14031b38443b1b198b3849184408343818031) = box12133_1_gram100_run0 :=
  box12133_1_gram100_run0_eq

private def box12133_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram100_run0 0 0 4 8 (76312777958049) false).map Grid.toRows)
private def box12133_1_gram100_left : Option (Grid 12) := box12133_1_gram100_leftRows.map Grid.ofRows
private theorem box12133_1_gram100_left_eq : splitChild? row12133Orientation.signs box12133_1_gram100_run0 0 0 4 8 (76312777958049) false = box12133_1_gram100_left := by decide +kernel

private def box12133_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram100_run0 0 0 4 8 (76312777958049) true).map Grid.toRows)
private def box12133_1_gram100_right : Option (Grid 12) := box12133_1_gram100_rightRows.map Grid.ofRows
private theorem box12133_1_gram100_right_eq : splitChild? row12133Orientation.signs box12133_1_gram100_run0 0 0 4 8 (76312777958049) true = box12133_1_gram100_right := by decide +kernel

private def box12133_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram100_left.bind (run row12133Orientation.signs 32 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130421054b8b198ba8542b360b351839143b043b7314031b580324021305398b198b384938440838143b04343b180313240b498b198ba84b384918440838143a841))).map Grid.toRows)
private def box12133_1_gram101_run0 : Option (Grid 12) := box12133_1_gram101_run0Rows.map Grid.ofRows
private theorem box12133_1_gram101_run0_eq : (box12133_1_gram100_left.bind (run row12133Orientation.signs 32 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130421054b8b198ba8542b360b351839143b043b7314031b580324021305398b198b384938440838143b04343b180313240b498b198ba84b384918440838143a841)) = box12133_1_gram101_run0 := by decide +kernel

private def box12133_1_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram101_run0.bind (run row12133Orientation.signs 24 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130))).map Grid.toRows)
private def box12133_1_gram101_run32 : Option (Grid 12) := box12133_1_gram101_run32Rows.map Grid.ofRows
private theorem box12133_1_gram101_run32_eq : (box12133_1_gram101_run0.bind (run row12133Orientation.signs 24 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130)) = box12133_1_gram101_run32 := by decide +kernel

private theorem box12133_1_gram101_run : box12133_1_gram100_left.bind (run row12133Orientation.signs 56 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130421054b8b198ba8542b360b351839143b043b7314031b580324021305398b198b384938440838143b04343b180313240b498b198ba84b384918440838143a841) = box12133_1_gram101_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130421054b8b198ba8542b360b351839143b043b7314031b580324021305398b198b384938440838143b04343b180313240b498b198ba84b384918440838143a841 box12133_1_gram101_run0_eq (box12133_1_gram101_run32_eq)

def box12133_1_gram101 : Tree 12 := .close 56 0x8752873287b132b175a172a1a25182317521824021402130321072b651a442b321b340b3b062b7a1ba51b23132402130421054b8b198ba8542b360b351839143b043b7314031b580324021305398b198b384938440838143b04343b180313240b498b198ba84b384918440838143a841
private theorem box12133_1_gram101_checked : box12133_1_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram101_run (by decide +kernel)

private def box12133_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram100_right.bind (run row12133Orientation.signs 32 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a8719580928074305398509887959384908470b3b593b04343b1b751975190314031b384518343b175a15398ba84b3849384b184518343b164b9b4985398b198b38493849184a841))).map Grid.toRows)
private def box12133_1_gram102_run0 : Option (Grid 12) := box12133_1_gram102_run0Rows.map Grid.ofRows
private theorem box12133_1_gram102_run0_eq : (box12133_1_gram100_right.bind (run row12133Orientation.signs 32 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a8719580928074305398509887959384908470b3b593b04343b1b751975190314031b384518343b175a15398ba84b3849384b184518343b164b9b4985398b198b38493849184a841)) = box12133_1_gram102_run0 := by decide +kernel

private def box12133_1_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram102_run0.bind (run row12133Orientation.signs 20 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a871958092807430))).map Grid.toRows)
private def box12133_1_gram102_run32 : Option (Grid 12) := box12133_1_gram102_run32Rows.map Grid.ofRows
private theorem box12133_1_gram102_run32_eq : (box12133_1_gram102_run0.bind (run row12133Orientation.signs 20 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a871958092807430)) = box12133_1_gram102_run32 := by decide +kernel

private theorem box12133_1_gram102_run : box12133_1_gram100_right.bind (run row12133Orientation.signs 52 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a8719580928074305398509887959384908470b3b593b04343b1b751975190314031b384518343b175a15398ba84b3849384b184518343b164b9b4985398b198b38493849184a841) = box12133_1_gram102_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a8719580928074305398509887959384908470b3b593b04343b1b751975190314031b384518343b175a15398ba84b3849384b184518343b164b9b4985398b198b38493849184a841 box12133_1_gram102_run0_eq (box12133_1_gram102_run32_eq)

def box12133_1_gram102 : Tree 12 := .close 52 0x80b440b3b0626073b243421063b470b3b7a1ba512130b59864a73295ba855183a8719580928074305398509887959384908470b3b593b04343b1b751975190314031b384518343b175a15398ba84b3849384b184518343b164b9b4985398b198b38493849184a841
private theorem box12133_1_gram102_checked : box12133_1_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram102_run (by decide +kernel)

def box12133_1_gram100 : Tree 12 := .split 10 0x43b14031b38443b1b198b3849184408343818031 4 8 (76312777958049) box12133_1_gram101 box12133_1_gram102
private theorem box12133_1_gram100_checked : box12133_1_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram100_run box12133_1_gram100_left_eq box12133_1_gram100_right_eq box12133_1_gram101_checked box12133_1_gram102_checked

def box12133_1_gram96 : Tree 12 := .split 2 0x97b442a1 1 8 (181396356926838) box12133_1_gram97 box12133_1_gram100
private theorem box12133_1_gram96_checked : box12133_1_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram96_run box12133_1_gram96_left_eq box12133_1_gram96_right_eq box12133_1_gram97_checked box12133_1_gram100_checked

private theorem box12133_1_gram103_run : box12133_1_gram95_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram95_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram95_right

private def box12133_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram95_right 0 0 1 8 (181396356926838) false).map Grid.toRows)
private def box12133_1_gram103_left : Option (Grid 12) := box12133_1_gram103_leftRows.map Grid.ofRows
private theorem box12133_1_gram103_left_eq : splitChild? row12133Orientation.signs box12133_1_gram95_right 0 0 1 8 (181396356926838) false = box12133_1_gram103_left := by decide +kernel

private def box12133_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram95_right 0 0 1 8 (181396356926838) true).map Grid.toRows)
private def box12133_1_gram103_right : Option (Grid 12) := box12133_1_gram103_rightRows.map Grid.ofRows
private theorem box12133_1_gram103_right_eq : splitChild? row12133Orientation.signs box12133_1_gram95_right 0 0 1 8 (181396356926838) true = box12133_1_gram103_right := by decide +kernel

private def box12133_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram103_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_1_gram104_run0 : Option (Grid 12) := box12133_1_gram104_run0Rows.map Grid.ofRows
private theorem box12133_1_gram104_run0_eq : (box12133_1_gram103_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_1_gram104_run0 := by decide +kernel

private theorem box12133_1_gram104_run : box12133_1_gram103_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_1_gram104_run0 :=
  box12133_1_gram104_run0_eq

private def box12133_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram104_run0 0 0 4 8 (76312777958049) false).map Grid.toRows)
private def box12133_1_gram104_left : Option (Grid 12) := box12133_1_gram104_leftRows.map Grid.ofRows
private theorem box12133_1_gram104_left_eq : splitChild? row12133Orientation.signs box12133_1_gram104_run0 0 0 4 8 (76312777958049) false = box12133_1_gram104_left := by decide +kernel

private def box12133_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram104_run0 0 0 4 8 (76312777958049) true).map Grid.toRows)
private def box12133_1_gram104_right : Option (Grid 12) := box12133_1_gram104_rightRows.map Grid.ofRows
private theorem box12133_1_gram104_right_eq : splitChild? row12133Orientation.signs box12133_1_gram104_run0 0 0 4 8 (76312777958049) true = box12133_1_gram104_right := by decide +kernel

private def box12133_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram104_left.bind (run row12133Orientation.signs 29 0xb3212130321021b772b6b7a6b7a1b2a1ba51a251a6b751a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841))).map Grid.toRows)
private def box12133_1_gram105_run0 : Option (Grid 12) := box12133_1_gram105_run0Rows.map Grid.ofRows
private theorem box12133_1_gram105_run0_eq : (box12133_1_gram104_left.bind (run row12133Orientation.signs 29 0xb3212130321021b772b6b7a6b7a1b2a1ba51a251a6b751a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841)) = box12133_1_gram105_run0 := by decide +kernel

private theorem box12133_1_gram105_run : box12133_1_gram104_left.bind (run row12133Orientation.signs 29 0xb3212130321021b772b6b7a6b7a1b2a1ba51a251a6b751a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841) = box12133_1_gram105_run0 :=
  box12133_1_gram105_run0_eq

def box12133_1_gram105 : Tree 12 := .close 29 0xb3212130321021b772b6b7a6b7a1b2a1ba51a251a6b751a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841
private theorem box12133_1_gram105_checked : box12133_1_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram104_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram105_run (by decide +kernel)

private def box12133_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram104_right.bind (run row12133Orientation.signs 18 0xb13232b1b2312130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_1_gram106_run0 : Option (Grid 12) := box12133_1_gram106_run0Rows.map Grid.ofRows
private theorem box12133_1_gram106_run0_eq : (box12133_1_gram104_right.bind (run row12133Orientation.signs 18 0xb13232b1b2312130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841)) = box12133_1_gram106_run0 := by decide +kernel

private theorem box12133_1_gram106_run : box12133_1_gram104_right.bind (run row12133Orientation.signs 18 0xb13232b1b2312130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841) = box12133_1_gram106_run0 :=
  box12133_1_gram106_run0_eq

def box12133_1_gram106 : Tree 12 := .close 18 0xb13232b1b2312130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_1_gram106_checked : box12133_1_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram104_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram106_run (by decide +kernel)

def box12133_1_gram104 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (76312777958049) box12133_1_gram105 box12133_1_gram106
private theorem box12133_1_gram104_checked : box12133_1_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram103_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram104_run box12133_1_gram104_left_eq box12133_1_gram104_right_eq box12133_1_gram105_checked box12133_1_gram106_checked

private def box12133_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8b580b04343b14031b38443b190414031b198b3849184438140818031))).map Grid.toRows)
private def box12133_1_gram107_run0 : Option (Grid 12) := box12133_1_gram107_run0Rows.map Grid.ofRows
private theorem box12133_1_gram107_run0_eq : (box12133_1_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8b580b04343b14031b38443b190414031b198b3849184438140818031)) = box12133_1_gram107_run0 := by decide +kernel

private theorem box12133_1_gram107_run : box12133_1_gram103_right.bind (run row12133Orientation.signs 16 0x51a454b8b580b04343b14031b38443b190414031b198b3849184438140818031) = box12133_1_gram107_run0 :=
  box12133_1_gram107_run0_eq

private def box12133_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram107_run0 0 0 4 8 (76312777958049) false).map Grid.toRows)
private def box12133_1_gram107_left : Option (Grid 12) := box12133_1_gram107_leftRows.map Grid.ofRows
private theorem box12133_1_gram107_left_eq : splitChild? row12133Orientation.signs box12133_1_gram107_run0 0 0 4 8 (76312777958049) false = box12133_1_gram107_left := by decide +kernel

private def box12133_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram107_run0 0 0 4 8 (76312777958049) true).map Grid.toRows)
private def box12133_1_gram107_right : Option (Grid 12) := box12133_1_gram107_rightRows.map Grid.ofRows
private theorem box12133_1_gram107_right_eq : splitChild? row12133Orientation.signs box12133_1_gram107_run0 0 0 4 8 (76312777958049) true = box12133_1_gram107_right := by decide +kernel

private def box12133_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram107_left.bind (run row12133Orientation.signs 14 0xb1a5ba8551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841))).map Grid.toRows)
private def box12133_1_gram108_run0 : Option (Grid 12) := box12133_1_gram108_run0Rows.map Grid.ofRows
private theorem box12133_1_gram108_run0_eq : (box12133_1_gram107_left.bind (run row12133Orientation.signs 14 0xb1a5ba8551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841)) = box12133_1_gram108_run0 := by decide +kernel

private theorem box12133_1_gram108_run : box12133_1_gram107_left.bind (run row12133Orientation.signs 14 0xb1a5ba8551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841) = box12133_1_gram108_run0 :=
  box12133_1_gram108_run0_eq

def box12133_1_gram108 : Tree 12 := .close 14 0xb1a5ba8551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841
private theorem box12133_1_gram108_checked : box12133_1_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram108_run (by decide +kernel)

private def box12133_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram107_right.bind (run row12133Orientation.signs 28 0x10b4b1a440b3b052b5a1ba51ba41b031403151b8a1b4b1a451a4ba84b384548343b1ba51b4985398b19851985098ba85938491849084a841))).map Grid.toRows)
private def box12133_1_gram109_run0 : Option (Grid 12) := box12133_1_gram109_run0Rows.map Grid.ofRows
private theorem box12133_1_gram109_run0_eq : (box12133_1_gram107_right.bind (run row12133Orientation.signs 28 0x10b4b1a440b3b052b5a1ba51ba41b031403151b8a1b4b1a451a4ba84b384548343b1ba51b4985398b19851985098ba85938491849084a841)) = box12133_1_gram109_run0 := by decide +kernel

private theorem box12133_1_gram109_run : box12133_1_gram107_right.bind (run row12133Orientation.signs 28 0x10b4b1a440b3b052b5a1ba51ba41b031403151b8a1b4b1a451a4ba84b384548343b1ba51b4985398b19851985098ba85938491849084a841) = box12133_1_gram109_run0 :=
  box12133_1_gram109_run0_eq

def box12133_1_gram109 : Tree 12 := .close 28 0x10b4b1a440b3b052b5a1ba51ba41b031403151b8a1b4b1a451a4ba84b384548343b1ba51b4985398b19851985098ba85938491849084a841
private theorem box12133_1_gram109_checked : box12133_1_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram109_run (by decide +kernel)

def box12133_1_gram107 : Tree 12 := .split 16 0x51a454b8b580b04343b14031b38443b190414031b198b3849184438140818031 4 8 (76312777958049) box12133_1_gram108 box12133_1_gram109
private theorem box12133_1_gram107_checked : box12133_1_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram107_run box12133_1_gram107_left_eq box12133_1_gram107_right_eq box12133_1_gram108_checked box12133_1_gram109_checked

def box12133_1_gram103 : Tree 12 := .split 0 0x0 1 8 (181396356926838) box12133_1_gram104 box12133_1_gram107
private theorem box12133_1_gram103_checked : box12133_1_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram103_run box12133_1_gram103_left_eq box12133_1_gram103_right_eq box12133_1_gram104_checked box12133_1_gram107_checked

def box12133_1_gram95 : Tree 12 := .split 1 0xb498 1 10 (38411486819982) box12133_1_gram96 box12133_1_gram103
private theorem box12133_1_gram95_checked : box12133_1_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram95_run box12133_1_gram95_left_eq box12133_1_gram95_right_eq box12133_1_gram96_checked box12133_1_gram103_checked

def box12133_1_gram87 : Tree 12 := .split 1 0x8431 4 8 (58986262868299) box12133_1_gram88 box12133_1_gram95
theorem box12133_1_gram87_checked : box12133_1_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram87_run box12133_1_gram87_left_eq box12133_1_gram87_right_eq box12133_1_gram88_checked box12133_1_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
