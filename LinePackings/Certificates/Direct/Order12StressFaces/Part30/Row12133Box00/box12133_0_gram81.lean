module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram57_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_0_gram81_run0 : Option (Grid 12) := box12133_0_gram81_run0Rows.map Grid.ofRows
private theorem box12133_0_gram81_run0_eq : (box12133_0_gram57_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_0_gram81_run0 := by decide +kernel

private theorem box12133_0_gram81_run : box12133_0_gram57_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_0_gram81_run0 :=
  box12133_0_gram81_run0_eq

private def box12133_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram81_run0 0 0 4 8 (58192222200754) false).map Grid.toRows)
private def box12133_0_gram81_left : Option (Grid 12) := box12133_0_gram81_leftRows.map Grid.ofRows
private theorem box12133_0_gram81_left_eq : splitChild? row12133Orientation.signs box12133_0_gram81_run0 0 0 4 8 (58192222200754) false = box12133_0_gram81_left := by decide +kernel

private def box12133_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram81_run0 0 0 4 8 (58192222200754) true).map Grid.toRows)
private def box12133_0_gram81_right : Option (Grid 12) := box12133_0_gram81_rightRows.map Grid.ofRows
private theorem box12133_0_gram81_right_eq : splitChild? row12133Orientation.signs box12133_0_gram81_run0 0 0 4 8 (58192222200754) true = box12133_0_gram81_right := by decide +kernel

private def box12133_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram81_left.bind (run row12133Orientation.signs 10 0x539881439381438181434381b498918481434381))).map Grid.toRows)
private def box12133_0_gram82_run0 : Option (Grid 12) := box12133_0_gram82_run0Rows.map Grid.ofRows
private theorem box12133_0_gram82_run0_eq : (box12133_0_gram81_left.bind (run row12133Orientation.signs 10 0x539881439381438181434381b498918481434381)) = box12133_0_gram82_run0 := by decide +kernel

private theorem box12133_0_gram82_run : box12133_0_gram81_left.bind (run row12133Orientation.signs 10 0x539881439381438181434381b498918481434381) = box12133_0_gram82_run0 :=
  box12133_0_gram82_run0_eq

private def box12133_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram82_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram82_left : Option (Grid 12) := box12133_0_gram82_leftRows.map Grid.ofRows
private theorem box12133_0_gram82_left_eq : splitChild? row12133Orientation.signs box12133_0_gram82_run0 0 0 1 10 (37428308195352) false = box12133_0_gram82_left := by decide +kernel

private def box12133_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram82_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram82_right : Option (Grid 12) := box12133_0_gram82_rightRows.map Grid.ofRows
private theorem box12133_0_gram82_right_eq : splitChild? row12133Orientation.signs box12133_0_gram82_run0 0 0 1 10 (37428308195352) true = box12133_0_gram82_right := by decide +kernel

private def box12133_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram82_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram83_run0 : Option (Grid 12) := box12133_0_gram83_run0Rows.map Grid.ofRows
private theorem box12133_0_gram83_run0_eq : (box12133_0_gram82_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram83_run0 := by decide +kernel

private theorem box12133_0_gram83_run : box12133_0_gram82_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram83_run0 :=
  box12133_0_gram83_run0_eq

private def box12133_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram83_run0 0 0 4 8 (40859437532621) false).map Grid.toRows)
private def box12133_0_gram83_left : Option (Grid 12) := box12133_0_gram83_leftRows.map Grid.ofRows
private theorem box12133_0_gram83_left_eq : splitChild? row12133Orientation.signs box12133_0_gram83_run0 0 0 4 8 (40859437532621) false = box12133_0_gram83_left := by decide +kernel

private def box12133_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram83_run0 0 0 4 8 (40859437532621) true).map Grid.toRows)
private def box12133_0_gram83_right : Option (Grid 12) := box12133_0_gram83_rightRows.map Grid.ofRows
private theorem box12133_0_gram83_right_eq : splitChild? row12133Orientation.signs box12133_0_gram83_run0 0 0 4 8 (40859437532621) true = box12133_0_gram83_right := by decide +kernel

private def box12133_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram83_left.bind (run row12133Orientation.signs 32 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b23180314031324054b851b85398b198a6b7ba85b384b493814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841))).map Grid.toRows)
private def box12133_0_gram84_run0 : Option (Grid 12) := box12133_0_gram84_run0Rows.map Grid.ofRows
private theorem box12133_0_gram84_run0_eq : (box12133_0_gram83_left.bind (run row12133Orientation.signs 32 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b23180314031324054b851b85398b198a6b7ba85b384b493814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841)) = box12133_0_gram84_run0 := by decide +kernel

private def box12133_0_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram84_run0.bind (run row12133Orientation.signs 30 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b2318031))).map Grid.toRows)
private def box12133_0_gram84_run32 : Option (Grid 12) := box12133_0_gram84_run32Rows.map Grid.ofRows
private theorem box12133_0_gram84_run32_eq : (box12133_0_gram84_run0.bind (run row12133Orientation.signs 30 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b2318031)) = box12133_0_gram84_run32 := by decide +kernel

private theorem box12133_0_gram84_run : box12133_0_gram83_left.bind (run row12133Orientation.signs 62 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b23180314031324054b851b85398b198a6b7ba85b384b493814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841) = box12133_0_gram84_run32 :=
  run_from_eq row12133Orientation.signs 32 30 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b23180314031324054b851b85398b198a6b7ba85b384b493814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841 box12133_0_gram84_run0_eq (box12133_0_gram84_run32_eq)

def box12133_0_gram84 : Tree 12 := .close 62 0xb762b7a172a1a271ba51a251b23132402140213042103210b19821b772b6b7a651a4b38442b3b4935183814343b1b7a14081ba71ba51b731b23180314031324054b851b85398b198a6b7ba85b384b493814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841
private theorem box12133_0_gram84_checked : box12133_0_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram84_run (by decide +kernel)

private def box12133_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram83_right.bind (run row12133Orientation.signs 28 0xb0626032b231321021b321403210b19842b32140b38442b3814342a554b84031b580b04343b1408180314031b384b18443b1b498b198b384))).map Grid.toRows)
private def box12133_0_gram85_run0 : Option (Grid 12) := box12133_0_gram85_run0Rows.map Grid.ofRows
private theorem box12133_0_gram85_run0_eq : (box12133_0_gram83_right.bind (run row12133Orientation.signs 28 0xb0626032b231321021b321403210b19842b32140b38442b3814342a554b84031b580b04343b1408180314031b384b18443b1b498b198b384)) = box12133_0_gram85_run0 := by decide +kernel

private theorem box12133_0_gram85_run : box12133_0_gram83_right.bind (run row12133Orientation.signs 28 0xb0626032b231321021b321403210b19842b32140b38442b3814342a554b84031b580b04343b1408180314031b384b18443b1b498b198b384) = box12133_0_gram85_run0 :=
  box12133_0_gram85_run0_eq

def box12133_0_gram85 : Tree 12 := .close 28 0xb0626032b231321021b321403210b19842b32140b38442b3814342a554b84031b580b04343b1408180314031b384b18443b1b498b198b384
private theorem box12133_0_gram85_checked : box12133_0_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram83_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram85_run (by decide +kernel)

def box12133_0_gram83 : Tree 12 := .split 1 0x42a1 4 8 (40859437532621) box12133_0_gram84 box12133_0_gram85
private theorem box12133_0_gram83_checked : box12133_0_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram82_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram83_run box12133_0_gram83_left_eq box12133_0_gram83_right_eq box12133_0_gram84_checked box12133_0_gram85_checked

private def box12133_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084408180314031))).map Grid.toRows)
private def box12133_0_gram86_run0 : Option (Grid 12) := box12133_0_gram86_run0Rows.map Grid.ofRows
private theorem box12133_0_gram86_run0_eq : (box12133_0_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084408180314031)) = box12133_0_gram86_run0 := by decide +kernel

private theorem box12133_0_gram86_run : box12133_0_gram82_right.bind (run row12133Orientation.signs 5 0xb580b084408180314031) = box12133_0_gram86_run0 :=
  box12133_0_gram86_run0_eq

private def box12133_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram86_run0 0 0 4 8 (40859437532621) false).map Grid.toRows)
private def box12133_0_gram86_left : Option (Grid 12) := box12133_0_gram86_leftRows.map Grid.ofRows
private theorem box12133_0_gram86_left_eq : splitChild? row12133Orientation.signs box12133_0_gram86_run0 0 0 4 8 (40859437532621) false = box12133_0_gram86_left := by decide +kernel

private def box12133_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram86_run0 0 0 4 8 (40859437532621) true).map Grid.toRows)
private def box12133_0_gram86_right : Option (Grid 12) := box12133_0_gram86_rightRows.map Grid.ofRows
private theorem box12133_0_gram86_right_eq : splitChild? row12133Orientation.signs box12133_0_gram86_run0 0 0 4 8 (40859437532621) true = box12133_0_gram86_right := by decide +kernel

private def box12133_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram86_left.bind (run row12133Orientation.signs 22 0xb052b2a150a1b581a251a041b03151a94081a941803151b8b398b198ba8551a493849184548381434381a841))).map Grid.toRows)
private def box12133_0_gram87_run0 : Option (Grid 12) := box12133_0_gram87_run0Rows.map Grid.ofRows
private theorem box12133_0_gram87_run0_eq : (box12133_0_gram86_left.bind (run row12133Orientation.signs 22 0xb052b2a150a1b581a251a041b03151a94081a941803151b8b398b198ba8551a493849184548381434381a841)) = box12133_0_gram87_run0 := by decide +kernel

private theorem box12133_0_gram87_run : box12133_0_gram86_left.bind (run row12133Orientation.signs 22 0xb052b2a150a1b581a251a041b03151a94081a941803151b8b398b198ba8551a493849184548381434381a841) = box12133_0_gram87_run0 :=
  box12133_0_gram87_run0_eq

def box12133_0_gram87 : Tree 12 := .close 22 0xb052b2a150a1b581a251a041b03151a94081a941803151b8b398b198ba8551a493849184548381434381a841
private theorem box12133_0_gram87_checked : box12133_0_gram87.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram86_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram87_run (by decide +kernel)

private def box12133_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram86_right.bind (run row12133Orientation.signs 28 0xa2b1ba212130321021bab198ba85814343b1b5a1b2a1a251ba4151a9b198ba8551a4ba945183a941a84154b8b4985398b3849384b1849184))).map Grid.toRows)
private def box12133_0_gram88_run0 : Option (Grid 12) := box12133_0_gram88_run0Rows.map Grid.ofRows
private theorem box12133_0_gram88_run0_eq : (box12133_0_gram86_right.bind (run row12133Orientation.signs 28 0xa2b1ba212130321021bab198ba85814343b1b5a1b2a1a251ba4151a9b198ba8551a4ba945183a941a84154b8b4985398b3849384b1849184)) = box12133_0_gram88_run0 := by decide +kernel

private theorem box12133_0_gram88_run : box12133_0_gram86_right.bind (run row12133Orientation.signs 28 0xa2b1ba212130321021bab198ba85814343b1b5a1b2a1a251ba4151a9b198ba8551a4ba945183a941a84154b8b4985398b3849384b1849184) = box12133_0_gram88_run0 :=
  box12133_0_gram88_run0_eq

def box12133_0_gram88 : Tree 12 := .close 28 0xa2b1ba212130321021bab198ba85814343b1b5a1b2a1a251ba4151a9b198ba8551a4ba945183a941a84154b8b4985398b3849384b1849184
private theorem box12133_0_gram88_checked : box12133_0_gram88.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram86_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram88_run (by decide +kernel)

def box12133_0_gram86 : Tree 12 := .split 5 0xb580b084408180314031 4 8 (40859437532621) box12133_0_gram87 box12133_0_gram88
private theorem box12133_0_gram86_checked : box12133_0_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram86_run box12133_0_gram86_left_eq box12133_0_gram86_right_eq box12133_0_gram87_checked box12133_0_gram88_checked

def box12133_0_gram82 : Tree 12 := .split 10 0x539881439381438181434381b498918481434381 1 10 (37428308195352) box12133_0_gram83 box12133_0_gram86
private theorem box12133_0_gram82_checked : box12133_0_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram82_run box12133_0_gram82_left_eq box12133_0_gram82_right_eq box12133_0_gram83_checked box12133_0_gram86_checked

private def box12133_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram81_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_0_gram89_run0 : Option (Grid 12) := box12133_0_gram89_run0Rows.map Grid.ofRows
private theorem box12133_0_gram89_run0_eq : (box12133_0_gram81_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_0_gram89_run0 := by decide +kernel

private theorem box12133_0_gram89_run : box12133_0_gram81_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_0_gram89_run0 :=
  box12133_0_gram89_run0_eq

private def box12133_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram89_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram89_left : Option (Grid 12) := box12133_0_gram89_leftRows.map Grid.ofRows
private theorem box12133_0_gram89_left_eq : splitChild? row12133Orientation.signs box12133_0_gram89_run0 0 0 1 10 (37428308195352) false = box12133_0_gram89_left := by decide +kernel

private def box12133_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram89_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram89_right : Option (Grid 12) := box12133_0_gram89_rightRows.map Grid.ofRows
private theorem box12133_0_gram89_right_eq : splitChild? row12133Orientation.signs box12133_0_gram89_run0 0 0 1 10 (37428308195352) true = box12133_0_gram89_right := by decide +kernel

private def box12133_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram89_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram90_run0 : Option (Grid 12) := box12133_0_gram90_run0Rows.map Grid.ofRows
private theorem box12133_0_gram90_run0_eq : (box12133_0_gram89_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram90_run0 := by decide +kernel

private theorem box12133_0_gram90_run : box12133_0_gram89_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram90_run0 :=
  box12133_0_gram90_run0_eq

private def box12133_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram90_run0 0 0 1 8 (180948164742201) false).map Grid.toRows)
private def box12133_0_gram90_left : Option (Grid 12) := box12133_0_gram90_leftRows.map Grid.ofRows
private theorem box12133_0_gram90_left_eq : splitChild? row12133Orientation.signs box12133_0_gram90_run0 0 0 1 8 (180948164742201) false = box12133_0_gram90_left := by decide +kernel

private def box12133_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram90_run0 0 0 1 8 (180948164742201) true).map Grid.toRows)
private def box12133_0_gram90_right : Option (Grid 12) := box12133_0_gram90_rightRows.map Grid.ofRows
private theorem box12133_0_gram90_right_eq : splitChild? row12133Orientation.signs box12133_0_gram90_run0 0 0 1 8 (180948164742201) true = box12133_0_gram90_right := by decide +kernel

private def box12133_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram90_left.bind (run row12133Orientation.signs 18 0xba7164a7ba847481a8718795975175a1b58097b4b0845183ba415398b198938491844381))).map Grid.toRows)
private def box12133_0_gram91_run0 : Option (Grid 12) := box12133_0_gram91_run0Rows.map Grid.ofRows
private theorem box12133_0_gram91_run0_eq : (box12133_0_gram90_left.bind (run row12133Orientation.signs 18 0xba7164a7ba847481a8718795975175a1b58097b4b0845183ba415398b198938491844381)) = box12133_0_gram91_run0 := by decide +kernel

private theorem box12133_0_gram91_run : box12133_0_gram90_left.bind (run row12133Orientation.signs 18 0xba7164a7ba847481a8718795975175a1b58097b4b0845183ba415398b198938491844381) = box12133_0_gram91_run0 :=
  box12133_0_gram91_run0_eq

private def box12133_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram91_run0 0 0 4 8 (75525006868887) false).map Grid.toRows)
private def box12133_0_gram91_left : Option (Grid 12) := box12133_0_gram91_leftRows.map Grid.ofRows
private theorem box12133_0_gram91_left_eq : splitChild? row12133Orientation.signs box12133_0_gram91_run0 0 0 4 8 (75525006868887) false = box12133_0_gram91_left := by decide +kernel

private def box12133_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram91_run0 0 0 4 8 (75525006868887) true).map Grid.toRows)
private def box12133_0_gram91_right : Option (Grid 12) := box12133_0_gram91_rightRows.map Grid.ofRows
private theorem box12133_0_gram91_right_eq : splitChild? row12133Orientation.signs box12133_0_gram91_run0 0 0 4 8 (75525006868887) true = box12133_0_gram91_right := by decide +kernel

private def box12133_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram91_left.bind (run row12133Orientation.signs 31 0xb062b27172b6b7a660b3b04343b1ba71b271b751b7314031a6b772b663b4b384b1845183b24343b1ba71b751b73164b9b4985398b198b3849384b1849184))).map Grid.toRows)
private def box12133_0_gram92_run0 : Option (Grid 12) := box12133_0_gram92_run0Rows.map Grid.ofRows
private theorem box12133_0_gram92_run0_eq : (box12133_0_gram91_left.bind (run row12133Orientation.signs 31 0xb062b27172b6b7a660b3b04343b1ba71b271b751b7314031a6b772b663b4b384b1845183b24343b1ba71b751b73164b9b4985398b198b3849384b1849184)) = box12133_0_gram92_run0 := by decide +kernel

private theorem box12133_0_gram92_run : box12133_0_gram91_left.bind (run row12133Orientation.signs 31 0xb062b27172b6b7a660b3b04343b1ba71b271b751b7314031a6b772b663b4b384b1845183b24343b1ba71b751b73164b9b4985398b198b3849384b1849184) = box12133_0_gram92_run0 :=
  box12133_0_gram92_run0_eq

def box12133_0_gram92 : Tree 12 := .close 31 0xb062b27172b6b7a660b3b04343b1ba71b271b751b7314031a6b772b663b4b384b1845183b24343b1ba71b751b73164b9b4985398b198b3849384b1849184
private theorem box12133_0_gram92_checked : box12133_0_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram92_run (by decide +kernel)

private def box12133_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram91_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b7a6b7a1b2a1ba71b731b198ba85b3849184b5a1a841))).map Grid.toRows)
private def box12133_0_gram93_run0 : Option (Grid 12) := box12133_0_gram93_run0Rows.map Grid.ofRows
private theorem box12133_0_gram93_run0_eq : (box12133_0_gram91_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b7a6b7a1b2a1ba71b731b198ba85b3849184b5a1a841)) = box12133_0_gram93_run0 := by decide +kernel

private theorem box12133_0_gram93_run : box12133_0_gram91_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b7a6b7a1b2a1ba71b731b198ba85b3849184b5a1a841) = box12133_0_gram93_run0 :=
  box12133_0_gram93_run0_eq

def box12133_0_gram93 : Tree 12 := .close 16 0xb3212130321021b772b6b7a6b7a1b2a1ba71b731b198ba85b3849184b5a1a841
private theorem box12133_0_gram93_checked : box12133_0_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram91_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram93_run (by decide +kernel)

def box12133_0_gram91 : Tree 12 := .split 18 0xba7164a7ba847481a8718795975175a1b58097b4b0845183ba415398b198938491844381 4 8 (75525006868887) box12133_0_gram92 box12133_0_gram93
private theorem box12133_0_gram91_checked : box12133_0_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram91_run box12133_0_gram91_left_eq box12133_0_gram91_right_eq box12133_0_gram92_checked box12133_0_gram93_checked

private def box12133_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram90_right.bind (run row12133Orientation.signs 10 0x403143b1b38443b19041b1989184408343818031))).map Grid.toRows)
private def box12133_0_gram94_run0 : Option (Grid 12) := box12133_0_gram94_run0Rows.map Grid.ofRows
private theorem box12133_0_gram94_run0_eq : (box12133_0_gram90_right.bind (run row12133Orientation.signs 10 0x403143b1b38443b19041b1989184408343818031)) = box12133_0_gram94_run0 := by decide +kernel

private theorem box12133_0_gram94_run : box12133_0_gram90_right.bind (run row12133Orientation.signs 10 0x403143b1b38443b19041b1989184408343818031) = box12133_0_gram94_run0 :=
  box12133_0_gram94_run0_eq

private def box12133_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram94_run0 0 0 4 8 (75525006868887) false).map Grid.toRows)
private def box12133_0_gram94_left : Option (Grid 12) := box12133_0_gram94_leftRows.map Grid.ofRows
private theorem box12133_0_gram94_left_eq : splitChild? row12133Orientation.signs box12133_0_gram94_run0 0 0 4 8 (75525006868887) false = box12133_0_gram94_left := by decide +kernel

private def box12133_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram94_run0 0 0 4 8 (75525006868887) true).map Grid.toRows)
private def box12133_0_gram94_right : Option (Grid 12) := box12133_0_gram94_rightRows.map Grid.ofRows
private theorem box12133_0_gram94_right_eq : splitChild? row12133Orientation.signs box12133_0_gram94_run0 0 0 4 8 (75525006868887) true = box12133_0_gram94_right := by decide +kernel

private def box12133_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram94_left.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b3324042b343b1b2313240b498b198b384b18440838143b043))).map Grid.toRows)
private def box12133_0_gram95_run0 : Option (Grid 12) := box12133_0_gram95_run0Rows.map Grid.ofRows
private theorem box12133_0_gram95_run0_eq : (box12133_0_gram94_left.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b3324042b343b1b2313240b498b198b384b18440838143b043)) = box12133_0_gram95_run0 := by decide +kernel

private theorem box12133_0_gram95_run : box12133_0_gram94_left.bind (run row12133Orientation.signs 18 0xb0626032b2312130321021b3324042b343b1b2313240b498b198b384b18440838143b043) = box12133_0_gram95_run0 :=
  box12133_0_gram95_run0_eq

def box12133_0_gram95 : Tree 12 := .close 18 0xb0626032b2312130321021b3324042b343b1b2313240b498b198b384b18440838143b043
private theorem box12133_0_gram95_checked : box12133_0_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram95_run (by decide +kernel)

private def box12133_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram94_right.bind (run row12133Orientation.signs 32 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85b784b3849084b593518340319580928021305398509832959384908474b143b140315398b3849384b18443b195809280b498b1985098ba84b38491849084a841))).map Grid.toRows)
private def box12133_0_gram96_run0 : Option (Grid 12) := box12133_0_gram96_run0Rows.map Grid.ofRows
private theorem box12133_0_gram96_run0_eq : (box12133_0_gram94_right.bind (run row12133Orientation.signs 32 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85b784b3849084b593518340319580928021305398509832959384908474b143b140315398b3849384b18443b195809280b498b1985098ba84b38491849084a841)) = box12133_0_gram96_run0 := by decide +kernel

private def box12133_0_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram96_run0.bind (run row12133Orientation.signs 20 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85))).map Grid.toRows)
private def box12133_0_gram96_run32 : Option (Grid 12) := box12133_0_gram96_run32Rows.map Grid.ofRows
private theorem box12133_0_gram96_run32_eq : (box12133_0_gram96_run0.bind (run row12133Orientation.signs 20 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85)) = box12133_0_gram96_run32 := by decide +kernel

private theorem box12133_0_gram96_run : box12133_0_gram94_right.bind (run row12133Orientation.signs 52 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85b784b3849084b593518340319580928021305398509832959384908474b143b140315398b3849384b18443b195809280b498b1985098ba84b38491849084a841) = box12133_0_gram96_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85b784b3849084b593518340319580928021305398509832959384908474b143b140315398b3849384b18443b195809280b498b1985098ba84b38491849084a841 box12133_0_gram96_run0_eq (box12133_0_gram96_run32_eq)

def box12133_0_gram96 : Tree 12 := .close 52 0x40b3b062b2436072421072b6329570b3b243b043b7a1ba71ba519580928021304210b5983295ba85b784b3849084b593518340319580928021305398509832959384908474b143b140315398b3849384b18443b195809280b498b1985098ba84b38491849084a841
private theorem box12133_0_gram96_checked : box12133_0_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram96_run (by decide +kernel)

def box12133_0_gram94 : Tree 12 := .split 10 0x403143b1b38443b19041b1989184408343818031 4 8 (75525006868887) box12133_0_gram95 box12133_0_gram96
private theorem box12133_0_gram94_checked : box12133_0_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram94_run box12133_0_gram94_left_eq box12133_0_gram94_right_eq box12133_0_gram95_checked box12133_0_gram96_checked

def box12133_0_gram90 : Tree 12 := .split 1 0x42a1 1 8 (180948164742201) box12133_0_gram91 box12133_0_gram94
private theorem box12133_0_gram90_checked : box12133_0_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram90_run box12133_0_gram90_left_eq box12133_0_gram90_right_eq box12133_0_gram91_checked box12133_0_gram94_checked

private theorem box12133_0_gram97_run : box12133_0_gram89_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram89_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram89_right

private def box12133_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram89_right 0 0 1 8 (180948164742201) false).map Grid.toRows)
private def box12133_0_gram97_left : Option (Grid 12) := box12133_0_gram97_leftRows.map Grid.ofRows
private theorem box12133_0_gram97_left_eq : splitChild? row12133Orientation.signs box12133_0_gram89_right 0 0 1 8 (180948164742201) false = box12133_0_gram97_left := by decide +kernel

private def box12133_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram89_right 0 0 1 8 (180948164742201) true).map Grid.toRows)
private def box12133_0_gram97_right : Option (Grid 12) := box12133_0_gram97_rightRows.map Grid.ofRows
private theorem box12133_0_gram97_right_eq : splitChild? row12133Orientation.signs box12133_0_gram89_right 0 0 1 8 (180948164742201) true = box12133_0_gram97_right := by decide +kernel

private def box12133_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram97_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_0_gram98_run0 : Option (Grid 12) := box12133_0_gram98_run0Rows.map Grid.ofRows
private theorem box12133_0_gram98_run0_eq : (box12133_0_gram97_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_0_gram98_run0 := by decide +kernel

private theorem box12133_0_gram98_run : box12133_0_gram97_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_0_gram98_run0 :=
  box12133_0_gram98_run0_eq

private def box12133_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram98_run0 0 0 4 8 (75525006868887) false).map Grid.toRows)
private def box12133_0_gram98_left : Option (Grid 12) := box12133_0_gram98_leftRows.map Grid.ofRows
private theorem box12133_0_gram98_left_eq : splitChild? row12133Orientation.signs box12133_0_gram98_run0 0 0 4 8 (75525006868887) false = box12133_0_gram98_left := by decide +kernel

private def box12133_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram98_run0 0 0 4 8 (75525006868887) true).map Grid.toRows)
private def box12133_0_gram98_right : Option (Grid 12) := box12133_0_gram98_rightRows.map Grid.ofRows
private theorem box12133_0_gram98_right_eq : splitChild? row12133Orientation.signs box12133_0_gram98_run0 0 0 4 8 (75525006868887) true = box12133_0_gram98_right := by decide +kernel

private def box12133_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram98_left.bind (run row12133Orientation.signs 32 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052a3b1b7a1b5a1b2a1ba51ba4140315098a6b751a4b384b184908470b354835183b04343b1b5a1ba41a9419031b4985398b198ba85ba84b384938491844381a841))).map Grid.toRows)
private def box12133_0_gram99_run0 : Option (Grid 12) := box12133_0_gram99_run0Rows.map Grid.ofRows
private theorem box12133_0_gram99_run0_eq : (box12133_0_gram98_left.bind (run row12133Orientation.signs 32 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052a3b1b7a1b5a1b2a1ba51ba4140315098a6b751a4b384b184908470b354835183b04343b1b5a1ba41a9419031b4985398b198ba85ba84b384938491844381a841)) = box12133_0_gram99_run0 := by decide +kernel

private def box12133_0_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram99_run0.bind (run row12133Orientation.signs 17 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052))).map Grid.toRows)
private def box12133_0_gram99_run32 : Option (Grid 12) := box12133_0_gram99_run32Rows.map Grid.ofRows
private theorem box12133_0_gram99_run32_eq : (box12133_0_gram99_run0.bind (run row12133Orientation.signs 17 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052)) = box12133_0_gram99_run32 := by decide +kernel

private theorem box12133_0_gram99_run : box12133_0_gram98_left.bind (run row12133Orientation.signs 49 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052a3b1b7a1b5a1b2a1ba51ba4140315098a6b751a4b384b184908470b354835183b04343b1b5a1ba41a9419031b4985398b198ba85ba84b384938491844381a841) = box12133_0_gram99_run32 :=
  run_from_eq row12133Orientation.signs 32 17 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052a3b1b7a1b5a1b2a1ba51ba4140315098a6b751a4b384b184908470b354835183b04343b1b5a1ba41a9419031b4985398b198ba85ba84b384938491844381a841 box12133_0_gram99_run0_eq (box12133_0_gram99_run32_eq)

def box12133_0_gram99 : Tree 12 := .close 49 0xb620b21060ba60a9a6b721b772b6b7a6ba85a8b4a0b4b1a49084a0b340b3a073b052a3b1b7a1b5a1b2a1ba51ba4140315098a6b751a4b384b184908470b354835183b04343b1b5a1ba41a9419031b4985398b198ba85ba84b384938491844381a841
private theorem box12133_0_gram99_checked : box12133_0_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram98_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram99_run (by decide +kernel)

private def box12133_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram98_right.bind (run row12133Orientation.signs 16 0x32b12130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_0_gram100_run0 : Option (Grid 12) := box12133_0_gram100_run0Rows.map Grid.ofRows
private theorem box12133_0_gram100_run0_eq : (box12133_0_gram98_right.bind (run row12133Orientation.signs 16 0x32b12130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841)) = box12133_0_gram100_run0 := by decide +kernel

private theorem box12133_0_gram100_run : box12133_0_gram98_right.bind (run row12133Orientation.signs 16 0x32b12130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841) = box12133_0_gram100_run0 :=
  box12133_0_gram100_run0_eq

def box12133_0_gram100 : Tree 12 := .close 16 0x32b12130321021b772b6b7a6b384b7a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_0_gram100_checked : box12133_0_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram98_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram100_run (by decide +kernel)

def box12133_0_gram98 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (75525006868887) box12133_0_gram99 box12133_0_gram100
private theorem box12133_0_gram98_checked : box12133_0_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram97_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram98_run box12133_0_gram98_left_eq box12133_0_gram98_right_eq box12133_0_gram99_checked box12133_0_gram100_checked

private def box12133_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram97_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b38443b1b19891848031))).map Grid.toRows)
private def box12133_0_gram101_run0 : Option (Grid 12) := box12133_0_gram101_run0Rows.map Grid.ofRows
private theorem box12133_0_gram101_run0_eq : (box12133_0_gram97_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b38443b1b19891848031)) = box12133_0_gram101_run0 := by decide +kernel

private theorem box12133_0_gram101_run : box12133_0_gram97_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b38443b1b19891848031) = box12133_0_gram101_run0 :=
  box12133_0_gram101_run0_eq

private def box12133_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram101_run0 0 0 4 8 (75525006868887) false).map Grid.toRows)
private def box12133_0_gram101_left : Option (Grid 12) := box12133_0_gram101_leftRows.map Grid.ofRows
private theorem box12133_0_gram101_left_eq : splitChild? row12133Orientation.signs box12133_0_gram101_run0 0 0 4 8 (75525006868887) false = box12133_0_gram101_left := by decide +kernel

private def box12133_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram101_run0 0 0 4 8 (75525006868887) true).map Grid.toRows)
private def box12133_0_gram101_right : Option (Grid 12) := box12133_0_gram101_rightRows.map Grid.ofRows
private theorem box12133_0_gram101_right_eq : splitChild? row12133Orientation.signs box12133_0_gram101_run0 0 0 4 8 (75525006868887) true = box12133_0_gram101_right := by decide +kernel

private def box12133_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram101_left.bind (run row12133Orientation.signs 13 0xb1a551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841))).map Grid.toRows)
private def box12133_0_gram102_run0 : Option (Grid 12) := box12133_0_gram102_run0Rows.map Grid.ofRows
private theorem box12133_0_gram102_run0_eq : (box12133_0_gram101_left.bind (run row12133Orientation.signs 13 0xb1a551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841)) = box12133_0_gram102_run0 := by decide +kernel

private theorem box12133_0_gram102_run : box12133_0_gram101_left.bind (run row12133Orientation.signs 13 0xb1a551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841) = box12133_0_gram102_run0 :=
  box12133_0_gram102_run0_eq

def box12133_0_gram102 : Tree 12 := .close 13 0xb1a551a4b5a1ba4154b8b498b1985198ba85ba8491848143a841
private theorem box12133_0_gram102_checked : box12133_0_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram101_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram102_run (by decide +kernel)

private def box12133_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram101_right.bind (run row12133Orientation.signs 19 0xba51ba4151b8a1b4b1a451a4548343b1ba51b4985398b1985198ba85ba84b38493849184a841))).map Grid.toRows)
private def box12133_0_gram103_run0 : Option (Grid 12) := box12133_0_gram103_run0Rows.map Grid.ofRows
private theorem box12133_0_gram103_run0_eq : (box12133_0_gram101_right.bind (run row12133Orientation.signs 19 0xba51ba4151b8a1b4b1a451a4548343b1ba51b4985398b1985198ba85ba84b38493849184a841)) = box12133_0_gram103_run0 := by decide +kernel

private theorem box12133_0_gram103_run : box12133_0_gram101_right.bind (run row12133Orientation.signs 19 0xba51ba4151b8a1b4b1a451a4548343b1ba51b4985398b1985198ba85ba84b38493849184a841) = box12133_0_gram103_run0 :=
  box12133_0_gram103_run0_eq

def box12133_0_gram103 : Tree 12 := .close 19 0xba51ba4151b8a1b4b1a451a4548343b1ba51b4985398b1985198ba85ba84b38493849184a841
private theorem box12133_0_gram103_checked : box12133_0_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram101_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram103_run (by decide +kernel)

def box12133_0_gram101 : Tree 12 := .split 12 0x51a454b8b580b0434031b38443b1b38443b1b19891848031 4 8 (75525006868887) box12133_0_gram102 box12133_0_gram103
private theorem box12133_0_gram101_checked : box12133_0_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram97_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram101_run box12133_0_gram101_left_eq box12133_0_gram101_right_eq box12133_0_gram102_checked box12133_0_gram103_checked

def box12133_0_gram97 : Tree 12 := .split 0 0x0 1 8 (180948164742201) box12133_0_gram98 box12133_0_gram101
private theorem box12133_0_gram97_checked : box12133_0_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram89_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram97_run box12133_0_gram97_left_eq box12133_0_gram97_right_eq box12133_0_gram98_checked box12133_0_gram101_checked

def box12133_0_gram89 : Tree 12 := .split 1 0xb498 1 10 (37428308195352) box12133_0_gram90 box12133_0_gram97
private theorem box12133_0_gram89_checked : box12133_0_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram81_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram89_run box12133_0_gram89_left_eq box12133_0_gram89_right_eq box12133_0_gram90_checked box12133_0_gram97_checked

def box12133_0_gram81 : Tree 12 := .split 1 0x8431 4 8 (58192222200754) box12133_0_gram82 box12133_0_gram89
theorem box12133_0_gram81_checked : box12133_0_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram57_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram81_run box12133_0_gram81_left_eq box12133_0_gram81_right_eq box12133_0_gram82_checked box12133_0_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
