module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram237_run : box27686_20_gram236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram236_left

private def box27686_20_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram236_left 0 0 1 7 (-70221029188515) false).map Grid.toRows)
private def box27686_20_gram237_left : Option (Grid 12) := box27686_20_gram237_leftRows.map Grid.ofRows
private theorem box27686_20_gram237_left_eq : splitChild? row27686Orientation.signs box27686_20_gram236_left 0 0 1 7 (-70221029188515) false = box27686_20_gram237_left := by decide +kernel

private def box27686_20_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram236_left 0 0 1 7 (-70221029188515) true).map Grid.toRows)
private def box27686_20_gram237_right : Option (Grid 12) := box27686_20_gram237_rightRows.map Grid.ofRows
private theorem box27686_20_gram237_right_eq : splitChild? row27686Orientation.signs box27686_20_gram236_left 0 0 1 7 (-70221029188515) true = box27686_20_gram237_right := by decide +kernel

private theorem box27686_20_gram238_run : box27686_20_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram237_left

private def box27686_20_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram237_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram238_left : Option (Grid 12) := box27686_20_gram238_leftRows.map Grid.ofRows
private theorem box27686_20_gram238_left_eq : splitChild? row27686Orientation.signs box27686_20_gram237_left 0 0 1 10 (70221029188514) false = box27686_20_gram238_left := by decide +kernel

private def box27686_20_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram237_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram238_right : Option (Grid 12) := box27686_20_gram238_rightRows.map Grid.ofRows
private theorem box27686_20_gram238_right_eq : splitChild? row27686Orientation.signs box27686_20_gram237_left 0 0 1 10 (70221029188514) true = box27686_20_gram238_right := by decide +kernel

private theorem box27686_20_gram239_run : box27686_20_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram238_left

private def box27686_20_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram238_left 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram239_left : Option (Grid 12) := box27686_20_gram239_leftRows.map Grid.ofRows
private theorem box27686_20_gram239_left_eq : splitChild? row27686Orientation.signs box27686_20_gram238_left 0 0 3 7 (-53692747327481) false = box27686_20_gram239_left := by decide +kernel

private def box27686_20_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram238_left 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram239_right : Option (Grid 12) := box27686_20_gram239_rightRows.map Grid.ofRows
private theorem box27686_20_gram239_right_eq : splitChild? row27686Orientation.signs box27686_20_gram238_left 0 0 3 7 (-53692747327481) true = box27686_20_gram239_right := by decide +kernel

private def box27686_20_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram239_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_20_gram240_run0 : Option (Grid 12) := box27686_20_gram240_run0Rows.map Grid.ofRows
private theorem box27686_20_gram240_run0_eq : (box27686_20_gram239_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_20_gram240_run0 := by decide +kernel

private theorem box27686_20_gram240_run : box27686_20_gram239_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_20_gram240_run0 :=
  box27686_20_gram240_run0_eq

private def box27686_20_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram240_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram240_left : Option (Grid 12) := box27686_20_gram240_leftRows.map Grid.ofRows
private theorem box27686_20_gram240_left_eq : splitChild? row27686Orientation.signs box27686_20_gram240_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram240_left := by decide +kernel

private def box27686_20_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram240_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram240_right : Option (Grid 12) := box27686_20_gram240_rightRows.map Grid.ofRows
private theorem box27686_20_gram240_right_eq : splitChild? row27686Orientation.signs box27686_20_gram240_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram240_right := by decide +kernel

private def box27686_20_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram240_left.bind (run row27686Orientation.signs 1 0x7431))).map Grid.toRows)
private def box27686_20_gram241_run0 : Option (Grid 12) := box27686_20_gram241_run0Rows.map Grid.ofRows
private theorem box27686_20_gram241_run0_eq : (box27686_20_gram240_left.bind (run row27686Orientation.signs 1 0x7431)) = box27686_20_gram241_run0 := by decide +kernel

private theorem box27686_20_gram241_run : box27686_20_gram240_left.bind (run row27686Orientation.signs 1 0x7431) = box27686_20_gram241_run0 :=
  box27686_20_gram241_run0_eq

def box27686_20_gram241 : Tree 12 := .close 1 0x7431
private theorem box27686_20_gram241_checked : box27686_20_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram241_run (by decide +kernel)

private def box27686_20_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram240_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_20_gram242_run0 : Option (Grid 12) := box27686_20_gram242_run0Rows.map Grid.ofRows
private theorem box27686_20_gram242_run0_eq : (box27686_20_gram240_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_20_gram242_run0 := by decide +kernel

private theorem box27686_20_gram242_run : box27686_20_gram240_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_20_gram242_run0 :=
  box27686_20_gram242_run0_eq

def box27686_20_gram242 : Tree 12 := .close 1 0x7341
private theorem box27686_20_gram242_checked : box27686_20_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram242_run (by decide +kernel)

def box27686_20_gram240 : Tree 12 := .split 3 0x439191749731 1 7 (-93128684350647) box27686_20_gram241 box27686_20_gram242
private theorem box27686_20_gram240_checked : box27686_20_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram240_run box27686_20_gram240_left_eq box27686_20_gram240_right_eq box27686_20_gram241_checked box27686_20_gram242_checked

private theorem box27686_20_gram243_run : box27686_20_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram239_right

private def box27686_20_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram239_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram243_left : Option (Grid 12) := box27686_20_gram243_leftRows.map Grid.ofRows
private theorem box27686_20_gram243_left_eq : splitChild? row27686Orientation.signs box27686_20_gram239_right 0 0 1 7 (-93128684350647) false = box27686_20_gram243_left := by decide +kernel

private def box27686_20_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram239_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram243_right : Option (Grid 12) := box27686_20_gram243_rightRows.map Grid.ofRows
private theorem box27686_20_gram243_right_eq : splitChild? row27686Orientation.signs box27686_20_gram239_right 0 0 1 7 (-93128684350647) true = box27686_20_gram243_right := by decide +kernel

private def box27686_20_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram243_left.bind (run row27686Orientation.signs 8 0x9173974191739741917487a3a3719731))).map Grid.toRows)
private def box27686_20_gram244_run0 : Option (Grid 12) := box27686_20_gram244_run0Rows.map Grid.ofRows
private theorem box27686_20_gram244_run0_eq : (box27686_20_gram243_left.bind (run row27686Orientation.signs 8 0x9173974191739741917487a3a3719731)) = box27686_20_gram244_run0 := by decide +kernel

private theorem box27686_20_gram244_run : box27686_20_gram243_left.bind (run row27686Orientation.signs 8 0x9173974191739741917487a3a3719731) = box27686_20_gram244_run0 :=
  box27686_20_gram244_run0_eq

private def box27686_20_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram244_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram244_left : Option (Grid 12) := box27686_20_gram244_leftRows.map Grid.ofRows
private theorem box27686_20_gram244_left_eq : splitChild? row27686Orientation.signs box27686_20_gram244_run0 0 0 1 10 (47313374026382) false = box27686_20_gram244_left := by decide +kernel

private def box27686_20_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram244_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram244_right : Option (Grid 12) := box27686_20_gram244_rightRows.map Grid.ofRows
private theorem box27686_20_gram244_right_eq : splitChild? row27686Orientation.signs box27686_20_gram244_run0 0 0 1 10 (47313374026382) true = box27686_20_gram244_right := by decide +kernel

private def box27686_20_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram244_left.bind (run row27686Orientation.signs 9 0x817484939871437143a7817387a1a471a371))).map Grid.toRows)
private def box27686_20_gram245_run0 : Option (Grid 12) := box27686_20_gram245_run0Rows.map Grid.ofRows
private theorem box27686_20_gram245_run0_eq : (box27686_20_gram244_left.bind (run row27686Orientation.signs 9 0x817484939871437143a7817387a1a471a371)) = box27686_20_gram245_run0 := by decide +kernel

private theorem box27686_20_gram245_run : box27686_20_gram244_left.bind (run row27686Orientation.signs 9 0x817484939871437143a7817387a1a471a371) = box27686_20_gram245_run0 :=
  box27686_20_gram245_run0_eq

def box27686_20_gram245 : Tree 12 := .close 9 0x817484939871437143a7817387a1a471a371
private theorem box27686_20_gram245_checked : box27686_20_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram244_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram245_run (by decide +kernel)

private def box27686_20_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram244_right.bind (run row27686Orientation.signs 14 0x8174849387a198714371974143759173817387a175a154a1a4719741))).map Grid.toRows)
private def box27686_20_gram246_run0 : Option (Grid 12) := box27686_20_gram246_run0Rows.map Grid.ofRows
private theorem box27686_20_gram246_run0_eq : (box27686_20_gram244_right.bind (run row27686Orientation.signs 14 0x8174849387a198714371974143759173817387a175a154a1a4719741)) = box27686_20_gram246_run0 := by decide +kernel

private theorem box27686_20_gram246_run : box27686_20_gram244_right.bind (run row27686Orientation.signs 14 0x8174849387a198714371974143759173817387a175a154a1a4719741) = box27686_20_gram246_run0 :=
  box27686_20_gram246_run0_eq

def box27686_20_gram246 : Tree 12 := .close 14 0x8174849387a198714371974143759173817387a175a154a1a4719741
private theorem box27686_20_gram246_checked : box27686_20_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram246_run (by decide +kernel)

def box27686_20_gram244 : Tree 12 := .split 8 0x9173974191739741917487a3a3719731 1 10 (47313374026382) box27686_20_gram245 box27686_20_gram246
private theorem box27686_20_gram244_checked : box27686_20_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram243_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram244_run box27686_20_gram244_left_eq box27686_20_gram244_right_eq box27686_20_gram245_checked box27686_20_gram246_checked

private def box27686_20_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram243_right.bind (run row27686Orientation.signs 13 0x317443717341439191749783987197419174817387a197318731))).map Grid.toRows)
private def box27686_20_gram247_run0 : Option (Grid 12) := box27686_20_gram247_run0Rows.map Grid.ofRows
private theorem box27686_20_gram247_run0_eq : (box27686_20_gram243_right.bind (run row27686Orientation.signs 13 0x317443717341439191749783987197419174817387a197318731)) = box27686_20_gram247_run0 := by decide +kernel

private theorem box27686_20_gram247_run : box27686_20_gram243_right.bind (run row27686Orientation.signs 13 0x317443717341439191749783987197419174817387a197318731) = box27686_20_gram247_run0 :=
  box27686_20_gram247_run0_eq

def box27686_20_gram247 : Tree 12 := .close 13 0x317443717341439191749783987197419174817387a197318731
private theorem box27686_20_gram247_checked : box27686_20_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram247_run (by decide +kernel)

def box27686_20_gram243 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram244 box27686_20_gram247
private theorem box27686_20_gram243_checked : box27686_20_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram243_run box27686_20_gram243_left_eq box27686_20_gram243_right_eq box27686_20_gram244_checked box27686_20_gram247_checked

def box27686_20_gram239 : Tree 12 := .split 0 0x0 3 7 (-53692747327481) box27686_20_gram240 box27686_20_gram243
private theorem box27686_20_gram239_checked : box27686_20_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram239_run box27686_20_gram239_left_eq box27686_20_gram239_right_eq box27686_20_gram240_checked box27686_20_gram243_checked

private def box27686_20_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram238_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_20_gram248_run0 : Option (Grid 12) := box27686_20_gram248_run0Rows.map Grid.ofRows
private theorem box27686_20_gram248_run0_eq : (box27686_20_gram238_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram248_run0 := by decide +kernel

private theorem box27686_20_gram248_run : box27686_20_gram238_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram248_run0 :=
  box27686_20_gram248_run0_eq

private def box27686_20_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram248_run0 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram248_left : Option (Grid 12) := box27686_20_gram248_leftRows.map Grid.ofRows
private theorem box27686_20_gram248_left_eq : splitChild? row27686Orientation.signs box27686_20_gram248_run0 0 0 3 7 (-53692747327481) false = box27686_20_gram248_left := by decide +kernel

private def box27686_20_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram248_run0 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram248_right : Option (Grid 12) := box27686_20_gram248_rightRows.map Grid.ofRows
private theorem box27686_20_gram248_right_eq : splitChild? row27686Orientation.signs box27686_20_gram248_run0 0 0 3 7 (-53692747327481) true = box27686_20_gram248_right := by decide +kernel

private def box27686_20_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram248_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_20_gram249_run0 : Option (Grid 12) := box27686_20_gram249_run0Rows.map Grid.ofRows
private theorem box27686_20_gram249_run0_eq : (box27686_20_gram248_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_20_gram249_run0 := by decide +kernel

private theorem box27686_20_gram249_run : box27686_20_gram248_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_20_gram249_run0 :=
  box27686_20_gram249_run0_eq

private def box27686_20_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram249_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram249_left : Option (Grid 12) := box27686_20_gram249_leftRows.map Grid.ofRows
private theorem box27686_20_gram249_left_eq : splitChild? row27686Orientation.signs box27686_20_gram249_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram249_left := by decide +kernel

private def box27686_20_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram249_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram249_right : Option (Grid 12) := box27686_20_gram249_rightRows.map Grid.ofRows
private theorem box27686_20_gram249_right_eq : splitChild? row27686Orientation.signs box27686_20_gram249_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram249_right := by decide +kernel

private def box27686_20_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram249_left.bind (run row27686Orientation.signs 1 0x7431))).map Grid.toRows)
private def box27686_20_gram250_run0 : Option (Grid 12) := box27686_20_gram250_run0Rows.map Grid.ofRows
private theorem box27686_20_gram250_run0_eq : (box27686_20_gram249_left.bind (run row27686Orientation.signs 1 0x7431)) = box27686_20_gram250_run0 := by decide +kernel

private theorem box27686_20_gram250_run : box27686_20_gram249_left.bind (run row27686Orientation.signs 1 0x7431) = box27686_20_gram250_run0 :=
  box27686_20_gram250_run0_eq

def box27686_20_gram250 : Tree 12 := .close 1 0x7431
private theorem box27686_20_gram250_checked : box27686_20_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram249_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram250_run (by decide +kernel)

private def box27686_20_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram249_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_20_gram251_run0 : Option (Grid 12) := box27686_20_gram251_run0Rows.map Grid.ofRows
private theorem box27686_20_gram251_run0_eq : (box27686_20_gram249_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_20_gram251_run0 := by decide +kernel

private theorem box27686_20_gram251_run : box27686_20_gram249_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_20_gram251_run0 :=
  box27686_20_gram251_run0_eq

def box27686_20_gram251 : Tree 12 := .close 1 0x7341
private theorem box27686_20_gram251_checked : box27686_20_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram251_run (by decide +kernel)

def box27686_20_gram249 : Tree 12 := .split 3 0x439191749731 1 7 (-93128684350647) box27686_20_gram250 box27686_20_gram251
private theorem box27686_20_gram249_checked : box27686_20_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram249_run box27686_20_gram249_left_eq box27686_20_gram249_right_eq box27686_20_gram250_checked box27686_20_gram251_checked

private theorem box27686_20_gram252_run : box27686_20_gram248_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram248_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram248_right

private def box27686_20_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram248_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram252_left : Option (Grid 12) := box27686_20_gram252_leftRows.map Grid.ofRows
private theorem box27686_20_gram252_left_eq : splitChild? row27686Orientation.signs box27686_20_gram248_right 0 0 1 7 (-93128684350647) false = box27686_20_gram252_left := by decide +kernel

private def box27686_20_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram248_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram252_right : Option (Grid 12) := box27686_20_gram252_rightRows.map Grid.ofRows
private theorem box27686_20_gram252_right_eq : splitChild? row27686Orientation.signs box27686_20_gram248_right 0 0 1 7 (-93128684350647) true = box27686_20_gram252_right := by decide +kernel

private def box27686_20_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram252_left.bind (run row27686Orientation.signs 16 0x97408793703197409741734198317031403191434371437587a375a35471a371))).map Grid.toRows)
private def box27686_20_gram253_run0 : Option (Grid 12) := box27686_20_gram253_run0Rows.map Grid.ofRows
private theorem box27686_20_gram253_run0_eq : (box27686_20_gram252_left.bind (run row27686Orientation.signs 16 0x97408793703197409741734198317031403191434371437587a375a35471a371)) = box27686_20_gram253_run0 := by decide +kernel

private theorem box27686_20_gram253_run : box27686_20_gram252_left.bind (run row27686Orientation.signs 16 0x97408793703197409741734198317031403191434371437587a375a35471a371) = box27686_20_gram253_run0 :=
  box27686_20_gram253_run0_eq

private def box27686_20_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram253_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram253_left : Option (Grid 12) := box27686_20_gram253_leftRows.map Grid.ofRows
private theorem box27686_20_gram253_left_eq : splitChild? row27686Orientation.signs box27686_20_gram253_run0 0 0 1 10 (93128684350646) false = box27686_20_gram253_left := by decide +kernel

private def box27686_20_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram253_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram253_right : Option (Grid 12) := box27686_20_gram253_rightRows.map Grid.ofRows
private theorem box27686_20_gram253_right_eq : splitChild? row27686Orientation.signs box27686_20_gram253_run0 0 0 1 10 (93128684350646) true = box27686_20_gram253_right := by decide +kernel

private def box27686_20_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram253_left.bind (run row27686Orientation.signs 8 0xa187817487938493987387a197319140))).map Grid.toRows)
private def box27686_20_gram254_run0 : Option (Grid 12) := box27686_20_gram254_run0Rows.map Grid.ofRows
private theorem box27686_20_gram254_run0_eq : (box27686_20_gram253_left.bind (run row27686Orientation.signs 8 0xa187817487938493987387a197319140)) = box27686_20_gram254_run0 := by decide +kernel

private theorem box27686_20_gram254_run : box27686_20_gram253_left.bind (run row27686Orientation.signs 8 0xa187817487938493987387a197319140) = box27686_20_gram254_run0 :=
  box27686_20_gram254_run0_eq

def box27686_20_gram254 : Tree 12 := .close 8 0xa187817487938493987387a197319140
private theorem box27686_20_gram254_checked : box27686_20_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram253_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram254_run (by decide +kernel)

private def box27686_20_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram253_right.bind (run row27686Orientation.signs 12 0x4173714373a8879373a88793987187a1a34187a3a471a371))).map Grid.toRows)
private def box27686_20_gram255_run0 : Option (Grid 12) := box27686_20_gram255_run0Rows.map Grid.ofRows
private theorem box27686_20_gram255_run0_eq : (box27686_20_gram253_right.bind (run row27686Orientation.signs 12 0x4173714373a8879373a88793987187a1a34187a3a471a371)) = box27686_20_gram255_run0 := by decide +kernel

private theorem box27686_20_gram255_run : box27686_20_gram253_right.bind (run row27686Orientation.signs 12 0x4173714373a8879373a88793987187a1a34187a3a471a371) = box27686_20_gram255_run0 :=
  box27686_20_gram255_run0_eq

def box27686_20_gram255 : Tree 12 := .close 12 0x4173714373a8879373a88793987187a1a34187a3a471a371
private theorem box27686_20_gram255_checked : box27686_20_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram253_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram255_run (by decide +kernel)

def box27686_20_gram253 : Tree 12 := .split 16 0x97408793703197409741734198317031403191434371437587a375a35471a371 1 10 (93128684350646) box27686_20_gram254 box27686_20_gram255
private theorem box27686_20_gram253_checked : box27686_20_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram253_run box27686_20_gram253_left_eq box27686_20_gram253_right_eq box27686_20_gram254_checked box27686_20_gram255_checked

private def box27686_20_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram252_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371))).map Grid.toRows)
private def box27686_20_gram256_run0 : Option (Grid 12) := box27686_20_gram256_run0Rows.map Grid.ofRows
private theorem box27686_20_gram256_run0_eq : (box27686_20_gram252_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371)) = box27686_20_gram256_run0 := by decide +kernel

private theorem box27686_20_gram256_run : box27686_20_gram252_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371) = box27686_20_gram256_run0 :=
  box27686_20_gram256_run0_eq

def box27686_20_gram256 : Tree 12 := .close 6 0x31744371734143a7a471a371
private theorem box27686_20_gram256_checked : box27686_20_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram256_run (by decide +kernel)

def box27686_20_gram252 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram253 box27686_20_gram256
private theorem box27686_20_gram252_checked : box27686_20_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram252_run box27686_20_gram252_left_eq box27686_20_gram252_right_eq box27686_20_gram253_checked box27686_20_gram256_checked

def box27686_20_gram248 : Tree 12 := .split 1 0x75a1 3 7 (-53692747327481) box27686_20_gram249 box27686_20_gram252
private theorem box27686_20_gram248_checked : box27686_20_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram248_run box27686_20_gram248_left_eq box27686_20_gram248_right_eq box27686_20_gram249_checked box27686_20_gram252_checked

def box27686_20_gram238 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram239 box27686_20_gram248
private theorem box27686_20_gram238_checked : box27686_20_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram238_run box27686_20_gram238_left_eq box27686_20_gram238_right_eq box27686_20_gram239_checked box27686_20_gram248_checked

private def box27686_20_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_20_gram257_run0 : Option (Grid 12) := box27686_20_gram257_run0Rows.map Grid.ofRows
private theorem box27686_20_gram257_run0_eq : (box27686_20_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_20_gram257_run0 := by decide +kernel

private theorem box27686_20_gram257_run : box27686_20_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_20_gram257_run0 :=
  box27686_20_gram257_run0_eq

private def box27686_20_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram257_left : Option (Grid 12) := box27686_20_gram257_leftRows.map Grid.ofRows
private theorem box27686_20_gram257_left_eq : splitChild? row27686Orientation.signs box27686_20_gram257_run0 0 0 1 10 (70221029188514) false = box27686_20_gram257_left := by decide +kernel

private def box27686_20_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram257_right : Option (Grid 12) := box27686_20_gram257_rightRows.map Grid.ofRows
private theorem box27686_20_gram257_right_eq : splitChild? row27686Orientation.signs box27686_20_gram257_run0 0 0 1 10 (70221029188514) true = box27686_20_gram257_right := by decide +kernel

private theorem box27686_20_gram258_run : box27686_20_gram257_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram257_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram257_left

private def box27686_20_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_left 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram258_left : Option (Grid 12) := box27686_20_gram258_leftRows.map Grid.ofRows
private theorem box27686_20_gram258_left_eq : splitChild? row27686Orientation.signs box27686_20_gram257_left 0 0 3 7 (-53692747327481) false = box27686_20_gram258_left := by decide +kernel

private def box27686_20_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_left 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram258_right : Option (Grid 12) := box27686_20_gram258_rightRows.map Grid.ofRows
private theorem box27686_20_gram258_right_eq : splitChild? row27686Orientation.signs box27686_20_gram257_left 0 0 3 7 (-53692747327481) true = box27686_20_gram258_right := by decide +kernel

private def box27686_20_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram258_left.bind (run row27686Orientation.signs 13 0x10323271732121303210217332702130321021a7a27370323270))).map Grid.toRows)
private def box27686_20_gram259_run0 : Option (Grid 12) := box27686_20_gram259_run0Rows.map Grid.ofRows
private theorem box27686_20_gram259_run0_eq : (box27686_20_gram258_left.bind (run row27686Orientation.signs 13 0x10323271732121303210217332702130321021a7a27370323270)) = box27686_20_gram259_run0 := by decide +kernel

private theorem box27686_20_gram259_run : box27686_20_gram258_left.bind (run row27686Orientation.signs 13 0x10323271732121303210217332702130321021a7a27370323270) = box27686_20_gram259_run0 :=
  box27686_20_gram259_run0_eq

def box27686_20_gram259 : Tree 12 := .close 13 0x10323271732121303210217332702130321021a7a27370323270
private theorem box27686_20_gram259_checked : box27686_20_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram259_run (by decide +kernel)

private def box27686_20_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram258_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270))).map Grid.toRows)
private def box27686_20_gram260_run0 : Option (Grid 12) := box27686_20_gram260_run0Rows.map Grid.ofRows
private theorem box27686_20_gram260_run0_eq : (box27686_20_gram258_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270)) = box27686_20_gram260_run0 := by decide +kernel

private theorem box27686_20_gram260_run : box27686_20_gram258_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270) = box27686_20_gram260_run0 :=
  box27686_20_gram260_run0_eq

def box27686_20_gram260 : Tree 12 := .close 13 0x7321213032102173327173212130321021732130321021733270
private theorem box27686_20_gram260_checked : box27686_20_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram260_run (by decide +kernel)

def box27686_20_gram258 : Tree 12 := .split 0 0x0 3 7 (-53692747327481) box27686_20_gram259 box27686_20_gram260
private theorem box27686_20_gram258_checked : box27686_20_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram257_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram258_run box27686_20_gram258_left_eq box27686_20_gram258_right_eq box27686_20_gram259_checked box27686_20_gram260_checked

private theorem box27686_20_gram261_run : box27686_20_gram257_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram257_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram257_right

private def box27686_20_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_right 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram261_left : Option (Grid 12) := box27686_20_gram261_leftRows.map Grid.ofRows
private theorem box27686_20_gram261_left_eq : splitChild? row27686Orientation.signs box27686_20_gram257_right 0 0 3 7 (-53692747327481) false = box27686_20_gram261_left := by decide +kernel

private def box27686_20_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram257_right 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram261_right : Option (Grid 12) := box27686_20_gram261_rightRows.map Grid.ofRows
private theorem box27686_20_gram261_right_eq : splitChild? row27686Orientation.signs box27686_20_gram257_right 0 0 3 7 (-53692747327481) true = box27686_20_gram261_right := by decide +kernel

private def box27686_20_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram261_left.bind (run row27686Orientation.signs 11 0x10323271732121303210217332702130703270313270))).map Grid.toRows)
private def box27686_20_gram262_run0 : Option (Grid 12) := box27686_20_gram262_run0Rows.map Grid.ofRows
private theorem box27686_20_gram262_run0_eq : (box27686_20_gram261_left.bind (run row27686Orientation.signs 11 0x10323271732121303210217332702130703270313270)) = box27686_20_gram262_run0 := by decide +kernel

private theorem box27686_20_gram262_run : box27686_20_gram261_left.bind (run row27686Orientation.signs 11 0x10323271732121303210217332702130703270313270) = box27686_20_gram262_run0 :=
  box27686_20_gram262_run0_eq

def box27686_20_gram262 : Tree 12 := .close 11 0x10323271732121303210217332702130703270313270
private theorem box27686_20_gram262_checked : box27686_20_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram262_run (by decide +kernel)

private def box27686_20_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram261_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270))).map Grid.toRows)
private def box27686_20_gram263_run0 : Option (Grid 12) := box27686_20_gram263_run0Rows.map Grid.ofRows
private theorem box27686_20_gram263_run0_eq : (box27686_20_gram261_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270)) = box27686_20_gram263_run0 := by decide +kernel

private theorem box27686_20_gram263_run : box27686_20_gram261_right.bind (run row27686Orientation.signs 13 0x7321213032102173327173212130321021732130321021733270) = box27686_20_gram263_run0 :=
  box27686_20_gram263_run0_eq

def box27686_20_gram263 : Tree 12 := .close 13 0x7321213032102173327173212130321021732130321021733270
private theorem box27686_20_gram263_checked : box27686_20_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram263_run (by decide +kernel)

def box27686_20_gram261 : Tree 12 := .split 0 0x0 3 7 (-53692747327481) box27686_20_gram262 box27686_20_gram263
private theorem box27686_20_gram261_checked : box27686_20_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram257_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram261_run box27686_20_gram261_left_eq box27686_20_gram261_right_eq box27686_20_gram262_checked box27686_20_gram263_checked

def box27686_20_gram257 : Tree 12 := .split 4 0x2130703232707031 1 10 (70221029188514) box27686_20_gram258 box27686_20_gram261
private theorem box27686_20_gram257_checked : box27686_20_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram257_run box27686_20_gram257_left_eq box27686_20_gram257_right_eq box27686_20_gram258_checked box27686_20_gram261_checked

def box27686_20_gram237 : Tree 12 := .split 0 0x0 1 7 (-70221029188515) box27686_20_gram238 box27686_20_gram257
theorem box27686_20_gram237_checked : box27686_20_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram237_run box27686_20_gram237_left_eq box27686_20_gram237_right_eq box27686_20_gram238_checked box27686_20_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
