module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram237_run : box27686_19_gram236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram236_left

private def box27686_19_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram236_left 0 0 1 7 (-69766550867537) false).map Grid.toRows)
private def box27686_19_gram237_left : Option (Grid 12) := box27686_19_gram237_leftRows.map Grid.ofRows
private theorem box27686_19_gram237_left_eq : splitChild? row27686Orientation.signs box27686_19_gram236_left 0 0 1 7 (-69766550867537) false = box27686_19_gram237_left := by decide +kernel

private def box27686_19_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram236_left 0 0 1 7 (-69766550867537) true).map Grid.toRows)
private def box27686_19_gram237_right : Option (Grid 12) := box27686_19_gram237_rightRows.map Grid.ofRows
private theorem box27686_19_gram237_right_eq : splitChild? row27686Orientation.signs box27686_19_gram236_left 0 0 1 7 (-69766550867537) true = box27686_19_gram237_right := by decide +kernel

private theorem box27686_19_gram238_run : box27686_19_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram237_left

private def box27686_19_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram237_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram238_left : Option (Grid 12) := box27686_19_gram238_leftRows.map Grid.ofRows
private theorem box27686_19_gram238_left_eq : splitChild? row27686Orientation.signs box27686_19_gram237_left 0 0 1 10 (69766550867536) false = box27686_19_gram238_left := by decide +kernel

private def box27686_19_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram237_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram238_right : Option (Grid 12) := box27686_19_gram238_rightRows.map Grid.ofRows
private theorem box27686_19_gram238_right_eq : splitChild? row27686Orientation.signs box27686_19_gram237_left 0 0 1 10 (69766550867536) true = box27686_19_gram238_right := by decide +kernel

private theorem box27686_19_gram239_run : box27686_19_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram238_left

private def box27686_19_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram238_left 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram239_left : Option (Grid 12) := box27686_19_gram239_leftRows.map Grid.ofRows
private theorem box27686_19_gram239_left_eq : splitChild? row27686Orientation.signs box27686_19_gram238_left 0 0 3 7 (-54195792629854) false = box27686_19_gram239_left := by decide +kernel

private def box27686_19_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram238_left 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram239_right : Option (Grid 12) := box27686_19_gram239_rightRows.map Grid.ofRows
private theorem box27686_19_gram239_right_eq : splitChild? row27686Orientation.signs box27686_19_gram238_left 0 0 3 7 (-54195792629854) true = box27686_19_gram239_right := by decide +kernel

private def box27686_19_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram239_left.bind (run row27686Orientation.signs 27 0x3174437143919174978398319174978387a19831917497839831817387a1817387a1817387a1817387a187a3a3717341439191749731))).map Grid.toRows)
private def box27686_19_gram240_run0 : Option (Grid 12) := box27686_19_gram240_run0Rows.map Grid.ofRows
private theorem box27686_19_gram240_run0_eq : (box27686_19_gram239_left.bind (run row27686Orientation.signs 27 0x3174437143919174978398319174978387a19831917497839831817387a1817387a1817387a1817387a187a3a3717341439191749731)) = box27686_19_gram240_run0 := by decide +kernel

private theorem box27686_19_gram240_run : box27686_19_gram239_left.bind (run row27686Orientation.signs 27 0x3174437143919174978398319174978387a19831917497839831817387a1817387a1817387a1817387a187a3a3717341439191749731) = box27686_19_gram240_run0 :=
  box27686_19_gram240_run0_eq

def box27686_19_gram240 : Tree 12 := .close 27 0x3174437143919174978398319174978387a19831917497839831817387a1817387a1817387a1817387a187a3a3717341439191749731
private theorem box27686_19_gram240_checked : box27686_19_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram240_run (by decide +kernel)

private theorem box27686_19_gram241_run : box27686_19_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram239_right

private def box27686_19_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram239_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram241_left : Option (Grid 12) := box27686_19_gram241_leftRows.map Grid.ofRows
private theorem box27686_19_gram241_left_eq : splitChild? row27686Orientation.signs box27686_19_gram239_right 0 0 1 7 (-92719166090921) false = box27686_19_gram241_left := by decide +kernel

private def box27686_19_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram239_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram241_right : Option (Grid 12) := box27686_19_gram241_rightRows.map Grid.ofRows
private theorem box27686_19_gram241_right_eq : splitChild? row27686Orientation.signs box27686_19_gram239_right 0 0 1 7 (-92719166090921) true = box27686_19_gram241_right := by decide +kernel

private def box27686_19_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram241_left.bind (run row27686Orientation.signs 4 0x917487a3a3719731))).map Grid.toRows)
private def box27686_19_gram242_run0 : Option (Grid 12) := box27686_19_gram242_run0Rows.map Grid.ofRows
private theorem box27686_19_gram242_run0_eq : (box27686_19_gram241_left.bind (run row27686Orientation.signs 4 0x917487a3a3719731)) = box27686_19_gram242_run0 := by decide +kernel

private theorem box27686_19_gram242_run : box27686_19_gram241_left.bind (run row27686Orientation.signs 4 0x917487a3a3719731) = box27686_19_gram242_run0 :=
  box27686_19_gram242_run0_eq

private def box27686_19_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram242_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram242_left : Option (Grid 12) := box27686_19_gram242_leftRows.map Grid.ofRows
private theorem box27686_19_gram242_left_eq : splitChild? row27686Orientation.signs box27686_19_gram242_run0 0 0 1 10 (46813935644152) false = box27686_19_gram242_left := by decide +kernel

private def box27686_19_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram242_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram242_right : Option (Grid 12) := box27686_19_gram242_rightRows.map Grid.ofRows
private theorem box27686_19_gram242_right_eq : splitChild? row27686Orientation.signs box27686_19_gram242_run0 0 0 1 10 (46813935644152) true = box27686_19_gram242_right := by decide +kernel

private def box27686_19_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram242_left.bind (run row27686Orientation.signs 9 0x8174849398714371974143a787a1a471a371))).map Grid.toRows)
private def box27686_19_gram243_run0 : Option (Grid 12) := box27686_19_gram243_run0Rows.map Grid.ofRows
private theorem box27686_19_gram243_run0_eq : (box27686_19_gram242_left.bind (run row27686Orientation.signs 9 0x8174849398714371974143a787a1a471a371)) = box27686_19_gram243_run0 := by decide +kernel

private theorem box27686_19_gram243_run : box27686_19_gram242_left.bind (run row27686Orientation.signs 9 0x8174849398714371974143a787a1a471a371) = box27686_19_gram243_run0 :=
  box27686_19_gram243_run0_eq

def box27686_19_gram243 : Tree 12 := .close 9 0x8174849398714371974143a787a1a471a371
private theorem box27686_19_gram243_checked : box27686_19_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram243_run (by decide +kernel)

private def box27686_19_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram242_right.bind (run row27686Orientation.signs 12 0x8174849387a1987143714375817387a175a154a1a4719741))).map Grid.toRows)
private def box27686_19_gram244_run0 : Option (Grid 12) := box27686_19_gram244_run0Rows.map Grid.ofRows
private theorem box27686_19_gram244_run0_eq : (box27686_19_gram242_right.bind (run row27686Orientation.signs 12 0x8174849387a1987143714375817387a175a154a1a4719741)) = box27686_19_gram244_run0 := by decide +kernel

private theorem box27686_19_gram244_run : box27686_19_gram242_right.bind (run row27686Orientation.signs 12 0x8174849387a1987143714375817387a175a154a1a4719741) = box27686_19_gram244_run0 :=
  box27686_19_gram244_run0_eq

def box27686_19_gram244 : Tree 12 := .close 12 0x8174849387a1987143714375817387a175a154a1a4719741
private theorem box27686_19_gram244_checked : box27686_19_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram244_run (by decide +kernel)

def box27686_19_gram242 : Tree 12 := .split 4 0x917487a3a3719731 1 10 (46813935644152) box27686_19_gram243 box27686_19_gram244
private theorem box27686_19_gram242_checked : box27686_19_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram242_run box27686_19_gram242_left_eq box27686_19_gram242_right_eq box27686_19_gram243_checked box27686_19_gram244_checked

private def box27686_19_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram241_right.bind (run row27686Orientation.signs 11 0x3174437143919174978398719741917487a197318731))).map Grid.toRows)
private def box27686_19_gram245_run0 : Option (Grid 12) := box27686_19_gram245_run0Rows.map Grid.ofRows
private theorem box27686_19_gram245_run0_eq : (box27686_19_gram241_right.bind (run row27686Orientation.signs 11 0x3174437143919174978398719741917487a197318731)) = box27686_19_gram245_run0 := by decide +kernel

private theorem box27686_19_gram245_run : box27686_19_gram241_right.bind (run row27686Orientation.signs 11 0x3174437143919174978398719741917487a197318731) = box27686_19_gram245_run0 :=
  box27686_19_gram245_run0_eq

def box27686_19_gram245 : Tree 12 := .close 11 0x3174437143919174978398719741917487a197318731
private theorem box27686_19_gram245_checked : box27686_19_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram245_run (by decide +kernel)

def box27686_19_gram241 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram242 box27686_19_gram245
private theorem box27686_19_gram241_checked : box27686_19_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram241_run box27686_19_gram241_left_eq box27686_19_gram241_right_eq box27686_19_gram242_checked box27686_19_gram245_checked

def box27686_19_gram239 : Tree 12 := .split 0 0x0 3 7 (-54195792629854) box27686_19_gram240 box27686_19_gram241
private theorem box27686_19_gram239_checked : box27686_19_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram239_run box27686_19_gram239_left_eq box27686_19_gram239_right_eq box27686_19_gram240_checked box27686_19_gram241_checked

private def box27686_19_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram238_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_19_gram246_run0 : Option (Grid 12) := box27686_19_gram246_run0Rows.map Grid.ofRows
private theorem box27686_19_gram246_run0_eq : (box27686_19_gram238_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_19_gram246_run0 := by decide +kernel

private theorem box27686_19_gram246_run : box27686_19_gram238_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_19_gram246_run0 :=
  box27686_19_gram246_run0_eq

private def box27686_19_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram246_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram246_left : Option (Grid 12) := box27686_19_gram246_leftRows.map Grid.ofRows
private theorem box27686_19_gram246_left_eq : splitChild? row27686Orientation.signs box27686_19_gram246_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram246_left := by decide +kernel

private def box27686_19_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram246_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram246_right : Option (Grid 12) := box27686_19_gram246_rightRows.map Grid.ofRows
private theorem box27686_19_gram246_right_eq : splitChild? row27686Orientation.signs box27686_19_gram246_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram246_right := by decide +kernel

private def box27686_19_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram246_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_19_gram247_run0 : Option (Grid 12) := box27686_19_gram247_run0Rows.map Grid.ofRows
private theorem box27686_19_gram247_run0_eq : (box27686_19_gram246_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_19_gram247_run0 := by decide +kernel

private theorem box27686_19_gram247_run : box27686_19_gram246_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_19_gram247_run0 :=
  box27686_19_gram247_run0_eq

private def box27686_19_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram247_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram247_left : Option (Grid 12) := box27686_19_gram247_leftRows.map Grid.ofRows
private theorem box27686_19_gram247_left_eq : splitChild? row27686Orientation.signs box27686_19_gram247_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram247_left := by decide +kernel

private def box27686_19_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram247_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram247_right : Option (Grid 12) := box27686_19_gram247_rightRows.map Grid.ofRows
private theorem box27686_19_gram247_right_eq : splitChild? row27686Orientation.signs box27686_19_gram247_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram247_right := by decide +kernel

private def box27686_19_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram247_left.bind (run row27686Orientation.signs 1 0x7431))).map Grid.toRows)
private def box27686_19_gram248_run0 : Option (Grid 12) := box27686_19_gram248_run0Rows.map Grid.ofRows
private theorem box27686_19_gram248_run0_eq : (box27686_19_gram247_left.bind (run row27686Orientation.signs 1 0x7431)) = box27686_19_gram248_run0 := by decide +kernel

private theorem box27686_19_gram248_run : box27686_19_gram247_left.bind (run row27686Orientation.signs 1 0x7431) = box27686_19_gram248_run0 :=
  box27686_19_gram248_run0_eq

def box27686_19_gram248 : Tree 12 := .close 1 0x7431
private theorem box27686_19_gram248_checked : box27686_19_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram247_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram248_run (by decide +kernel)

private def box27686_19_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram247_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_19_gram249_run0 : Option (Grid 12) := box27686_19_gram249_run0Rows.map Grid.ofRows
private theorem box27686_19_gram249_run0_eq : (box27686_19_gram247_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_19_gram249_run0 := by decide +kernel

private theorem box27686_19_gram249_run : box27686_19_gram247_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_19_gram249_run0 :=
  box27686_19_gram249_run0_eq

def box27686_19_gram249 : Tree 12 := .close 1 0x7341
private theorem box27686_19_gram249_checked : box27686_19_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram249_run (by decide +kernel)

def box27686_19_gram247 : Tree 12 := .split 3 0x439191749731 1 7 (-92719166090921) box27686_19_gram248 box27686_19_gram249
private theorem box27686_19_gram247_checked : box27686_19_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram247_run box27686_19_gram247_left_eq box27686_19_gram247_right_eq box27686_19_gram248_checked box27686_19_gram249_checked

private theorem box27686_19_gram250_run : box27686_19_gram246_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram246_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram246_right

private def box27686_19_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram246_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram250_left : Option (Grid 12) := box27686_19_gram250_leftRows.map Grid.ofRows
private theorem box27686_19_gram250_left_eq : splitChild? row27686Orientation.signs box27686_19_gram246_right 0 0 1 7 (-92719166090921) false = box27686_19_gram250_left := by decide +kernel

private def box27686_19_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram246_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram250_right : Option (Grid 12) := box27686_19_gram250_rightRows.map Grid.ofRows
private theorem box27686_19_gram250_right_eq : splitChild? row27686Orientation.signs box27686_19_gram246_right 0 0 1 7 (-92719166090921) true = box27686_19_gram250_right := by decide +kernel

private def box27686_19_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram250_left.bind (run row27686Orientation.signs 17 0x87939831974091737031974087a3a371974173417031403191434371437575a35471))).map Grid.toRows)
private def box27686_19_gram251_run0 : Option (Grid 12) := box27686_19_gram251_run0Rows.map Grid.ofRows
private theorem box27686_19_gram251_run0_eq : (box27686_19_gram250_left.bind (run row27686Orientation.signs 17 0x87939831974091737031974087a3a371974173417031403191434371437575a35471)) = box27686_19_gram251_run0 := by decide +kernel

private theorem box27686_19_gram251_run : box27686_19_gram250_left.bind (run row27686Orientation.signs 17 0x87939831974091737031974087a3a371974173417031403191434371437575a35471) = box27686_19_gram251_run0 :=
  box27686_19_gram251_run0_eq

private def box27686_19_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram251_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram251_left : Option (Grid 12) := box27686_19_gram251_leftRows.map Grid.ofRows
private theorem box27686_19_gram251_left_eq : splitChild? row27686Orientation.signs box27686_19_gram251_run0 0 0 1 10 (92719166090920) false = box27686_19_gram251_left := by decide +kernel

private def box27686_19_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram251_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram251_right : Option (Grid 12) := box27686_19_gram251_rightRows.map Grid.ofRows
private theorem box27686_19_gram251_right_eq : splitChild? row27686Orientation.signs box27686_19_gram251_run0 0 0 1 10 (92719166090920) true = box27686_19_gram251_right := by decide +kernel

private def box27686_19_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram251_left.bind (run row27686Orientation.signs 4 0x81748493987387a1))).map Grid.toRows)
private def box27686_19_gram252_run0 : Option (Grid 12) := box27686_19_gram252_run0Rows.map Grid.ofRows
private theorem box27686_19_gram252_run0_eq : (box27686_19_gram251_left.bind (run row27686Orientation.signs 4 0x81748493987387a1)) = box27686_19_gram252_run0 := by decide +kernel

private theorem box27686_19_gram252_run : box27686_19_gram251_left.bind (run row27686Orientation.signs 4 0x81748493987387a1) = box27686_19_gram252_run0 :=
  box27686_19_gram252_run0_eq

def box27686_19_gram252 : Tree 12 := .close 4 0x81748493987387a1
private theorem box27686_19_gram252_checked : box27686_19_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram252_run (by decide +kernel)

private def box27686_19_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram251_right.bind (run row27686Orientation.signs 9 0x73a88793987387a1a3419783817387a1a471))).map Grid.toRows)
private def box27686_19_gram253_run0 : Option (Grid 12) := box27686_19_gram253_run0Rows.map Grid.ofRows
private theorem box27686_19_gram253_run0_eq : (box27686_19_gram251_right.bind (run row27686Orientation.signs 9 0x73a88793987387a1a3419783817387a1a471)) = box27686_19_gram253_run0 := by decide +kernel

private theorem box27686_19_gram253_run : box27686_19_gram251_right.bind (run row27686Orientation.signs 9 0x73a88793987387a1a3419783817387a1a471) = box27686_19_gram253_run0 :=
  box27686_19_gram253_run0_eq

def box27686_19_gram253 : Tree 12 := .close 9 0x73a88793987387a1a3419783817387a1a471
private theorem box27686_19_gram253_checked : box27686_19_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram253_run (by decide +kernel)

def box27686_19_gram251 : Tree 12 := .split 17 0x87939831974091737031974087a3a371974173417031403191434371437575a35471 1 10 (92719166090920) box27686_19_gram252 box27686_19_gram253
private theorem box27686_19_gram251_checked : box27686_19_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram251_run box27686_19_gram251_left_eq box27686_19_gram251_right_eq box27686_19_gram252_checked box27686_19_gram253_checked

private def box27686_19_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram250_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371))).map Grid.toRows)
private def box27686_19_gram254_run0 : Option (Grid 12) := box27686_19_gram254_run0Rows.map Grid.ofRows
private theorem box27686_19_gram254_run0_eq : (box27686_19_gram250_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371)) = box27686_19_gram254_run0 := by decide +kernel

private theorem box27686_19_gram254_run : box27686_19_gram250_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371) = box27686_19_gram254_run0 :=
  box27686_19_gram254_run0_eq

def box27686_19_gram254 : Tree 12 := .close 6 0x31744371734143a7a471a371
private theorem box27686_19_gram254_checked : box27686_19_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram250_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram254_run (by decide +kernel)

def box27686_19_gram250 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram251 box27686_19_gram254
private theorem box27686_19_gram250_checked : box27686_19_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram250_run box27686_19_gram250_left_eq box27686_19_gram250_right_eq box27686_19_gram251_checked box27686_19_gram254_checked

def box27686_19_gram246 : Tree 12 := .split 1 0x75a1 3 7 (-54195792629854) box27686_19_gram247 box27686_19_gram250
private theorem box27686_19_gram246_checked : box27686_19_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram246_run box27686_19_gram246_left_eq box27686_19_gram246_right_eq box27686_19_gram247_checked box27686_19_gram250_checked

def box27686_19_gram238 : Tree 12 := .split 0 0x0 1 10 (69766550867536) box27686_19_gram239 box27686_19_gram246
private theorem box27686_19_gram238_checked : box27686_19_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram238_run box27686_19_gram238_left_eq box27686_19_gram238_right_eq box27686_19_gram239_checked box27686_19_gram246_checked

private def box27686_19_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_19_gram255_run0 : Option (Grid 12) := box27686_19_gram255_run0Rows.map Grid.ofRows
private theorem box27686_19_gram255_run0_eq : (box27686_19_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_19_gram255_run0 := by decide +kernel

private theorem box27686_19_gram255_run : box27686_19_gram237_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_19_gram255_run0 :=
  box27686_19_gram255_run0_eq

private def box27686_19_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram255_left : Option (Grid 12) := box27686_19_gram255_leftRows.map Grid.ofRows
private theorem box27686_19_gram255_left_eq : splitChild? row27686Orientation.signs box27686_19_gram255_run0 0 0 1 10 (69766550867536) false = box27686_19_gram255_left := by decide +kernel

private def box27686_19_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram255_right : Option (Grid 12) := box27686_19_gram255_rightRows.map Grid.ofRows
private theorem box27686_19_gram255_right_eq : splitChild? row27686Orientation.signs box27686_19_gram255_run0 0 0 1 10 (69766550867536) true = box27686_19_gram255_right := by decide +kernel

private theorem box27686_19_gram256_run : box27686_19_gram255_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram255_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram255_left

private def box27686_19_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_left 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram256_left : Option (Grid 12) := box27686_19_gram256_leftRows.map Grid.ofRows
private theorem box27686_19_gram256_left_eq : splitChild? row27686Orientation.signs box27686_19_gram255_left 0 0 3 7 (-54195792629854) false = box27686_19_gram256_left := by decide +kernel

private def box27686_19_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_left 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram256_right : Option (Grid 12) := box27686_19_gram256_rightRows.map Grid.ofRows
private theorem box27686_19_gram256_right_eq : splitChild? row27686Orientation.signs box27686_19_gram255_left 0 0 3 7 (-54195792629854) true = box27686_19_gram256_right := by decide +kernel

private def box27686_19_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram256_left.bind (run row27686Orientation.signs 13 0x3271732121303210217332702130321021a7a273703270313270))).map Grid.toRows)
private def box27686_19_gram257_run0 : Option (Grid 12) := box27686_19_gram257_run0Rows.map Grid.ofRows
private theorem box27686_19_gram257_run0_eq : (box27686_19_gram256_left.bind (run row27686Orientation.signs 13 0x3271732121303210217332702130321021a7a273703270313270)) = box27686_19_gram257_run0 := by decide +kernel

private theorem box27686_19_gram257_run : box27686_19_gram256_left.bind (run row27686Orientation.signs 13 0x3271732121303210217332702130321021a7a273703270313270) = box27686_19_gram257_run0 :=
  box27686_19_gram257_run0_eq

def box27686_19_gram257 : Tree 12 := .close 13 0x3271732121303210217332702130321021a7a273703270313270
private theorem box27686_19_gram257_checked : box27686_19_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram257_run (by decide +kernel)

private def box27686_19_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram256_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270))).map Grid.toRows)
private def box27686_19_gram258_run0 : Option (Grid 12) := box27686_19_gram258_run0Rows.map Grid.ofRows
private theorem box27686_19_gram258_run0_eq : (box27686_19_gram256_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270)) = box27686_19_gram258_run0 := by decide +kernel

private theorem box27686_19_gram258_run : box27686_19_gram256_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270) = box27686_19_gram258_run0 :=
  box27686_19_gram258_run0_eq

def box27686_19_gram258 : Tree 12 := .close 12 0x312021733271732121303210217332712130321021733270
private theorem box27686_19_gram258_checked : box27686_19_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram258_run (by decide +kernel)

def box27686_19_gram256 : Tree 12 := .split 0 0x0 3 7 (-54195792629854) box27686_19_gram257 box27686_19_gram258
private theorem box27686_19_gram256_checked : box27686_19_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram256_run box27686_19_gram256_left_eq box27686_19_gram256_right_eq box27686_19_gram257_checked box27686_19_gram258_checked

private theorem box27686_19_gram259_run : box27686_19_gram255_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram255_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram255_right

private def box27686_19_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_right 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram259_left : Option (Grid 12) := box27686_19_gram259_leftRows.map Grid.ofRows
private theorem box27686_19_gram259_left_eq : splitChild? row27686Orientation.signs box27686_19_gram255_right 0 0 3 7 (-54195792629854) false = box27686_19_gram259_left := by decide +kernel

private def box27686_19_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram255_right 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram259_right : Option (Grid 12) := box27686_19_gram259_rightRows.map Grid.ofRows
private theorem box27686_19_gram259_right_eq : splitChild? row27686Orientation.signs box27686_19_gram255_right 0 0 3 7 (-54195792629854) true = box27686_19_gram259_right := by decide +kernel

private def box27686_19_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram259_left.bind (run row27686Orientation.signs 10 0x1032327173212130321021733270213070323270))).map Grid.toRows)
private def box27686_19_gram260_run0 : Option (Grid 12) := box27686_19_gram260_run0Rows.map Grid.ofRows
private theorem box27686_19_gram260_run0_eq : (box27686_19_gram259_left.bind (run row27686Orientation.signs 10 0x1032327173212130321021733270213070323270)) = box27686_19_gram260_run0 := by decide +kernel

private theorem box27686_19_gram260_run : box27686_19_gram259_left.bind (run row27686Orientation.signs 10 0x1032327173212130321021733270213070323270) = box27686_19_gram260_run0 :=
  box27686_19_gram260_run0_eq

def box27686_19_gram260 : Tree 12 := .close 10 0x1032327173212130321021733270213070323270
private theorem box27686_19_gram260_checked : box27686_19_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram259_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram260_run (by decide +kernel)

private def box27686_19_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram259_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270))).map Grid.toRows)
private def box27686_19_gram261_run0 : Option (Grid 12) := box27686_19_gram261_run0Rows.map Grid.ofRows
private theorem box27686_19_gram261_run0_eq : (box27686_19_gram259_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270)) = box27686_19_gram261_run0 := by decide +kernel

private theorem box27686_19_gram261_run : box27686_19_gram259_right.bind (run row27686Orientation.signs 12 0x312021733271732121303210217332712130321021733270) = box27686_19_gram261_run0 :=
  box27686_19_gram261_run0_eq

def box27686_19_gram261 : Tree 12 := .close 12 0x312021733271732121303210217332712130321021733270
private theorem box27686_19_gram261_checked : box27686_19_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram259_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram261_run (by decide +kernel)

def box27686_19_gram259 : Tree 12 := .split 0 0x0 3 7 (-54195792629854) box27686_19_gram260 box27686_19_gram261
private theorem box27686_19_gram259_checked : box27686_19_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram259_run box27686_19_gram259_left_eq box27686_19_gram259_right_eq box27686_19_gram260_checked box27686_19_gram261_checked

def box27686_19_gram255 : Tree 12 := .split 4 0x2130703232707031 1 10 (69766550867536) box27686_19_gram256 box27686_19_gram259
private theorem box27686_19_gram255_checked : box27686_19_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram255_run box27686_19_gram255_left_eq box27686_19_gram255_right_eq box27686_19_gram256_checked box27686_19_gram259_checked

def box27686_19_gram237 : Tree 12 := .split 0 0x0 1 7 (-69766550867537) box27686_19_gram238 box27686_19_gram255
theorem box27686_19_gram237_checked : box27686_19_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram237_run box27686_19_gram237_left_eq box27686_19_gram237_right_eq box27686_19_gram238_checked box27686_19_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
