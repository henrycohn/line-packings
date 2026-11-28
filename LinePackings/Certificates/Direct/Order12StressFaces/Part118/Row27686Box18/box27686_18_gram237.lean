module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram237_run : box27686_18_gram236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram236_left

private def box27686_18_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram236_left 0 0 1 7 (-69312436210029) false).map Grid.toRows)
private def box27686_18_gram237_left : Option (Grid 12) := box27686_18_gram237_leftRows.map Grid.ofRows
private theorem box27686_18_gram237_left_eq : splitChild? row27686Orientation.signs box27686_18_gram236_left 0 0 1 7 (-69312436210029) false = box27686_18_gram237_left := by decide +kernel

private def box27686_18_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram236_left 0 0 1 7 (-69312436210029) true).map Grid.toRows)
private def box27686_18_gram237_right : Option (Grid 12) := box27686_18_gram237_rightRows.map Grid.ofRows
private theorem box27686_18_gram237_right_eq : splitChild? row27686Orientation.signs box27686_18_gram236_left 0 0 1 7 (-69312436210029) true = box27686_18_gram237_right := by decide +kernel

private theorem box27686_18_gram238_run : box27686_18_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram237_left

private def box27686_18_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram237_left 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram238_left : Option (Grid 12) := box27686_18_gram238_leftRows.map Grid.ofRows
private theorem box27686_18_gram238_left_eq : splitChild? row27686Orientation.signs box27686_18_gram237_left 0 0 1 10 (69312436210029) false = box27686_18_gram238_left := by decide +kernel

private def box27686_18_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram237_left 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram238_right : Option (Grid 12) := box27686_18_gram238_rightRows.map Grid.ofRows
private theorem box27686_18_gram238_right_eq : splitChild? row27686Orientation.signs box27686_18_gram237_left 0 0 1 10 (69312436210029) true = box27686_18_gram238_right := by decide +kernel

private theorem box27686_18_gram239_run : box27686_18_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram238_left

private def box27686_18_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram238_left 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram239_left : Option (Grid 12) := box27686_18_gram239_leftRows.map Grid.ofRows
private theorem box27686_18_gram239_left_eq : splitChild? row27686Orientation.signs box27686_18_gram238_left 0 0 3 7 (-54697365799326) false = box27686_18_gram239_left := by decide +kernel

private def box27686_18_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram238_left 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram239_right : Option (Grid 12) := box27686_18_gram239_rightRows.map Grid.ofRows
private theorem box27686_18_gram239_right_eq : splitChild? row27686Orientation.signs box27686_18_gram238_left 0 0 3 7 (-54697365799326) true = box27686_18_gram239_right := by decide +kernel

private def box27686_18_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram239_left.bind (run row27686Orientation.signs 15 0x317443714391917497839831817387a1817373414391917487a197318731))).map Grid.toRows)
private def box27686_18_gram240_run0 : Option (Grid 12) := box27686_18_gram240_run0Rows.map Grid.ofRows
private theorem box27686_18_gram240_run0_eq : (box27686_18_gram239_left.bind (run row27686Orientation.signs 15 0x317443714391917497839831817387a1817373414391917487a197318731)) = box27686_18_gram240_run0 := by decide +kernel

private theorem box27686_18_gram240_run : box27686_18_gram239_left.bind (run row27686Orientation.signs 15 0x317443714391917497839831817387a1817373414391917487a197318731) = box27686_18_gram240_run0 :=
  box27686_18_gram240_run0_eq

def box27686_18_gram240 : Tree 12 := .close 15 0x317443714391917497839831817387a1817373414391917487a197318731
private theorem box27686_18_gram240_checked : box27686_18_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram240_run (by decide +kernel)

private theorem box27686_18_gram241_run : box27686_18_gram239_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram239_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram239_right

private def box27686_18_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram239_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram241_left : Option (Grid 12) := box27686_18_gram241_leftRows.map Grid.ofRows
private theorem box27686_18_gram241_left_eq : splitChild? row27686Orientation.signs box27686_18_gram239_right 0 0 1 7 (-92309950884087) false = box27686_18_gram241_left := by decide +kernel

private def box27686_18_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram239_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram241_right : Option (Grid 12) := box27686_18_gram241_rightRows.map Grid.ofRows
private theorem box27686_18_gram241_right_eq : splitChild? row27686Orientation.signs box27686_18_gram239_right 0 0 1 7 (-92309950884087) true = box27686_18_gram241_right := by decide +kernel

private def box27686_18_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram241_left.bind (run row27686Orientation.signs 10 0x7143734143714391917397419173974191749731))).map Grid.toRows)
private def box27686_18_gram242_run0 : Option (Grid 12) := box27686_18_gram242_run0Rows.map Grid.ofRows
private theorem box27686_18_gram242_run0_eq : (box27686_18_gram241_left.bind (run row27686Orientation.signs 10 0x7143734143714391917397419173974191749731)) = box27686_18_gram242_run0 := by decide +kernel

private theorem box27686_18_gram242_run : box27686_18_gram241_left.bind (run row27686Orientation.signs 10 0x7143734143714391917397419173974191749731) = box27686_18_gram242_run0 :=
  box27686_18_gram242_run0_eq

def box27686_18_gram242 : Tree 12 := .close 10 0x7143734143714391917397419173974191749731
private theorem box27686_18_gram242_checked : box27686_18_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram241_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram242_run (by decide +kernel)

private def box27686_18_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram241_right.bind (run row27686Orientation.signs 6 0x317443717341439191749731))).map Grid.toRows)
private def box27686_18_gram243_run0 : Option (Grid 12) := box27686_18_gram243_run0Rows.map Grid.ofRows
private theorem box27686_18_gram243_run0_eq : (box27686_18_gram241_right.bind (run row27686Orientation.signs 6 0x317443717341439191749731)) = box27686_18_gram243_run0 := by decide +kernel

private theorem box27686_18_gram243_run : box27686_18_gram241_right.bind (run row27686Orientation.signs 6 0x317443717341439191749731) = box27686_18_gram243_run0 :=
  box27686_18_gram243_run0_eq

def box27686_18_gram243 : Tree 12 := .close 6 0x317443717341439191749731
private theorem box27686_18_gram243_checked : box27686_18_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram243_run (by decide +kernel)

def box27686_18_gram241 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram242 box27686_18_gram243
private theorem box27686_18_gram241_checked : box27686_18_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram241_run box27686_18_gram241_left_eq box27686_18_gram241_right_eq box27686_18_gram242_checked box27686_18_gram243_checked

def box27686_18_gram239 : Tree 12 := .split 0 0x0 3 7 (-54697365799326) box27686_18_gram240 box27686_18_gram241
private theorem box27686_18_gram239_checked : box27686_18_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram239_run box27686_18_gram239_left_eq box27686_18_gram239_right_eq box27686_18_gram240_checked box27686_18_gram241_checked

private def box27686_18_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram238_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_18_gram244_run0 : Option (Grid 12) := box27686_18_gram244_run0Rows.map Grid.ofRows
private theorem box27686_18_gram244_run0_eq : (box27686_18_gram238_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram244_run0 := by decide +kernel

private theorem box27686_18_gram244_run : box27686_18_gram238_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram244_run0 :=
  box27686_18_gram244_run0_eq

private def box27686_18_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram244_run0 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram244_left : Option (Grid 12) := box27686_18_gram244_leftRows.map Grid.ofRows
private theorem box27686_18_gram244_left_eq : splitChild? row27686Orientation.signs box27686_18_gram244_run0 0 0 3 7 (-54697365799326) false = box27686_18_gram244_left := by decide +kernel

private def box27686_18_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram244_run0 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram244_right : Option (Grid 12) := box27686_18_gram244_rightRows.map Grid.ofRows
private theorem box27686_18_gram244_right_eq : splitChild? row27686Orientation.signs box27686_18_gram244_run0 0 0 3 7 (-54697365799326) true = box27686_18_gram244_right := by decide +kernel

private def box27686_18_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram244_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_18_gram245_run0 : Option (Grid 12) := box27686_18_gram245_run0Rows.map Grid.ofRows
private theorem box27686_18_gram245_run0_eq : (box27686_18_gram244_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_18_gram245_run0 := by decide +kernel

private theorem box27686_18_gram245_run : box27686_18_gram244_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_18_gram245_run0 :=
  box27686_18_gram245_run0_eq

private def box27686_18_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram245_run0 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram245_left : Option (Grid 12) := box27686_18_gram245_leftRows.map Grid.ofRows
private theorem box27686_18_gram245_left_eq : splitChild? row27686Orientation.signs box27686_18_gram245_run0 0 0 1 7 (-92309950884087) false = box27686_18_gram245_left := by decide +kernel

private def box27686_18_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram245_run0 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram245_right : Option (Grid 12) := box27686_18_gram245_rightRows.map Grid.ofRows
private theorem box27686_18_gram245_right_eq : splitChild? row27686Orientation.signs box27686_18_gram245_run0 0 0 1 7 (-92309950884087) true = box27686_18_gram245_right := by decide +kernel

private def box27686_18_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram245_left.bind (run row27686Orientation.signs 1 0x7431))).map Grid.toRows)
private def box27686_18_gram246_run0 : Option (Grid 12) := box27686_18_gram246_run0Rows.map Grid.ofRows
private theorem box27686_18_gram246_run0_eq : (box27686_18_gram245_left.bind (run row27686Orientation.signs 1 0x7431)) = box27686_18_gram246_run0 := by decide +kernel

private theorem box27686_18_gram246_run : box27686_18_gram245_left.bind (run row27686Orientation.signs 1 0x7431) = box27686_18_gram246_run0 :=
  box27686_18_gram246_run0_eq

def box27686_18_gram246 : Tree 12 := .close 1 0x7431
private theorem box27686_18_gram246_checked : box27686_18_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram246_run (by decide +kernel)

private def box27686_18_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram245_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_18_gram247_run0 : Option (Grid 12) := box27686_18_gram247_run0Rows.map Grid.ofRows
private theorem box27686_18_gram247_run0_eq : (box27686_18_gram245_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_18_gram247_run0 := by decide +kernel

private theorem box27686_18_gram247_run : box27686_18_gram245_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_18_gram247_run0 :=
  box27686_18_gram247_run0_eq

def box27686_18_gram247 : Tree 12 := .close 1 0x7341
private theorem box27686_18_gram247_checked : box27686_18_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram247_run (by decide +kernel)

def box27686_18_gram245 : Tree 12 := .split 3 0x439191749731 1 7 (-92309950884087) box27686_18_gram246 box27686_18_gram247
private theorem box27686_18_gram245_checked : box27686_18_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram245_run box27686_18_gram245_left_eq box27686_18_gram245_right_eq box27686_18_gram246_checked box27686_18_gram247_checked

private theorem box27686_18_gram248_run : box27686_18_gram244_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram244_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram244_right

private def box27686_18_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram244_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram248_left : Option (Grid 12) := box27686_18_gram248_leftRows.map Grid.ofRows
private theorem box27686_18_gram248_left_eq : splitChild? row27686Orientation.signs box27686_18_gram244_right 0 0 1 7 (-92309950884087) false = box27686_18_gram248_left := by decide +kernel

private def box27686_18_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram244_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram248_right : Option (Grid 12) := box27686_18_gram248_rightRows.map Grid.ofRows
private theorem box27686_18_gram248_right_eq : splitChild? row27686Orientation.signs box27686_18_gram244_right 0 0 1 7 (-92309950884087) true = box27686_18_gram248_right := by decide +kernel

private def box27686_18_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram248_left.bind (run row27686Orientation.signs 6 0x714373414371437575a35471))).map Grid.toRows)
private def box27686_18_gram249_run0 : Option (Grid 12) := box27686_18_gram249_run0Rows.map Grid.ofRows
private theorem box27686_18_gram249_run0_eq : (box27686_18_gram248_left.bind (run row27686Orientation.signs 6 0x714373414371437575a35471)) = box27686_18_gram249_run0 := by decide +kernel

private theorem box27686_18_gram249_run : box27686_18_gram248_left.bind (run row27686Orientation.signs 6 0x714373414371437575a35471) = box27686_18_gram249_run0 :=
  box27686_18_gram249_run0_eq

def box27686_18_gram249 : Tree 12 := .close 6 0x714373414371437575a35471
private theorem box27686_18_gram249_checked : box27686_18_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram249_run (by decide +kernel)

private def box27686_18_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram248_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371))).map Grid.toRows)
private def box27686_18_gram250_run0 : Option (Grid 12) := box27686_18_gram250_run0Rows.map Grid.ofRows
private theorem box27686_18_gram250_run0_eq : (box27686_18_gram248_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371)) = box27686_18_gram250_run0 := by decide +kernel

private theorem box27686_18_gram250_run : box27686_18_gram248_right.bind (run row27686Orientation.signs 6 0x31744371734143a7a471a371) = box27686_18_gram250_run0 :=
  box27686_18_gram250_run0_eq

def box27686_18_gram250 : Tree 12 := .close 6 0x31744371734143a7a471a371
private theorem box27686_18_gram250_checked : box27686_18_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram250_run (by decide +kernel)

def box27686_18_gram248 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram249 box27686_18_gram250
private theorem box27686_18_gram248_checked : box27686_18_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram244_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram248_run box27686_18_gram248_left_eq box27686_18_gram248_right_eq box27686_18_gram249_checked box27686_18_gram250_checked

def box27686_18_gram244 : Tree 12 := .split 1 0x75a1 3 7 (-54697365799326) box27686_18_gram245 box27686_18_gram248
private theorem box27686_18_gram244_checked : box27686_18_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram244_run box27686_18_gram244_left_eq box27686_18_gram244_right_eq box27686_18_gram245_checked box27686_18_gram248_checked

def box27686_18_gram238 : Tree 12 := .split 0 0x0 1 10 (69312436210029) box27686_18_gram239 box27686_18_gram244
private theorem box27686_18_gram238_checked : box27686_18_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram238_run box27686_18_gram238_left_eq box27686_18_gram238_right_eq box27686_18_gram239_checked box27686_18_gram244_checked

private def box27686_18_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram237_right.bind (run row27686Orientation.signs 5 0x21303270703232707031))).map Grid.toRows)
private def box27686_18_gram251_run0 : Option (Grid 12) := box27686_18_gram251_run0Rows.map Grid.ofRows
private theorem box27686_18_gram251_run0_eq : (box27686_18_gram237_right.bind (run row27686Orientation.signs 5 0x21303270703232707031)) = box27686_18_gram251_run0 := by decide +kernel

private theorem box27686_18_gram251_run : box27686_18_gram237_right.bind (run row27686Orientation.signs 5 0x21303270703232707031) = box27686_18_gram251_run0 :=
  box27686_18_gram251_run0_eq

private def box27686_18_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_run0 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram251_left : Option (Grid 12) := box27686_18_gram251_leftRows.map Grid.ofRows
private theorem box27686_18_gram251_left_eq : splitChild? row27686Orientation.signs box27686_18_gram251_run0 0 0 1 10 (69312436210029) false = box27686_18_gram251_left := by decide +kernel

private def box27686_18_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_run0 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram251_right : Option (Grid 12) := box27686_18_gram251_rightRows.map Grid.ofRows
private theorem box27686_18_gram251_right_eq : splitChild? row27686Orientation.signs box27686_18_gram251_run0 0 0 1 10 (69312436210029) true = box27686_18_gram251_right := by decide +kernel

private theorem box27686_18_gram252_run : box27686_18_gram251_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram251_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram251_left

private def box27686_18_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_left 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram252_left : Option (Grid 12) := box27686_18_gram252_leftRows.map Grid.ofRows
private theorem box27686_18_gram252_left_eq : splitChild? row27686Orientation.signs box27686_18_gram251_left 0 0 3 7 (-54697365799326) false = box27686_18_gram252_left := by decide +kernel

private def box27686_18_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_left 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram252_right : Option (Grid 12) := box27686_18_gram252_rightRows.map Grid.ofRows
private theorem box27686_18_gram252_right_eq : splitChild? row27686Orientation.signs box27686_18_gram251_left 0 0 3 7 (-54697365799326) true = box27686_18_gram252_right := by decide +kernel

private def box27686_18_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram252_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270))).map Grid.toRows)
private def box27686_18_gram253_run0 : Option (Grid 12) := box27686_18_gram253_run0Rows.map Grid.ofRows
private theorem box27686_18_gram253_run0_eq : (box27686_18_gram252_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270)) = box27686_18_gram253_run0 := by decide +kernel

private theorem box27686_18_gram253_run : box27686_18_gram252_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270) = box27686_18_gram253_run0 :=
  box27686_18_gram253_run0_eq

def box27686_18_gram253 : Tree 12 := .close 10 0x3271732121303210217332702130703270313270
private theorem box27686_18_gram253_checked : box27686_18_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram253_run (by decide +kernel)

private def box27686_18_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram252_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270))).map Grid.toRows)
private def box27686_18_gram254_run0 : Option (Grid 12) := box27686_18_gram254_run0Rows.map Grid.ofRows
private theorem box27686_18_gram254_run0_eq : (box27686_18_gram252_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270)) = box27686_18_gram254_run0 := by decide +kernel

private theorem box27686_18_gram254_run : box27686_18_gram252_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270) = box27686_18_gram254_run0 :=
  box27686_18_gram254_run0_eq

def box27686_18_gram254 : Tree 12 := .close 15 0x207170317321213071203210217370323271703173212130321021733270
private theorem box27686_18_gram254_checked : box27686_18_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram254_run (by decide +kernel)

def box27686_18_gram252 : Tree 12 := .split 0 0x0 3 7 (-54697365799326) box27686_18_gram253 box27686_18_gram254
private theorem box27686_18_gram252_checked : box27686_18_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram252_run box27686_18_gram252_left_eq box27686_18_gram252_right_eq box27686_18_gram253_checked box27686_18_gram254_checked

private theorem box27686_18_gram255_run : box27686_18_gram251_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram251_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram251_right

private def box27686_18_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_right 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram255_left : Option (Grid 12) := box27686_18_gram255_leftRows.map Grid.ofRows
private theorem box27686_18_gram255_left_eq : splitChild? row27686Orientation.signs box27686_18_gram251_right 0 0 3 7 (-54697365799326) false = box27686_18_gram255_left := by decide +kernel

private def box27686_18_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram251_right 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram255_right : Option (Grid 12) := box27686_18_gram255_rightRows.map Grid.ofRows
private theorem box27686_18_gram255_right_eq : splitChild? row27686Orientation.signs box27686_18_gram251_right 0 0 3 7 (-54697365799326) true = box27686_18_gram255_right := by decide +kernel

private def box27686_18_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram255_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270))).map Grid.toRows)
private def box27686_18_gram256_run0 : Option (Grid 12) := box27686_18_gram256_run0Rows.map Grid.ofRows
private theorem box27686_18_gram256_run0_eq : (box27686_18_gram255_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270)) = box27686_18_gram256_run0 := by decide +kernel

private theorem box27686_18_gram256_run : box27686_18_gram255_left.bind (run row27686Orientation.signs 10 0x3271732121303210217332702130703270313270) = box27686_18_gram256_run0 :=
  box27686_18_gram256_run0_eq

def box27686_18_gram256 : Tree 12 := .close 10 0x3271732121303210217332702130703270313270
private theorem box27686_18_gram256_checked : box27686_18_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram256_run (by decide +kernel)

private def box27686_18_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram255_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270))).map Grid.toRows)
private def box27686_18_gram257_run0 : Option (Grid 12) := box27686_18_gram257_run0Rows.map Grid.ofRows
private theorem box27686_18_gram257_run0_eq : (box27686_18_gram255_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270)) = box27686_18_gram257_run0 := by decide +kernel

private theorem box27686_18_gram257_run : box27686_18_gram255_right.bind (run row27686Orientation.signs 15 0x207170317321213071203210217370323271703173212130321021733270) = box27686_18_gram257_run0 :=
  box27686_18_gram257_run0_eq

def box27686_18_gram257 : Tree 12 := .close 15 0x207170317321213071203210217370323271703173212130321021733270
private theorem box27686_18_gram257_checked : box27686_18_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram257_run (by decide +kernel)

def box27686_18_gram255 : Tree 12 := .split 0 0x0 3 7 (-54697365799326) box27686_18_gram256 box27686_18_gram257
private theorem box27686_18_gram255_checked : box27686_18_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram251_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram255_run box27686_18_gram255_left_eq box27686_18_gram255_right_eq box27686_18_gram256_checked box27686_18_gram257_checked

def box27686_18_gram251 : Tree 12 := .split 5 0x21303270703232707031 1 10 (69312436210029) box27686_18_gram252 box27686_18_gram255
private theorem box27686_18_gram251_checked : box27686_18_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram251_run box27686_18_gram251_left_eq box27686_18_gram251_right_eq box27686_18_gram252_checked box27686_18_gram255_checked

def box27686_18_gram237 : Tree 12 := .split 0 0x0 1 7 (-69312436210029) box27686_18_gram238 box27686_18_gram251
theorem box27686_18_gram237_checked : box27686_18_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram237_run box27686_18_gram237_left_eq box27686_18_gram237_right_eq box27686_18_gram238_checked box27686_18_gram251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
