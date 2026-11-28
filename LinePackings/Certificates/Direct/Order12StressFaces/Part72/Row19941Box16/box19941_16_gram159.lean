module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_16_gram159_run : box19941_16_gram158_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram158_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram158_left

private def box19941_16_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram158_left 0 0 3 11 (-68405297885430) false).map Grid.toRows)
private def box19941_16_gram159_left : Option (Grid 12) := box19941_16_gram159_leftRows.map Grid.ofRows
private theorem box19941_16_gram159_left_eq : splitChild? row19941Orientation.signs box19941_16_gram158_left 0 0 3 11 (-68405297885430) false = box19941_16_gram159_left := by decide +kernel

private def box19941_16_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram158_left 0 0 3 11 (-68405297885430) true).map Grid.toRows)
private def box19941_16_gram159_right : Option (Grid 12) := box19941_16_gram159_rightRows.map Grid.ofRows
private theorem box19941_16_gram159_right_eq : splitChild? row19941Orientation.signs box19941_16_gram158_left 0 0 3 11 (-68405297885430) true = box19941_16_gram159_right := by decide +kernel

private theorem box19941_16_gram160_run : box19941_16_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram159_left

private def box19941_16_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram159_left 0 0 4 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram160_left : Option (Grid 12) := box19941_16_gram160_leftRows.map Grid.ofRows
private theorem box19941_16_gram160_left_eq : splitChild? row19941Orientation.signs box19941_16_gram159_left 0 0 4 11 (68405297885429) false = box19941_16_gram160_left := by decide +kernel

private def box19941_16_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram159_left 0 0 4 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram160_right : Option (Grid 12) := box19941_16_gram160_rightRows.map Grid.ofRows
private theorem box19941_16_gram160_right_eq : splitChild? row19941Orientation.signs box19941_16_gram159_left 0 0 4 11 (68405297885429) true = box19941_16_gram160_right := by decide +kernel

private theorem box19941_16_gram161_run : box19941_16_gram160_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram160_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram160_left

private def box19941_16_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram160_left 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram161_left : Option (Grid 12) := box19941_16_gram161_leftRows.map Grid.ofRows
private theorem box19941_16_gram161_left_eq : splitChild? row19941Orientation.signs box19941_16_gram160_left 0 0 1 11 (45318166141760) false = box19941_16_gram161_left := by decide +kernel

private def box19941_16_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram160_left 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram161_right : Option (Grid 12) := box19941_16_gram161_rightRows.map Grid.ofRows
private theorem box19941_16_gram161_right_eq : splitChild? row19941Orientation.signs box19941_16_gram160_left 0 0 1 11 (45318166141760) true = box19941_16_gram161_right := by decide +kernel

private def box19941_16_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram161_left.bind (run row19941Orientation.signs 32 0x105353623251532150212130321032b52153536253103210215350b2653221b063203210b2532153b0526052502121b06520b3103210b253b05221b0b210b052b231b031))).map Grid.toRows)
private def box19941_16_gram162_run0 : Option (Grid 12) := box19941_16_gram162_run0Rows.map Grid.ofRows
private theorem box19941_16_gram162_run0_eq : (box19941_16_gram161_left.bind (run row19941Orientation.signs 32 0x105353623251532150212130321032b52153536253103210215350b2653221b063203210b2532153b0526052502121b06520b3103210b253b05221b0b210b052b231b031)) = box19941_16_gram162_run0 := by decide +kernel

private def box19941_16_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram162_run0.bind (run row19941Orientation.signs 2 0x10535362))).map Grid.toRows)
private def box19941_16_gram162_run32 : Option (Grid 12) := box19941_16_gram162_run32Rows.map Grid.ofRows
private theorem box19941_16_gram162_run32_eq : (box19941_16_gram162_run0.bind (run row19941Orientation.signs 2 0x10535362)) = box19941_16_gram162_run32 := by decide +kernel

private theorem box19941_16_gram162_run : box19941_16_gram161_left.bind (run row19941Orientation.signs 34 0x105353623251532150212130321032b52153536253103210215350b2653221b063203210b2532153b0526052502121b06520b3103210b253b05221b0b210b052b231b031) = box19941_16_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x105353623251532150212130321032b52153536253103210215350b2653221b063203210b2532153b0526052502121b06520b3103210b253b05221b0b210b052b231b031 box19941_16_gram162_run0_eq (box19941_16_gram162_run32_eq)

def box19941_16_gram162 : Tree 12 := .close 34 0x105353623251532150212130321032b52153536253103210215350b2653221b063203210b2532153b0526052502121b06520b3103210b253b05221b0b210b052b231b031
private theorem box19941_16_gram162_checked : box19941_16_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram162_run (by decide +kernel)

private theorem box19941_16_gram163_run : box19941_16_gram161_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram161_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram161_right

private def box19941_16_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram161_right 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram163_left : Option (Grid 12) := box19941_16_gram163_leftRows.map Grid.ofRows
private theorem box19941_16_gram163_left_eq : splitChild? row19941Orientation.signs box19941_16_gram161_right 0 0 4 11 (45318166141760) false = box19941_16_gram163_left := by decide +kernel

private def box19941_16_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram161_right 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram163_right : Option (Grid 12) := box19941_16_gram163_rightRows.map Grid.ofRows
private theorem box19941_16_gram163_right_eq : splitChild? row19941Orientation.signs box19941_16_gram161_right 0 0 4 11 (45318166141760) true = box19941_16_gram163_right := by decide +kernel

private def box19941_16_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram163_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1))).map Grid.toRows)
private def box19941_16_gram164_run0 : Option (Grid 12) := box19941_16_gram164_run0Rows.map Grid.ofRows
private theorem box19941_16_gram164_run0_eq : (box19941_16_gram163_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1)) = box19941_16_gram164_run0 := by decide +kernel

private theorem box19941_16_gram164_run : box19941_16_gram163_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1) = box19941_16_gram164_run0 :=
  box19941_16_gram164_run0_eq

def box19941_16_gram164 : Tree 12 := .close 6 0xb45343b1b43143ba43b554b1
private theorem box19941_16_gram164_checked : box19941_16_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram164_run (by decide +kernel)

private def box19941_16_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram163_right.bind (run row19941Orientation.signs 10 0x54b343b143baa3b1b341437143b5a1b474b154b1))).map Grid.toRows)
private def box19941_16_gram165_run0 : Option (Grid 12) := box19941_16_gram165_run0Rows.map Grid.ofRows
private theorem box19941_16_gram165_run0_eq : (box19941_16_gram163_right.bind (run row19941Orientation.signs 10 0x54b343b143baa3b1b341437143b5a1b474b154b1)) = box19941_16_gram165_run0 := by decide +kernel

private theorem box19941_16_gram165_run : box19941_16_gram163_right.bind (run row19941Orientation.signs 10 0x54b343b143baa3b1b341437143b5a1b474b154b1) = box19941_16_gram165_run0 :=
  box19941_16_gram165_run0_eq

def box19941_16_gram165 : Tree 12 := .close 10 0x54b343b143baa3b1b341437143b5a1b474b154b1
private theorem box19941_16_gram165_checked : box19941_16_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram165_run (by decide +kernel)

def box19941_16_gram163 : Tree 12 := .split 0 0x0 4 11 (45318166141760) box19941_16_gram164 box19941_16_gram165
private theorem box19941_16_gram163_checked : box19941_16_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram163_run box19941_16_gram163_left_eq box19941_16_gram163_right_eq box19941_16_gram164_checked box19941_16_gram165_checked

def box19941_16_gram161 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram162 box19941_16_gram163
private theorem box19941_16_gram161_checked : box19941_16_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram161_run box19941_16_gram161_left_eq box19941_16_gram161_right_eq box19941_16_gram162_checked box19941_16_gram163_checked

private theorem box19941_16_gram166_run : box19941_16_gram160_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram160_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram160_right

private def box19941_16_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram160_right 0 0 4 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram166_left : Option (Grid 12) := box19941_16_gram166_leftRows.map Grid.ofRows
private theorem box19941_16_gram166_left_eq : splitChild? row19941Orientation.signs box19941_16_gram160_right 0 0 4 11 (91492429629098) false = box19941_16_gram166_left := by decide +kernel

private def box19941_16_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram160_right 0 0 4 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram166_right : Option (Grid 12) := box19941_16_gram166_rightRows.map Grid.ofRows
private theorem box19941_16_gram166_right_eq : splitChild? row19941Orientation.signs box19941_16_gram160_right 0 0 4 11 (91492429629098) true = box19941_16_gram166_right := by decide +kernel

private theorem box19941_16_gram167_run : box19941_16_gram166_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram166_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram166_left

private def box19941_16_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram166_left 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram167_left : Option (Grid 12) := box19941_16_gram167_leftRows.map Grid.ofRows
private theorem box19941_16_gram167_left_eq : splitChild? row19941Orientation.signs box19941_16_gram166_left 0 0 1 11 (45318166141760) false = box19941_16_gram167_left := by decide +kernel

private def box19941_16_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram166_left 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram167_right : Option (Grid 12) := box19941_16_gram167_rightRows.map Grid.ofRows
private theorem box19941_16_gram167_right_eq : splitChild? row19941Orientation.signs box19941_16_gram166_left 0 0 1 11 (45318166141760) true = box19941_16_gram167_right := by decide +kernel

private def box19941_16_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram167_left.bind (run row19941Orientation.signs 32 0x105353623251532150212130321032b521535362653253103210215350b221b063203210b2532153b052657121b0b3103210b253b05221b0b210b052b231b031))).map Grid.toRows)
private def box19941_16_gram168_run0 : Option (Grid 12) := box19941_16_gram168_run0Rows.map Grid.ofRows
private theorem box19941_16_gram168_run0_eq : (box19941_16_gram167_left.bind (run row19941Orientation.signs 32 0x105353623251532150212130321032b521535362653253103210215350b221b063203210b2532153b052657121b0b3103210b253b05221b0b210b052b231b031)) = box19941_16_gram168_run0 := by decide +kernel

private theorem box19941_16_gram168_run : box19941_16_gram167_left.bind (run row19941Orientation.signs 32 0x105353623251532150212130321032b521535362653253103210215350b221b063203210b2532153b052657121b0b3103210b253b05221b0b210b052b231b031) = box19941_16_gram168_run0 :=
  box19941_16_gram168_run0_eq

def box19941_16_gram168 : Tree 12 := .close 32 0x105353623251532150212130321032b521535362653253103210215350b221b063203210b2532153b052657121b0b3103210b253b05221b0b210b052b231b031
private theorem box19941_16_gram168_checked : box19941_16_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram168_run (by decide +kernel)

private def box19941_16_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram167_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_16_gram169_run0 : Option (Grid 12) := box19941_16_gram169_run0Rows.map Grid.ofRows
private theorem box19941_16_gram169_run0_eq : (box19941_16_gram167_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_16_gram169_run0 := by decide +kernel

private theorem box19941_16_gram169_run : box19941_16_gram167_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_16_gram169_run0 :=
  box19941_16_gram169_run0_eq

private def box19941_16_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram169_run0 0 0 3 11 (-93551420161851) false).map Grid.toRows)
private def box19941_16_gram169_left : Option (Grid 12) := box19941_16_gram169_leftRows.map Grid.ofRows
private theorem box19941_16_gram169_left_eq : splitChild? row19941Orientation.signs box19941_16_gram169_run0 0 0 3 11 (-93551420161851) false = box19941_16_gram169_left := by decide +kernel

private def box19941_16_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram169_run0 0 0 3 11 (-93551420161851) true).map Grid.toRows)
private def box19941_16_gram169_right : Option (Grid 12) := box19941_16_gram169_rightRows.map Grid.ofRows
private theorem box19941_16_gram169_right_eq : splitChild? row19941Orientation.signs box19941_16_gram169_run0 0 0 3 11 (-93551420161851) true = box19941_16_gram169_right := by decide +kernel

private theorem box19941_16_gram170_run : box19941_16_gram169_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram169_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram169_left

private def box19941_16_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram169_left 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram170_left : Option (Grid 12) := box19941_16_gram170_leftRows.map Grid.ofRows
private theorem box19941_16_gram170_left_eq : splitChild? row19941Orientation.signs box19941_16_gram169_left 0 0 1 11 (56861732013594) false = box19941_16_gram170_left := by decide +kernel

private def box19941_16_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram169_left 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram170_right : Option (Grid 12) := box19941_16_gram170_rightRows.map Grid.ofRows
private theorem box19941_16_gram170_right_eq : splitChild? row19941Orientation.signs box19941_16_gram169_left 0 0 1 11 (56861732013594) true = box19941_16_gram170_right := by decide +kernel

private def box19941_16_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram170_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram171_run0 : Option (Grid 12) := box19941_16_gram171_run0Rows.map Grid.ofRows
private theorem box19941_16_gram171_run0_eq : (box19941_16_gram170_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram171_run0 := by decide +kernel

private theorem box19941_16_gram171_run : box19941_16_gram170_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram171_run0 :=
  box19941_16_gram171_run0_eq

def box19941_16_gram171 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram171_checked : box19941_16_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram171_run (by decide +kernel)

private def box19941_16_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram170_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b251b051))).map Grid.toRows)
private def box19941_16_gram172_run0 : Option (Grid 12) := box19941_16_gram172_run0Rows.map Grid.ofRows
private theorem box19941_16_gram172_run0_eq : (box19941_16_gram170_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b251b051)) = box19941_16_gram172_run0 := by decide +kernel

private theorem box19941_16_gram172_run : box19941_16_gram170_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b251b051) = box19941_16_gram172_run0 :=
  box19941_16_gram172_run0_eq

def box19941_16_gram172 : Tree 12 := .close 8 0xb031b02121303210215353b1b251b051
private theorem box19941_16_gram172_checked : box19941_16_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram172_run (by decide +kernel)

def box19941_16_gram170 : Tree 12 := .split 0 0x0 1 11 (56861732013594) box19941_16_gram171 box19941_16_gram172
private theorem box19941_16_gram170_checked : box19941_16_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram170_run box19941_16_gram170_left_eq box19941_16_gram170_right_eq box19941_16_gram171_checked box19941_16_gram172_checked

private def box19941_16_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram169_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_16_gram173_run0 : Option (Grid 12) := box19941_16_gram173_run0Rows.map Grid.ofRows
private theorem box19941_16_gram173_run0_eq : (box19941_16_gram169_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_16_gram173_run0 := by decide +kernel

private theorem box19941_16_gram173_run : box19941_16_gram169_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_16_gram173_run0 :=
  box19941_16_gram173_run0_eq

def box19941_16_gram173 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_16_gram173_checked : box19941_16_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram173_run (by decide +kernel)

def box19941_16_gram169 : Tree 12 := .split 1 0xb051 3 11 (-93551420161851) box19941_16_gram170 box19941_16_gram173
private theorem box19941_16_gram169_checked : box19941_16_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram169_run box19941_16_gram169_left_eq box19941_16_gram169_right_eq box19941_16_gram170_checked box19941_16_gram173_checked

def box19941_16_gram167 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram168 box19941_16_gram169
private theorem box19941_16_gram167_checked : box19941_16_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram167_run box19941_16_gram167_left_eq box19941_16_gram167_right_eq box19941_16_gram168_checked box19941_16_gram169_checked

private theorem box19941_16_gram174_run : box19941_16_gram166_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram166_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram166_right

private def box19941_16_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram166_right 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram174_left : Option (Grid 12) := box19941_16_gram174_leftRows.map Grid.ofRows
private theorem box19941_16_gram174_left_eq : splitChild? row19941Orientation.signs box19941_16_gram166_right 0 0 1 11 (45318166141760) false = box19941_16_gram174_left := by decide +kernel

private def box19941_16_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram166_right 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram174_right : Option (Grid 12) := box19941_16_gram174_rightRows.map Grid.ofRows
private theorem box19941_16_gram174_right_eq : splitChild? row19941Orientation.signs box19941_16_gram166_right 0 0 1 11 (45318166141760) true = box19941_16_gram174_right := by decide +kernel

private def box19941_16_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram174_left.bind (run row19941Orientation.signs 32 0x5362325153212130321032b52153536221b053103210b073215350b2b05221b0b3103210b2532153b052653270b121b065206320b3103210b253b052b7a1502121b0b310b210a1b4b052b231b031))).map Grid.toRows)
private def box19941_16_gram175_run0 : Option (Grid 12) := box19941_16_gram175_run0Rows.map Grid.ofRows
private theorem box19941_16_gram175_run0_eq : (box19941_16_gram174_left.bind (run row19941Orientation.signs 32 0x5362325153212130321032b52153536221b053103210b073215350b2b05221b0b3103210b2532153b052653270b121b065206320b3103210b253b052b7a1502121b0b310b210a1b4b052b231b031)) = box19941_16_gram175_run0 := by decide +kernel

private def box19941_16_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram175_run0.bind (run row19941Orientation.signs 7 0x5362325153212130321032b52153))).map Grid.toRows)
private def box19941_16_gram175_run32 : Option (Grid 12) := box19941_16_gram175_run32Rows.map Grid.ofRows
private theorem box19941_16_gram175_run32_eq : (box19941_16_gram175_run0.bind (run row19941Orientation.signs 7 0x5362325153212130321032b52153)) = box19941_16_gram175_run32 := by decide +kernel

private theorem box19941_16_gram175_run : box19941_16_gram174_left.bind (run row19941Orientation.signs 39 0x5362325153212130321032b52153536221b053103210b073215350b2b05221b0b3103210b2532153b052653270b121b065206320b3103210b253b052b7a1502121b0b310b210a1b4b052b231b031) = box19941_16_gram175_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x5362325153212130321032b52153536221b053103210b073215350b2b05221b0b3103210b2532153b052653270b121b065206320b3103210b253b052b7a1502121b0b310b210a1b4b052b231b031 box19941_16_gram175_run0_eq (box19941_16_gram175_run32_eq)

def box19941_16_gram175 : Tree 12 := .close 39 0x5362325153212130321032b52153536221b053103210b073215350b2b05221b0b3103210b2532153b052653270b121b065206320b3103210b253b052b7a1502121b0b310b210a1b4b052b231b031
private theorem box19941_16_gram175_checked : box19941_16_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram175_run (by decide +kernel)

private def box19941_16_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram174_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_16_gram176_run0 : Option (Grid 12) := box19941_16_gram176_run0Rows.map Grid.ofRows
private theorem box19941_16_gram176_run0_eq : (box19941_16_gram174_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_16_gram176_run0 := by decide +kernel

private theorem box19941_16_gram176_run : box19941_16_gram174_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_16_gram176_run0 :=
  box19941_16_gram176_run0_eq

private def box19941_16_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram176_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram176_left : Option (Grid 12) := box19941_16_gram176_leftRows.map Grid.ofRows
private theorem box19941_16_gram176_left_eq : splitChild? row19941Orientation.signs box19941_16_gram176_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram176_left := by decide +kernel

private def box19941_16_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram176_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram176_right : Option (Grid 12) := box19941_16_gram176_rightRows.map Grid.ofRows
private theorem box19941_16_gram176_right_eq : splitChild? row19941Orientation.signs box19941_16_gram176_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram176_right := by decide +kernel

private theorem box19941_16_gram177_run : box19941_16_gram176_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram176_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram176_left

private def box19941_16_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram176_left 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram177_left : Option (Grid 12) := box19941_16_gram177_leftRows.map Grid.ofRows
private theorem box19941_16_gram177_left_eq : splitChild? row19941Orientation.signs box19941_16_gram176_left 0 0 1 11 (56861732013594) false = box19941_16_gram177_left := by decide +kernel

private def box19941_16_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram176_left 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram177_right : Option (Grid 12) := box19941_16_gram177_rightRows.map Grid.ofRows
private theorem box19941_16_gram177_right_eq : splitChild? row19941Orientation.signs box19941_16_gram176_left 0 0 1 11 (56861732013594) true = box19941_16_gram177_right := by decide +kernel

private def box19941_16_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram177_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram178_run0 : Option (Grid 12) := box19941_16_gram178_run0Rows.map Grid.ofRows
private theorem box19941_16_gram178_run0_eq : (box19941_16_gram177_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram178_run0 := by decide +kernel

private theorem box19941_16_gram178_run : box19941_16_gram177_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram178_run0 :=
  box19941_16_gram178_run0_eq

def box19941_16_gram178 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram178_checked : box19941_16_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram178_run (by decide +kernel)

private def box19941_16_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram177_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231))).map Grid.toRows)
private def box19941_16_gram179_run0 : Option (Grid 12) := box19941_16_gram179_run0Rows.map Grid.ofRows
private theorem box19941_16_gram179_run0_eq : (box19941_16_gram177_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231)) = box19941_16_gram179_run0 := by decide +kernel

private theorem box19941_16_gram179_run : box19941_16_gram177_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231) = box19941_16_gram179_run0 :=
  box19941_16_gram179_run0_eq

def box19941_16_gram179 : Tree 12 := .close 8 0xb031b02121303210215353b1b051b231
private theorem box19941_16_gram179_checked : box19941_16_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram179_run (by decide +kernel)

def box19941_16_gram177 : Tree 12 := .split 0 0x0 1 11 (56861732013594) box19941_16_gram178 box19941_16_gram179
private theorem box19941_16_gram177_checked : box19941_16_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram176_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram177_run box19941_16_gram177_left_eq box19941_16_gram177_right_eq box19941_16_gram178_checked box19941_16_gram179_checked

private def box19941_16_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram176_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_16_gram180_run0 : Option (Grid 12) := box19941_16_gram180_run0Rows.map Grid.ofRows
private theorem box19941_16_gram180_run0_eq : (box19941_16_gram176_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_16_gram180_run0 := by decide +kernel

private theorem box19941_16_gram180_run : box19941_16_gram176_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_16_gram180_run0 :=
  box19941_16_gram180_run0_eq

def box19941_16_gram180 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_16_gram180_checked : box19941_16_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram176_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram180_run (by decide +kernel)

def box19941_16_gram176 : Tree 12 := .split 1 0xb051 3 11 (-91492429629099) box19941_16_gram177 box19941_16_gram180
private theorem box19941_16_gram176_checked : box19941_16_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram176_run box19941_16_gram176_left_eq box19941_16_gram176_right_eq box19941_16_gram177_checked box19941_16_gram180_checked

def box19941_16_gram174 : Tree 12 := .split 0 0x0 1 11 (45318166141760) box19941_16_gram175 box19941_16_gram176
private theorem box19941_16_gram174_checked : box19941_16_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram166_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram174_run box19941_16_gram174_left_eq box19941_16_gram174_right_eq box19941_16_gram175_checked box19941_16_gram176_checked

def box19941_16_gram166 : Tree 12 := .split 0 0x0 4 11 (91492429629098) box19941_16_gram167 box19941_16_gram174
private theorem box19941_16_gram166_checked : box19941_16_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram166_run box19941_16_gram166_left_eq box19941_16_gram166_right_eq box19941_16_gram167_checked box19941_16_gram174_checked

def box19941_16_gram160 : Tree 12 := .split 0 0x0 4 11 (68405297885429) box19941_16_gram161 box19941_16_gram166
private theorem box19941_16_gram160_checked : box19941_16_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram160_run box19941_16_gram160_left_eq box19941_16_gram160_right_eq box19941_16_gram161_checked box19941_16_gram166_checked

private def box19941_16_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram159_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_16_gram181_run0 : Option (Grid 12) := box19941_16_gram181_run0Rows.map Grid.ofRows
private theorem box19941_16_gram181_run0_eq : (box19941_16_gram159_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_16_gram181_run0 := by decide +kernel

private theorem box19941_16_gram181_run : box19941_16_gram159_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_16_gram181_run0 :=
  box19941_16_gram181_run0_eq

def box19941_16_gram181 : Tree 12 := .close 2 0xb352b231
private theorem box19941_16_gram181_checked : box19941_16_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram181_run (by decide +kernel)

def box19941_16_gram159 : Tree 12 := .split 0 0x0 3 11 (-68405297885430) box19941_16_gram160 box19941_16_gram181
theorem box19941_16_gram159_checked : box19941_16_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram159_run box19941_16_gram159_left_eq box19941_16_gram159_right_eq box19941_16_gram160_checked box19941_16_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
