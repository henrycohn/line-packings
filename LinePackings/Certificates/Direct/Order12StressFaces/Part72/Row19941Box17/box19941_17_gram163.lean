module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram163_run : box19941_17_gram162_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram162_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram162_left

private def box19941_17_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram162_left 0 0 3 11 (-68858685215995) false).map Grid.toRows)
private def box19941_17_gram163_left : Option (Grid 12) := box19941_17_gram163_leftRows.map Grid.ofRows
private theorem box19941_17_gram163_left_eq : splitChild? row19941Orientation.signs box19941_17_gram162_left 0 0 3 11 (-68858685215995) false = box19941_17_gram163_left := by decide +kernel

private def box19941_17_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram162_left 0 0 3 11 (-68858685215995) true).map Grid.toRows)
private def box19941_17_gram163_right : Option (Grid 12) := box19941_17_gram163_rightRows.map Grid.ofRows
private theorem box19941_17_gram163_right_eq : splitChild? row19941Orientation.signs box19941_17_gram162_left 0 0 3 11 (-68858685215995) true = box19941_17_gram163_right := by decide +kernel

private theorem box19941_17_gram164_run : box19941_17_gram163_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram163_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram163_left

private def box19941_17_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram163_left 0 0 4 11 (68858685215994) false).map Grid.toRows)
private def box19941_17_gram164_left : Option (Grid 12) := box19941_17_gram164_leftRows.map Grid.ofRows
private theorem box19941_17_gram164_left_eq : splitChild? row19941Orientation.signs box19941_17_gram163_left 0 0 4 11 (68858685215994) false = box19941_17_gram164_left := by decide +kernel

private def box19941_17_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram163_left 0 0 4 11 (68858685215994) true).map Grid.toRows)
private def box19941_17_gram164_right : Option (Grid 12) := box19941_17_gram164_rightRows.map Grid.ofRows
private theorem box19941_17_gram164_right_eq : splitChild? row19941Orientation.signs box19941_17_gram163_left 0 0 4 11 (68858685215994) true = box19941_17_gram164_right := by decide +kernel

private theorem box19941_17_gram165_run : box19941_17_gram164_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram164_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram164_left

private def box19941_17_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram164_left 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram165_left : Option (Grid 12) := box19941_17_gram165_leftRows.map Grid.ofRows
private theorem box19941_17_gram165_left_eq : splitChild? row19941Orientation.signs box19941_17_gram164_left 0 0 1 11 (45816331701842) false = box19941_17_gram165_left := by decide +kernel

private def box19941_17_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram164_left 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram165_right : Option (Grid 12) := box19941_17_gram165_rightRows.map Grid.ofRows
private theorem box19941_17_gram165_right_eq : splitChild? row19941Orientation.signs box19941_17_gram164_left 0 0 1 11 (45816331701842) true = box19941_17_gram165_right := by decide +kernel

private def box19941_17_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram165_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031))).map Grid.toRows)
private def box19941_17_gram166_run0 : Option (Grid 12) := box19941_17_gram166_run0Rows.map Grid.ofRows
private theorem box19941_17_gram166_run0_eq : (box19941_17_gram165_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031)) = box19941_17_gram166_run0 := by decide +kernel

private theorem box19941_17_gram166_run : box19941_17_gram165_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031) = box19941_17_gram166_run0 :=
  box19941_17_gram166_run0_eq

def box19941_17_gram166 : Tree 12 := .close 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031
private theorem box19941_17_gram166_checked : box19941_17_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram166_run (by decide +kernel)

private def box19941_17_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram165_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_17_gram167_run0 : Option (Grid 12) := box19941_17_gram167_run0Rows.map Grid.ofRows
private theorem box19941_17_gram167_run0_eq : (box19941_17_gram165_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_17_gram167_run0 := by decide +kernel

private theorem box19941_17_gram167_run : box19941_17_gram165_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_17_gram167_run0 :=
  box19941_17_gram167_run0_eq

private def box19941_17_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram167_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram167_left : Option (Grid 12) := box19941_17_gram167_leftRows.map Grid.ofRows
private theorem box19941_17_gram167_left_eq : splitChild? row19941Orientation.signs box19941_17_gram167_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram167_left := by decide +kernel

private def box19941_17_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram167_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram167_right : Option (Grid 12) := box19941_17_gram167_rightRows.map Grid.ofRows
private theorem box19941_17_gram167_right_eq : splitChild? row19941Orientation.signs box19941_17_gram167_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram167_right := by decide +kernel

private theorem box19941_17_gram168_run : box19941_17_gram167_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram167_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram167_left

private def box19941_17_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram167_left 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram168_left : Option (Grid 12) := box19941_17_gram168_leftRows.map Grid.ofRows
private theorem box19941_17_gram168_left_eq : splitChild? row19941Orientation.signs box19941_17_gram167_left 0 0 4 11 (45816331701842) false = box19941_17_gram168_left := by decide +kernel

private def box19941_17_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram167_left 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram168_right : Option (Grid 12) := box19941_17_gram168_rightRows.map Grid.ofRows
private theorem box19941_17_gram168_right_eq : splitChild? row19941Orientation.signs box19941_17_gram167_left 0 0 4 11 (45816331701842) true = box19941_17_gram168_right := by decide +kernel

private def box19941_17_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram168_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1))).map Grid.toRows)
private def box19941_17_gram169_run0 : Option (Grid 12) := box19941_17_gram169_run0Rows.map Grid.ofRows
private theorem box19941_17_gram169_run0_eq : (box19941_17_gram168_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1)) = box19941_17_gram169_run0 := by decide +kernel

private theorem box19941_17_gram169_run : box19941_17_gram168_left.bind (run row19941Orientation.signs 6 0xb45343b1b43143ba43b554b1) = box19941_17_gram169_run0 :=
  box19941_17_gram169_run0_eq

def box19941_17_gram169 : Tree 12 := .close 6 0xb45343b1b43143ba43b554b1
private theorem box19941_17_gram169_checked : box19941_17_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram168_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram169_run (by decide +kernel)

private def box19941_17_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram168_right.bind (run row19941Orientation.signs 8 0x43baa3b1b34143baa3b143b5a1b454b1))).map Grid.toRows)
private def box19941_17_gram170_run0 : Option (Grid 12) := box19941_17_gram170_run0Rows.map Grid.ofRows
private theorem box19941_17_gram170_run0_eq : (box19941_17_gram168_right.bind (run row19941Orientation.signs 8 0x43baa3b1b34143baa3b143b5a1b454b1)) = box19941_17_gram170_run0 := by decide +kernel

private theorem box19941_17_gram170_run : box19941_17_gram168_right.bind (run row19941Orientation.signs 8 0x43baa3b1b34143baa3b143b5a1b454b1) = box19941_17_gram170_run0 :=
  box19941_17_gram170_run0_eq

private def box19941_17_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram170_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram170_left : Option (Grid 12) := box19941_17_gram170_leftRows.map Grid.ofRows
private theorem box19941_17_gram170_left_eq : splitChild? row19941Orientation.signs box19941_17_gram170_run0 0 0 1 11 (57337508458918) false = box19941_17_gram170_left := by decide +kernel

private def box19941_17_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram170_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram170_right : Option (Grid 12) := box19941_17_gram170_rightRows.map Grid.ofRows
private theorem box19941_17_gram170_right_eq : splitChild? row19941Orientation.signs box19941_17_gram170_run0 0 0 1 11 (57337508458918) true = box19941_17_gram170_right := by decide +kernel

private def box19941_17_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram170_left.bind (run row19941Orientation.signs 1 0xb431))).map Grid.toRows)
private def box19941_17_gram171_run0 : Option (Grid 12) := box19941_17_gram171_run0Rows.map Grid.ofRows
private theorem box19941_17_gram171_run0_eq : (box19941_17_gram170_left.bind (run row19941Orientation.signs 1 0xb431)) = box19941_17_gram171_run0 := by decide +kernel

private theorem box19941_17_gram171_run : box19941_17_gram170_left.bind (run row19941Orientation.signs 1 0xb431) = box19941_17_gram171_run0 :=
  box19941_17_gram171_run0_eq

def box19941_17_gram171 : Tree 12 := .close 1 0xb431
private theorem box19941_17_gram171_checked : box19941_17_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram171_run (by decide +kernel)

private def box19941_17_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram170_right.bind (run row19941Orientation.signs 3 0xb45353b143b1))).map Grid.toRows)
private def box19941_17_gram172_run0 : Option (Grid 12) := box19941_17_gram172_run0Rows.map Grid.ofRows
private theorem box19941_17_gram172_run0_eq : (box19941_17_gram170_right.bind (run row19941Orientation.signs 3 0xb45353b143b1)) = box19941_17_gram172_run0 := by decide +kernel

private theorem box19941_17_gram172_run : box19941_17_gram170_right.bind (run row19941Orientation.signs 3 0xb45353b143b1) = box19941_17_gram172_run0 :=
  box19941_17_gram172_run0_eq

def box19941_17_gram172 : Tree 12 := .close 3 0xb45353b143b1
private theorem box19941_17_gram172_checked : box19941_17_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram172_run (by decide +kernel)

def box19941_17_gram170 : Tree 12 := .split 8 0x43baa3b1b34143baa3b143b5a1b454b1 1 11 (57337508458918) box19941_17_gram171 box19941_17_gram172
private theorem box19941_17_gram170_checked : box19941_17_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram168_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram170_run box19941_17_gram170_left_eq box19941_17_gram170_right_eq box19941_17_gram171_checked box19941_17_gram172_checked

def box19941_17_gram168 : Tree 12 := .split 0 0x0 4 11 (45816331701842) box19941_17_gram169 box19941_17_gram170
private theorem box19941_17_gram168_checked : box19941_17_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram167_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram168_run box19941_17_gram168_left_eq box19941_17_gram168_right_eq box19941_17_gram169_checked box19941_17_gram170_checked

private def box19941_17_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram167_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_17_gram173_run0 : Option (Grid 12) := box19941_17_gram173_run0Rows.map Grid.ofRows
private theorem box19941_17_gram173_run0_eq : (box19941_17_gram167_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_17_gram173_run0 := by decide +kernel

private theorem box19941_17_gram173_run : box19941_17_gram167_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_17_gram173_run0 :=
  box19941_17_gram173_run0_eq

def box19941_17_gram173 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_17_gram173_checked : box19941_17_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram173_run (by decide +kernel)

def box19941_17_gram167 : Tree 12 := .split 1 0xb051 3 11 (-91901038730147) box19941_17_gram168 box19941_17_gram173
private theorem box19941_17_gram167_checked : box19941_17_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram165_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram167_run box19941_17_gram167_left_eq box19941_17_gram167_right_eq box19941_17_gram168_checked box19941_17_gram173_checked

def box19941_17_gram165 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram166 box19941_17_gram167
private theorem box19941_17_gram165_checked : box19941_17_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram165_run box19941_17_gram165_left_eq box19941_17_gram165_right_eq box19941_17_gram166_checked box19941_17_gram167_checked

private theorem box19941_17_gram174_run : box19941_17_gram164_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram164_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram164_right

private def box19941_17_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram164_right 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram174_left : Option (Grid 12) := box19941_17_gram174_leftRows.map Grid.ofRows
private theorem box19941_17_gram174_left_eq : splitChild? row19941Orientation.signs box19941_17_gram164_right 0 0 4 11 (91901038730146) false = box19941_17_gram174_left := by decide +kernel

private def box19941_17_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram164_right 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram174_right : Option (Grid 12) := box19941_17_gram174_rightRows.map Grid.ofRows
private theorem box19941_17_gram174_right_eq : splitChild? row19941Orientation.signs box19941_17_gram164_right 0 0 4 11 (91901038730146) true = box19941_17_gram174_right := by decide +kernel

private theorem box19941_17_gram175_run : box19941_17_gram174_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram174_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram174_left

private def box19941_17_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram174_left 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram175_left : Option (Grid 12) := box19941_17_gram175_leftRows.map Grid.ofRows
private theorem box19941_17_gram175_left_eq : splitChild? row19941Orientation.signs box19941_17_gram174_left 0 0 1 11 (45816331701842) false = box19941_17_gram175_left := by decide +kernel

private def box19941_17_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram174_left 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram175_right : Option (Grid 12) := box19941_17_gram175_rightRows.map Grid.ofRows
private theorem box19941_17_gram175_right_eq : splitChild? row19941Orientation.signs box19941_17_gram174_left 0 0 1 11 (45816331701842) true = box19941_17_gram175_right := by decide +kernel

private def box19941_17_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram175_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031))).map Grid.toRows)
private def box19941_17_gram176_run0 : Option (Grid 12) := box19941_17_gram176_run0Rows.map Grid.ofRows
private theorem box19941_17_gram176_run0_eq : (box19941_17_gram175_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031)) = box19941_17_gram176_run0 := by decide +kernel

private theorem box19941_17_gram176_run : box19941_17_gram175_left.bind (run row19941Orientation.signs 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031) = box19941_17_gram176_run0 :=
  box19941_17_gram176_run0_eq

def box19941_17_gram176 : Tree 12 := .close 28 0x52b3b2535362b310321021535362b0523210b2532153536232102153653221b06320b3103210b05221b0b253b052b310b210b052b231b031
private theorem box19941_17_gram176_checked : box19941_17_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram176_run (by decide +kernel)

private def box19941_17_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram175_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_17_gram177_run0 : Option (Grid 12) := box19941_17_gram177_run0Rows.map Grid.ofRows
private theorem box19941_17_gram177_run0_eq : (box19941_17_gram175_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_17_gram177_run0 := by decide +kernel

private theorem box19941_17_gram177_run : box19941_17_gram175_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_17_gram177_run0 :=
  box19941_17_gram177_run0_eq

private def box19941_17_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram177_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram177_left : Option (Grid 12) := box19941_17_gram177_leftRows.map Grid.ofRows
private theorem box19941_17_gram177_left_eq : splitChild? row19941Orientation.signs box19941_17_gram177_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram177_left := by decide +kernel

private def box19941_17_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram177_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram177_right : Option (Grid 12) := box19941_17_gram177_rightRows.map Grid.ofRows
private theorem box19941_17_gram177_right_eq : splitChild? row19941Orientation.signs box19941_17_gram177_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram177_right := by decide +kernel

private theorem box19941_17_gram178_run : box19941_17_gram177_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram177_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram177_left

private def box19941_17_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram177_left 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram178_left : Option (Grid 12) := box19941_17_gram178_leftRows.map Grid.ofRows
private theorem box19941_17_gram178_left_eq : splitChild? row19941Orientation.signs box19941_17_gram177_left 0 0 1 11 (57337508458918) false = box19941_17_gram178_left := by decide +kernel

private def box19941_17_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram177_left 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram178_right : Option (Grid 12) := box19941_17_gram178_rightRows.map Grid.ofRows
private theorem box19941_17_gram178_right_eq : splitChild? row19941Orientation.signs box19941_17_gram177_left 0 0 1 11 (57337508458918) true = box19941_17_gram178_right := by decide +kernel

private def box19941_17_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram178_left.bind (run row19941Orientation.signs 8 0x43a7a3b543b5a5b174b154b1a3b153b1))).map Grid.toRows)
private def box19941_17_gram179_run0 : Option (Grid 12) := box19941_17_gram179_run0Rows.map Grid.ofRows
private theorem box19941_17_gram179_run0_eq : (box19941_17_gram178_left.bind (run row19941Orientation.signs 8 0x43a7a3b543b5a5b174b154b1a3b153b1)) = box19941_17_gram179_run0 := by decide +kernel

private theorem box19941_17_gram179_run : box19941_17_gram178_left.bind (run row19941Orientation.signs 8 0x43a7a3b543b5a5b174b154b1a3b153b1) = box19941_17_gram179_run0 :=
  box19941_17_gram179_run0_eq

def box19941_17_gram179 : Tree 12 := .close 8 0x43a7a3b543b5a5b174b154b1a3b153b1
private theorem box19941_17_gram179_checked : box19941_17_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram179_run (by decide +kernel)

private def box19941_17_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram178_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231))).map Grid.toRows)
private def box19941_17_gram180_run0 : Option (Grid 12) := box19941_17_gram180_run0Rows.map Grid.ofRows
private theorem box19941_17_gram180_run0_eq : (box19941_17_gram178_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231)) = box19941_17_gram180_run0 := by decide +kernel

private theorem box19941_17_gram180_run : box19941_17_gram178_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231) = box19941_17_gram180_run0 :=
  box19941_17_gram180_run0_eq

def box19941_17_gram180 : Tree 12 := .close 8 0xb031b02121303210215353b1b051b231
private theorem box19941_17_gram180_checked : box19941_17_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram180_run (by decide +kernel)

def box19941_17_gram178 : Tree 12 := .split 0 0x0 1 11 (57337508458918) box19941_17_gram179 box19941_17_gram180
private theorem box19941_17_gram178_checked : box19941_17_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram177_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram178_run box19941_17_gram178_left_eq box19941_17_gram178_right_eq box19941_17_gram179_checked box19941_17_gram180_checked

private def box19941_17_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram177_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_17_gram181_run0 : Option (Grid 12) := box19941_17_gram181_run0Rows.map Grid.ofRows
private theorem box19941_17_gram181_run0_eq : (box19941_17_gram177_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_17_gram181_run0 := by decide +kernel

private theorem box19941_17_gram181_run : box19941_17_gram177_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_17_gram181_run0 :=
  box19941_17_gram181_run0_eq

def box19941_17_gram181 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_17_gram181_checked : box19941_17_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram181_run (by decide +kernel)

def box19941_17_gram177 : Tree 12 := .split 2 0xa1b4b051 3 11 (-91901038730147) box19941_17_gram178 box19941_17_gram181
private theorem box19941_17_gram177_checked : box19941_17_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram175_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram177_run box19941_17_gram177_left_eq box19941_17_gram177_right_eq box19941_17_gram178_checked box19941_17_gram181_checked

def box19941_17_gram175 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram176 box19941_17_gram177
private theorem box19941_17_gram175_checked : box19941_17_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram175_run box19941_17_gram175_left_eq box19941_17_gram175_right_eq box19941_17_gram176_checked box19941_17_gram177_checked

private theorem box19941_17_gram182_run : box19941_17_gram174_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram174_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram174_right

private def box19941_17_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram174_right 0 0 1 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram182_left : Option (Grid 12) := box19941_17_gram182_leftRows.map Grid.ofRows
private theorem box19941_17_gram182_left_eq : splitChild? row19941Orientation.signs box19941_17_gram174_right 0 0 1 11 (45816331701842) false = box19941_17_gram182_left := by decide +kernel

private def box19941_17_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram174_right 0 0 1 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram182_right : Option (Grid 12) := box19941_17_gram182_rightRows.map Grid.ofRows
private theorem box19941_17_gram182_right_eq : splitChild? row19941Orientation.signs box19941_17_gram174_right 0 0 1 11 (45816331701842) true = box19941_17_gram182_right := by decide +kernel

private def box19941_17_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram182_left.bind (run row19941Orientation.signs 32 0x52b3b2535362b31053103210215350b25362b05265323210b253215321b063203210b073215370b121b0b3103210b052b253b7a121b0b310b210a1b4b052b231b031))).map Grid.toRows)
private def box19941_17_gram183_run0 : Option (Grid 12) := box19941_17_gram183_run0Rows.map Grid.ofRows
private theorem box19941_17_gram183_run0_eq : (box19941_17_gram182_left.bind (run row19941Orientation.signs 32 0x52b3b2535362b31053103210215350b25362b05265323210b253215321b063203210b073215370b121b0b3103210b052b253b7a121b0b310b210a1b4b052b231b031)) = box19941_17_gram183_run0 := by decide +kernel

private def box19941_17_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram183_run0.bind (run row19941Orientation.signs 1 0x52b3))).map Grid.toRows)
private def box19941_17_gram183_run32 : Option (Grid 12) := box19941_17_gram183_run32Rows.map Grid.ofRows
private theorem box19941_17_gram183_run32_eq : (box19941_17_gram183_run0.bind (run row19941Orientation.signs 1 0x52b3)) = box19941_17_gram183_run32 := by decide +kernel

private theorem box19941_17_gram183_run : box19941_17_gram182_left.bind (run row19941Orientation.signs 33 0x52b3b2535362b31053103210215350b25362b05265323210b253215321b063203210b073215370b121b0b3103210b052b253b7a121b0b310b210a1b4b052b231b031) = box19941_17_gram183_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x52b3b2535362b31053103210215350b25362b05265323210b253215321b063203210b073215370b121b0b3103210b052b253b7a121b0b310b210a1b4b052b231b031 box19941_17_gram183_run0_eq (box19941_17_gram183_run32_eq)

def box19941_17_gram183 : Tree 12 := .close 33 0x52b3b2535362b31053103210215350b25362b05265323210b253215321b063203210b073215370b121b0b3103210b052b253b7a121b0b310b210a1b4b052b231b031
private theorem box19941_17_gram183_checked : box19941_17_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram183_run (by decide +kernel)

private def box19941_17_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram182_right.bind (run row19941Orientation.signs 3 0x405154b1b051))).map Grid.toRows)
private def box19941_17_gram184_run0 : Option (Grid 12) := box19941_17_gram184_run0Rows.map Grid.ofRows
private theorem box19941_17_gram184_run0_eq : (box19941_17_gram182_right.bind (run row19941Orientation.signs 3 0x405154b1b051)) = box19941_17_gram184_run0 := by decide +kernel

private theorem box19941_17_gram184_run : box19941_17_gram182_right.bind (run row19941Orientation.signs 3 0x405154b1b051) = box19941_17_gram184_run0 :=
  box19941_17_gram184_run0_eq

private def box19941_17_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram184_run0 0 0 3 11 (-91901038730147) false).map Grid.toRows)
private def box19941_17_gram184_left : Option (Grid 12) := box19941_17_gram184_leftRows.map Grid.ofRows
private theorem box19941_17_gram184_left_eq : splitChild? row19941Orientation.signs box19941_17_gram184_run0 0 0 3 11 (-91901038730147) false = box19941_17_gram184_left := by decide +kernel

private def box19941_17_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram184_run0 0 0 3 11 (-91901038730147) true).map Grid.toRows)
private def box19941_17_gram184_right : Option (Grid 12) := box19941_17_gram184_rightRows.map Grid.ofRows
private theorem box19941_17_gram184_right_eq : splitChild? row19941Orientation.signs box19941_17_gram184_run0 0 0 3 11 (-91901038730147) true = box19941_17_gram184_right := by decide +kernel

private theorem box19941_17_gram185_run : box19941_17_gram184_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram184_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram184_left

private def box19941_17_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram184_left 0 0 4 11 (103422215487222) false).map Grid.toRows)
private def box19941_17_gram185_left : Option (Grid 12) := box19941_17_gram185_leftRows.map Grid.ofRows
private theorem box19941_17_gram185_left_eq : splitChild? row19941Orientation.signs box19941_17_gram184_left 0 0 4 11 (103422215487222) false = box19941_17_gram185_left := by decide +kernel

private def box19941_17_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram184_left 0 0 4 11 (103422215487222) true).map Grid.toRows)
private def box19941_17_gram185_right : Option (Grid 12) := box19941_17_gram185_rightRows.map Grid.ofRows
private theorem box19941_17_gram185_right_eq : splitChild? row19941Orientation.signs box19941_17_gram184_left 0 0 4 11 (103422215487222) true = box19941_17_gram185_right := by decide +kernel

private def box19941_17_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram185_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_17_gram186_run0 : Option (Grid 12) := box19941_17_gram186_run0Rows.map Grid.ofRows
private theorem box19941_17_gram186_run0_eq : (box19941_17_gram185_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4)) = box19941_17_gram186_run0 := by decide +kernel

private theorem box19941_17_gram186_run : box19941_17_gram185_left.bind (run row19941Orientation.signs 7 0xb07474b370b3b07370b1b7a1a1b4) = box19941_17_gram186_run0 :=
  box19941_17_gram186_run0_eq

def box19941_17_gram186 : Tree 12 := .close 7 0xb07474b370b3b07370b1b7a1a1b4
private theorem box19941_17_gram186_checked : box19941_17_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram186_run (by decide +kernel)

private def box19941_17_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram185_right.bind (run row19941Orientation.signs 10 0x807487b374b370b3b7a1405143b5a1b454b184b0))).map Grid.toRows)
private def box19941_17_gram187_run0 : Option (Grid 12) := box19941_17_gram187_run0Rows.map Grid.ofRows
private theorem box19941_17_gram187_run0_eq : (box19941_17_gram185_right.bind (run row19941Orientation.signs 10 0x807487b374b370b3b7a1405143b5a1b454b184b0)) = box19941_17_gram187_run0 := by decide +kernel

private theorem box19941_17_gram187_run : box19941_17_gram185_right.bind (run row19941Orientation.signs 10 0x807487b374b370b3b7a1405143b5a1b454b184b0) = box19941_17_gram187_run0 :=
  box19941_17_gram187_run0_eq

def box19941_17_gram187 : Tree 12 := .close 10 0x807487b374b370b3b7a1405143b5a1b454b184b0
private theorem box19941_17_gram187_checked : box19941_17_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram187_run (by decide +kernel)

def box19941_17_gram185 : Tree 12 := .split 0 0x0 4 11 (103422215487222) box19941_17_gram186 box19941_17_gram187
private theorem box19941_17_gram185_checked : box19941_17_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram185_run box19941_17_gram185_left_eq box19941_17_gram185_right_eq box19941_17_gram186_checked box19941_17_gram187_checked

private def box19941_17_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram184_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_17_gram188_run0 : Option (Grid 12) := box19941_17_gram188_run0Rows.map Grid.ofRows
private theorem box19941_17_gram188_run0_eq : (box19941_17_gram184_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_17_gram188_run0 := by decide +kernel

private theorem box19941_17_gram188_run : box19941_17_gram184_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_17_gram188_run0 :=
  box19941_17_gram188_run0_eq

def box19941_17_gram188 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_17_gram188_checked : box19941_17_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram188_run (by decide +kernel)

def box19941_17_gram184 : Tree 12 := .split 3 0x405154b1b051 3 11 (-91901038730147) box19941_17_gram185 box19941_17_gram188
private theorem box19941_17_gram184_checked : box19941_17_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram184_run box19941_17_gram184_left_eq box19941_17_gram184_right_eq box19941_17_gram185_checked box19941_17_gram188_checked

def box19941_17_gram182 : Tree 12 := .split 0 0x0 1 11 (45816331701842) box19941_17_gram183 box19941_17_gram184
private theorem box19941_17_gram182_checked : box19941_17_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram182_run box19941_17_gram182_left_eq box19941_17_gram182_right_eq box19941_17_gram183_checked box19941_17_gram184_checked

def box19941_17_gram174 : Tree 12 := .split 0 0x0 4 11 (91901038730146) box19941_17_gram175 box19941_17_gram182
private theorem box19941_17_gram174_checked : box19941_17_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram174_run box19941_17_gram174_left_eq box19941_17_gram174_right_eq box19941_17_gram175_checked box19941_17_gram182_checked

def box19941_17_gram164 : Tree 12 := .split 0 0x0 4 11 (68858685215994) box19941_17_gram165 box19941_17_gram174
private theorem box19941_17_gram164_checked : box19941_17_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram163_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram164_run box19941_17_gram164_left_eq box19941_17_gram164_right_eq box19941_17_gram165_checked box19941_17_gram174_checked

private def box19941_17_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram163_right.bind (run row19941Orientation.signs 3 0xb35232b1b231))).map Grid.toRows)
private def box19941_17_gram189_run0 : Option (Grid 12) := box19941_17_gram189_run0Rows.map Grid.ofRows
private theorem box19941_17_gram189_run0_eq : (box19941_17_gram163_right.bind (run row19941Orientation.signs 3 0xb35232b1b231)) = box19941_17_gram189_run0 := by decide +kernel

private theorem box19941_17_gram189_run : box19941_17_gram163_right.bind (run row19941Orientation.signs 3 0xb35232b1b231) = box19941_17_gram189_run0 :=
  box19941_17_gram189_run0_eq

def box19941_17_gram189 : Tree 12 := .close 3 0xb35232b1b231
private theorem box19941_17_gram189_checked : box19941_17_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram189_run (by decide +kernel)

def box19941_17_gram163 : Tree 12 := .split 0 0x0 3 11 (-68858685215995) box19941_17_gram164 box19941_17_gram189
theorem box19941_17_gram163_checked : box19941_17_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram163_run box19941_17_gram163_left_eq box19941_17_gram163_right_eq box19941_17_gram164_checked box19941_17_gram189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
