module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram167_run : box19941_18_gram166_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram166_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram166_left

private def box19941_18_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram166_left 0 0 3 11 (-69312436210029) false).map Grid.toRows)
private def box19941_18_gram167_left : Option (Grid 12) := box19941_18_gram167_leftRows.map Grid.ofRows
private theorem box19941_18_gram167_left_eq : splitChild? row19941Orientation.signs box19941_18_gram166_left 0 0 3 11 (-69312436210029) false = box19941_18_gram167_left := by decide +kernel

private def box19941_18_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram166_left 0 0 3 11 (-69312436210029) true).map Grid.toRows)
private def box19941_18_gram167_right : Option (Grid 12) := box19941_18_gram167_rightRows.map Grid.ofRows
private theorem box19941_18_gram167_right_eq : splitChild? row19941Orientation.signs box19941_18_gram166_left 0 0 3 11 (-69312436210029) true = box19941_18_gram167_right := by decide +kernel

private theorem box19941_18_gram168_run : box19941_18_gram167_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram167_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram167_left

private def box19941_18_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram167_left 0 0 4 11 (69312436210029) false).map Grid.toRows)
private def box19941_18_gram168_left : Option (Grid 12) := box19941_18_gram168_leftRows.map Grid.ofRows
private theorem box19941_18_gram168_left_eq : splitChild? row19941Orientation.signs box19941_18_gram167_left 0 0 4 11 (69312436210029) false = box19941_18_gram168_left := by decide +kernel

private def box19941_18_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram167_left 0 0 4 11 (69312436210029) true).map Grid.toRows)
private def box19941_18_gram168_right : Option (Grid 12) := box19941_18_gram168_rightRows.map Grid.ofRows
private theorem box19941_18_gram168_right_eq : splitChild? row19941Orientation.signs box19941_18_gram167_left 0 0 4 11 (69312436210029) true = box19941_18_gram168_right := by decide +kernel

private theorem box19941_18_gram169_run : box19941_18_gram168_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram168_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram168_left

private def box19941_18_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram168_left 0 0 1 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram169_left : Option (Grid 12) := box19941_18_gram169_leftRows.map Grid.ofRows
private theorem box19941_18_gram169_left_eq : splitChild? row19941Orientation.signs box19941_18_gram168_left 0 0 1 11 (46314921535971) false = box19941_18_gram169_left := by decide +kernel

private def box19941_18_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram168_left 0 0 1 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram169_right : Option (Grid 12) := box19941_18_gram169_rightRows.map Grid.ofRows
private theorem box19941_18_gram169_right_eq : splitChild? row19941Orientation.signs box19941_18_gram168_left 0 0 1 11 (46314921535971) true = box19941_18_gram169_right := by decide +kernel

private def box19941_18_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram169_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031))).map Grid.toRows)
private def box19941_18_gram170_run0 : Option (Grid 12) := box19941_18_gram170_run0Rows.map Grid.ofRows
private theorem box19941_18_gram170_run0_eq : (box19941_18_gram169_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031)) = box19941_18_gram170_run0 := by decide +kernel

private theorem box19941_18_gram170_run : box19941_18_gram169_left.bind (run row19941Orientation.signs 4 0xb210b052b231b031) = box19941_18_gram170_run0 :=
  box19941_18_gram170_run0_eq

private def box19941_18_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram170_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram170_left : Option (Grid 12) := box19941_18_gram170_leftRows.map Grid.ofRows
private theorem box19941_18_gram170_left_eq : splitChild? row19941Orientation.signs box19941_18_gram170_run0 0 0 4 11 (46314921535971) false = box19941_18_gram170_left := by decide +kernel

private def box19941_18_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram170_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram170_right : Option (Grid 12) := box19941_18_gram170_rightRows.map Grid.ofRows
private theorem box19941_18_gram170_right_eq : splitChild? row19941Orientation.signs box19941_18_gram170_run0 0 0 4 11 (46314921535971) true = box19941_18_gram170_right := by decide +kernel

private def box19941_18_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram170_left.bind (run row19941Orientation.signs 7 0xb25321b0b3103210b05221b0b253))).map Grid.toRows)
private def box19941_18_gram171_run0 : Option (Grid 12) := box19941_18_gram171_run0Rows.map Grid.ofRows
private theorem box19941_18_gram171_run0_eq : (box19941_18_gram170_left.bind (run row19941Orientation.signs 7 0xb25321b0b3103210b05221b0b253)) = box19941_18_gram171_run0 := by decide +kernel

private theorem box19941_18_gram171_run : box19941_18_gram170_left.bind (run row19941Orientation.signs 7 0xb25321b0b3103210b05221b0b253) = box19941_18_gram171_run0 :=
  box19941_18_gram171_run0_eq

private def box19941_18_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram171_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram171_left : Option (Grid 12) := box19941_18_gram171_leftRows.map Grid.ofRows
private theorem box19941_18_gram171_left_eq : splitChild? row19941Orientation.signs box19941_18_gram171_run0 0 0 1 11 (34816164198942) false = box19941_18_gram171_left := by decide +kernel

private def box19941_18_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram171_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram171_right : Option (Grid 12) := box19941_18_gram171_rightRows.map Grid.ofRows
private theorem box19941_18_gram171_right_eq : splitChild? row19941Orientation.signs box19941_18_gram171_run0 0 0 1 11 (34816164198942) true = box19941_18_gram171_right := by decide +kernel

private def box19941_18_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram171_left.bind (run row19941Orientation.signs 14 0x10535362653232515321502121b0b253b05253b1b0316320b3103210))).map Grid.toRows)
private def box19941_18_gram172_run0 : Option (Grid 12) := box19941_18_gram172_run0Rows.map Grid.ofRows
private theorem box19941_18_gram172_run0_eq : (box19941_18_gram171_left.bind (run row19941Orientation.signs 14 0x10535362653232515321502121b0b253b05253b1b0316320b3103210)) = box19941_18_gram172_run0 := by decide +kernel

private theorem box19941_18_gram172_run : box19941_18_gram171_left.bind (run row19941Orientation.signs 14 0x10535362653232515321502121b0b253b05253b1b0316320b3103210) = box19941_18_gram172_run0 :=
  box19941_18_gram172_run0_eq

def box19941_18_gram172 : Tree 12 := .close 14 0x10535362653232515321502121b0b253b05253b1b0316320b3103210
private theorem box19941_18_gram172_checked : box19941_18_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram172_run (by decide +kernel)

private def box19941_18_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram171_right.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_18_gram173_run0 : Option (Grid 12) := box19941_18_gram173_run0Rows.map Grid.ofRows
private theorem box19941_18_gram173_run0_eq : (box19941_18_gram171_right.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_18_gram173_run0 := by decide +kernel

private theorem box19941_18_gram173_run : box19941_18_gram171_right.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_18_gram173_run0 :=
  box19941_18_gram173_run0_eq

def box19941_18_gram173 : Tree 12 := .close 2 0xb051b031
private theorem box19941_18_gram173_checked : box19941_18_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram173_run (by decide +kernel)

def box19941_18_gram171 : Tree 12 := .split 7 0xb25321b0b3103210b05221b0b253 1 11 (34816164198942) box19941_18_gram172 box19941_18_gram173
private theorem box19941_18_gram171_checked : box19941_18_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram171_run box19941_18_gram171_left_eq box19941_18_gram171_right_eq box19941_18_gram172_checked box19941_18_gram173_checked

private def box19941_18_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram170_right.bind (run row19941Orientation.signs 6 0xb052b253b310321021b0b052))).map Grid.toRows)
private def box19941_18_gram174_run0 : Option (Grid 12) := box19941_18_gram174_run0Rows.map Grid.ofRows
private theorem box19941_18_gram174_run0_eq : (box19941_18_gram170_right.bind (run row19941Orientation.signs 6 0xb052b253b310321021b0b052)) = box19941_18_gram174_run0 := by decide +kernel

private theorem box19941_18_gram174_run : box19941_18_gram170_right.bind (run row19941Orientation.signs 6 0xb052b253b310321021b0b052) = box19941_18_gram174_run0 :=
  box19941_18_gram174_run0_eq

private def box19941_18_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram174_left : Option (Grid 12) := box19941_18_gram174_leftRows.map Grid.ofRows
private theorem box19941_18_gram174_left_eq : splitChild? row19941Orientation.signs box19941_18_gram174_run0 0 0 4 11 (57813678873000) false = box19941_18_gram174_left := by decide +kernel

private def box19941_18_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram174_right : Option (Grid 12) := box19941_18_gram174_rightRows.map Grid.ofRows
private theorem box19941_18_gram174_right_eq : splitChild? row19941Orientation.signs box19941_18_gram174_run0 0 0 4 11 (57813678873000) true = box19941_18_gram174_right := by decide +kernel

private theorem box19941_18_gram175_run : box19941_18_gram174_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram174_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram174_left

private def box19941_18_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_left 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram175_left : Option (Grid 12) := box19941_18_gram175_leftRows.map Grid.ofRows
private theorem box19941_18_gram175_left_eq : splitChild? row19941Orientation.signs box19941_18_gram174_left 0 0 1 11 (34816164198942) false = box19941_18_gram175_left := by decide +kernel

private def box19941_18_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_left 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram175_right : Option (Grid 12) := box19941_18_gram175_rightRows.map Grid.ofRows
private theorem box19941_18_gram175_right_eq : splitChild? row19941Orientation.signs box19941_18_gram174_left 0 0 1 11 (34816164198942) true = box19941_18_gram175_right := by decide +kernel

private def box19941_18_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram175_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310))).map Grid.toRows)
private def box19941_18_gram176_run0 : Option (Grid 12) := box19941_18_gram176_run0Rows.map Grid.ofRows
private theorem box19941_18_gram176_run0_eq : (box19941_18_gram175_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310)) = box19941_18_gram176_run0 := by decide +kernel

private theorem box19941_18_gram176_run : box19941_18_gram175_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310) = box19941_18_gram176_run0 :=
  box19941_18_gram176_run0_eq

def box19941_18_gram176 : Tree 12 := .close 11 0x10535362653232515321502121b06320b253b031b310
private theorem box19941_18_gram176_checked : box19941_18_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram176_run (by decide +kernel)

private def box19941_18_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram175_right.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_18_gram177_run0 : Option (Grid 12) := box19941_18_gram177_run0Rows.map Grid.ofRows
private theorem box19941_18_gram177_run0_eq : (box19941_18_gram175_right.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_18_gram177_run0 := by decide +kernel

private theorem box19941_18_gram177_run : box19941_18_gram175_right.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_18_gram177_run0 :=
  box19941_18_gram177_run0_eq

def box19941_18_gram177 : Tree 12 := .close 2 0xb051b031
private theorem box19941_18_gram177_checked : box19941_18_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram177_run (by decide +kernel)

def box19941_18_gram175 : Tree 12 := .split 0 0x0 1 11 (34816164198942) box19941_18_gram176 box19941_18_gram177
private theorem box19941_18_gram175_checked : box19941_18_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram175_run box19941_18_gram175_left_eq box19941_18_gram175_right_eq box19941_18_gram176_checked box19941_18_gram177_checked

private theorem box19941_18_gram178_run : box19941_18_gram174_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram174_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram174_right

private def box19941_18_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_right 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram178_left : Option (Grid 12) := box19941_18_gram178_leftRows.map Grid.ofRows
private theorem box19941_18_gram178_left_eq : splitChild? row19941Orientation.signs box19941_18_gram174_right 0 0 1 11 (34816164198942) false = box19941_18_gram178_left := by decide +kernel

private def box19941_18_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram174_right 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram178_right : Option (Grid 12) := box19941_18_gram178_rightRows.map Grid.ofRows
private theorem box19941_18_gram178_right_eq : splitChild? row19941Orientation.signs box19941_18_gram174_right 0 0 1 11 (34816164198942) true = box19941_18_gram178_right := by decide +kernel

private def box19941_18_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram178_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310))).map Grid.toRows)
private def box19941_18_gram179_run0 : Option (Grid 12) := box19941_18_gram179_run0Rows.map Grid.ofRows
private theorem box19941_18_gram179_run0_eq : (box19941_18_gram178_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310)) = box19941_18_gram179_run0 := by decide +kernel

private theorem box19941_18_gram179_run : box19941_18_gram178_left.bind (run row19941Orientation.signs 11 0x10535362653232515321502121b06320b253b031b310) = box19941_18_gram179_run0 :=
  box19941_18_gram179_run0_eq

def box19941_18_gram179 : Tree 12 := .close 11 0x10535362653232515321502121b06320b253b031b310
private theorem box19941_18_gram179_checked : box19941_18_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram179_run (by decide +kernel)

private def box19941_18_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram178_right.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_18_gram180_run0 : Option (Grid 12) := box19941_18_gram180_run0Rows.map Grid.ofRows
private theorem box19941_18_gram180_run0_eq : (box19941_18_gram178_right.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_18_gram180_run0 := by decide +kernel

private theorem box19941_18_gram180_run : box19941_18_gram178_right.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_18_gram180_run0 :=
  box19941_18_gram180_run0_eq

def box19941_18_gram180 : Tree 12 := .close 2 0xb051b031
private theorem box19941_18_gram180_checked : box19941_18_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram180_run (by decide +kernel)

def box19941_18_gram178 : Tree 12 := .split 0 0x0 1 11 (34816164198942) box19941_18_gram179 box19941_18_gram180
private theorem box19941_18_gram178_checked : box19941_18_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram178_run box19941_18_gram178_left_eq box19941_18_gram178_right_eq box19941_18_gram179_checked box19941_18_gram180_checked

def box19941_18_gram174 : Tree 12 := .split 6 0xb052b253b310321021b0b052 4 11 (57813678873000) box19941_18_gram175 box19941_18_gram178
private theorem box19941_18_gram174_checked : box19941_18_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram174_run box19941_18_gram174_left_eq box19941_18_gram174_right_eq box19941_18_gram175_checked box19941_18_gram178_checked

def box19941_18_gram170 : Tree 12 := .split 4 0xb210b052b231b031 4 11 (46314921535971) box19941_18_gram171 box19941_18_gram174
private theorem box19941_18_gram170_checked : box19941_18_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram170_run box19941_18_gram170_left_eq box19941_18_gram170_right_eq box19941_18_gram171_checked box19941_18_gram174_checked

private def box19941_18_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram169_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_18_gram181_run0 : Option (Grid 12) := box19941_18_gram181_run0Rows.map Grid.ofRows
private theorem box19941_18_gram181_run0_eq : (box19941_18_gram169_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_18_gram181_run0 := by decide +kernel

private theorem box19941_18_gram181_run : box19941_18_gram169_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_18_gram181_run0 :=
  box19941_18_gram181_run0_eq

private def box19941_18_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram181_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram181_left : Option (Grid 12) := box19941_18_gram181_leftRows.map Grid.ofRows
private theorem box19941_18_gram181_left_eq : splitChild? row19941Orientation.signs box19941_18_gram181_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram181_left := by decide +kernel

private def box19941_18_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram181_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram181_right : Option (Grid 12) := box19941_18_gram181_rightRows.map Grid.ofRows
private theorem box19941_18_gram181_right_eq : splitChild? row19941Orientation.signs box19941_18_gram181_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram181_right := by decide +kernel

private theorem box19941_18_gram182_run : box19941_18_gram181_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram181_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram181_left

private def box19941_18_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram181_left 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram182_left : Option (Grid 12) := box19941_18_gram182_leftRows.map Grid.ofRows
private theorem box19941_18_gram182_left_eq : splitChild? row19941Orientation.signs box19941_18_gram181_left 0 0 4 11 (46314921535971) false = box19941_18_gram182_left := by decide +kernel

private def box19941_18_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram181_left 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram182_right : Option (Grid 12) := box19941_18_gram182_rightRows.map Grid.ofRows
private theorem box19941_18_gram182_right_eq : splitChild? row19941Orientation.signs box19941_18_gram181_left 0 0 4 11 (46314921535971) true = box19941_18_gram182_right := by decide +kernel

private def box19941_18_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram182_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1))).map Grid.toRows)
private def box19941_18_gram183_run0 : Option (Grid 12) := box19941_18_gram183_run0Rows.map Grid.ofRows
private theorem box19941_18_gram183_run0_eq : (box19941_18_gram182_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1)) = box19941_18_gram183_run0 := by decide +kernel

private theorem box19941_18_gram183_run : box19941_18_gram182_left.bind (run row19941Orientation.signs 5 0x54b343b143ba43b554b1) = box19941_18_gram183_run0 :=
  box19941_18_gram183_run0_eq

def box19941_18_gram183 : Tree 12 := .close 5 0x54b343b143ba43b554b1
private theorem box19941_18_gram183_checked : box19941_18_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram183_run (by decide +kernel)

private def box19941_18_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram182_right.bind (run row19941Orientation.signs 5 0x43baa3b143b5a1b454b1))).map Grid.toRows)
private def box19941_18_gram184_run0 : Option (Grid 12) := box19941_18_gram184_run0Rows.map Grid.ofRows
private theorem box19941_18_gram184_run0_eq : (box19941_18_gram182_right.bind (run row19941Orientation.signs 5 0x43baa3b143b5a1b454b1)) = box19941_18_gram184_run0 := by decide +kernel

private theorem box19941_18_gram184_run : box19941_18_gram182_right.bind (run row19941Orientation.signs 5 0x43baa3b143b5a1b454b1) = box19941_18_gram184_run0 :=
  box19941_18_gram184_run0_eq

private def box19941_18_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram184_run0 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram184_left : Option (Grid 12) := box19941_18_gram184_leftRows.map Grid.ofRows
private theorem box19941_18_gram184_left_eq : splitChild? row19941Orientation.signs box19941_18_gram184_run0 0 0 1 11 (57813678873000) false = box19941_18_gram184_left := by decide +kernel

private def box19941_18_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram184_run0 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram184_right : Option (Grid 12) := box19941_18_gram184_rightRows.map Grid.ofRows
private theorem box19941_18_gram184_right_eq : splitChild? row19941Orientation.signs box19941_18_gram184_run0 0 0 1 11 (57813678873000) true = box19941_18_gram184_right := by decide +kernel

private def box19941_18_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram184_left.bind (run row19941Orientation.signs 2 0x43b1b431))).map Grid.toRows)
private def box19941_18_gram185_run0 : Option (Grid 12) := box19941_18_gram185_run0Rows.map Grid.ofRows
private theorem box19941_18_gram185_run0_eq : (box19941_18_gram184_left.bind (run row19941Orientation.signs 2 0x43b1b431)) = box19941_18_gram185_run0 := by decide +kernel

private theorem box19941_18_gram185_run : box19941_18_gram184_left.bind (run row19941Orientation.signs 2 0x43b1b431) = box19941_18_gram185_run0 :=
  box19941_18_gram185_run0_eq

def box19941_18_gram185 : Tree 12 := .close 2 0x43b1b431
private theorem box19941_18_gram185_checked : box19941_18_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram185_run (by decide +kernel)

private def box19941_18_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram184_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231))).map Grid.toRows)
private def box19941_18_gram186_run0 : Option (Grid 12) := box19941_18_gram186_run0Rows.map Grid.ofRows
private theorem box19941_18_gram186_run0_eq : (box19941_18_gram184_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231)) = box19941_18_gram186_run0 := by decide +kernel

private theorem box19941_18_gram186_run : box19941_18_gram184_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231) = box19941_18_gram186_run0 :=
  box19941_18_gram186_run0_eq

def box19941_18_gram186 : Tree 12 := .close 8 0xb031b02121303210215353b1b051b231
private theorem box19941_18_gram186_checked : box19941_18_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram186_run (by decide +kernel)

def box19941_18_gram184 : Tree 12 := .split 5 0x43baa3b143b5a1b454b1 1 11 (57813678873000) box19941_18_gram185 box19941_18_gram186
private theorem box19941_18_gram184_checked : box19941_18_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram184_run box19941_18_gram184_left_eq box19941_18_gram184_right_eq box19941_18_gram185_checked box19941_18_gram186_checked

def box19941_18_gram182 : Tree 12 := .split 0 0x0 4 11 (46314921535971) box19941_18_gram183 box19941_18_gram184
private theorem box19941_18_gram182_checked : box19941_18_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram182_run box19941_18_gram182_left_eq box19941_18_gram182_right_eq box19941_18_gram183_checked box19941_18_gram184_checked

private def box19941_18_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram181_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_18_gram187_run0 : Option (Grid 12) := box19941_18_gram187_run0Rows.map Grid.ofRows
private theorem box19941_18_gram187_run0_eq : (box19941_18_gram181_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_18_gram187_run0 := by decide +kernel

private theorem box19941_18_gram187_run : box19941_18_gram181_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_18_gram187_run0 :=
  box19941_18_gram187_run0_eq

def box19941_18_gram187 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_18_gram187_checked : box19941_18_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram187_run (by decide +kernel)

def box19941_18_gram181 : Tree 12 := .split 1 0xb051 3 11 (-92309950884087) box19941_18_gram182 box19941_18_gram187
private theorem box19941_18_gram181_checked : box19941_18_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram181_run box19941_18_gram181_left_eq box19941_18_gram181_right_eq box19941_18_gram182_checked box19941_18_gram187_checked

def box19941_18_gram169 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram170 box19941_18_gram181
private theorem box19941_18_gram169_checked : box19941_18_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram168_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram169_run box19941_18_gram169_left_eq box19941_18_gram169_right_eq box19941_18_gram170_checked box19941_18_gram181_checked

private theorem box19941_18_gram188_run : box19941_18_gram168_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram168_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram168_right

private def box19941_18_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram168_right 0 0 1 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram188_left : Option (Grid 12) := box19941_18_gram188_leftRows.map Grid.ofRows
private theorem box19941_18_gram188_left_eq : splitChild? row19941Orientation.signs box19941_18_gram168_right 0 0 1 11 (46314921535971) false = box19941_18_gram188_left := by decide +kernel

private def box19941_18_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram168_right 0 0 1 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram188_right : Option (Grid 12) := box19941_18_gram188_rightRows.map Grid.ofRows
private theorem box19941_18_gram188_right_eq : splitChild? row19941Orientation.signs box19941_18_gram168_right 0 0 1 11 (46314921535971) true = box19941_18_gram188_right := by decide +kernel

private def box19941_18_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram188_left.bind (run row19941Orientation.signs 19 0xb2532153b0523210b253215321b0b310321065b2b652b05221b0b253b052b210b051b231b031))).map Grid.toRows)
private def box19941_18_gram189_run0 : Option (Grid 12) := box19941_18_gram189_run0Rows.map Grid.ofRows
private theorem box19941_18_gram189_run0_eq : (box19941_18_gram188_left.bind (run row19941Orientation.signs 19 0xb2532153b0523210b253215321b0b310321065b2b652b05221b0b253b052b210b051b231b031)) = box19941_18_gram189_run0 := by decide +kernel

private theorem box19941_18_gram189_run : box19941_18_gram188_left.bind (run row19941Orientation.signs 19 0xb2532153b0523210b253215321b0b310321065b2b652b05221b0b253b052b210b051b231b031) = box19941_18_gram189_run0 :=
  box19941_18_gram189_run0_eq

private def box19941_18_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram189_run0 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram189_left : Option (Grid 12) := box19941_18_gram189_leftRows.map Grid.ofRows
private theorem box19941_18_gram189_left_eq : splitChild? row19941Orientation.signs box19941_18_gram189_run0 0 0 4 11 (92309950884086) false = box19941_18_gram189_left := by decide +kernel

private def box19941_18_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram189_run0 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram189_right : Option (Grid 12) := box19941_18_gram189_rightRows.map Grid.ofRows
private theorem box19941_18_gram189_right_eq : splitChild? row19941Orientation.signs box19941_18_gram189_run0 0 0 4 11 (92309950884086) true = box19941_18_gram189_right := by decide +kernel

private theorem box19941_18_gram190_run : box19941_18_gram189_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram189_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram189_left

private def box19941_18_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram189_left 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram190_left : Option (Grid 12) := box19941_18_gram190_leftRows.map Grid.ofRows
private theorem box19941_18_gram190_left_eq : splitChild? row19941Orientation.signs box19941_18_gram189_left 0 0 1 11 (34816164198942) false = box19941_18_gram190_left := by decide +kernel

private def box19941_18_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram189_left 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram190_right : Option (Grid 12) := box19941_18_gram190_rightRows.map Grid.ofRows
private theorem box19941_18_gram190_right_eq : splitChild? row19941Orientation.signs box19941_18_gram189_left 0 0 1 11 (34816164198942) true = box19941_18_gram190_right := by decide +kernel

private def box19941_18_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram190_left.bind (run row19941Orientation.signs 8 0x10535362653232515321502121b0b031))).map Grid.toRows)
private def box19941_18_gram191_run0 : Option (Grid 12) := box19941_18_gram191_run0Rows.map Grid.ofRows
private theorem box19941_18_gram191_run0_eq : (box19941_18_gram190_left.bind (run row19941Orientation.signs 8 0x10535362653232515321502121b0b031)) = box19941_18_gram191_run0 := by decide +kernel

private theorem box19941_18_gram191_run : box19941_18_gram190_left.bind (run row19941Orientation.signs 8 0x10535362653232515321502121b0b031) = box19941_18_gram191_run0 :=
  box19941_18_gram191_run0_eq

def box19941_18_gram191 : Tree 12 := .close 8 0x10535362653232515321502121b0b031
private theorem box19941_18_gram191_checked : box19941_18_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram190_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram191_run (by decide +kernel)

private def box19941_18_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram190_right.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_18_gram192_run0 : Option (Grid 12) := box19941_18_gram192_run0Rows.map Grid.ofRows
private theorem box19941_18_gram192_run0_eq : (box19941_18_gram190_right.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_18_gram192_run0 := by decide +kernel

private theorem box19941_18_gram192_run : box19941_18_gram190_right.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_18_gram192_run0 :=
  box19941_18_gram192_run0_eq

def box19941_18_gram192 : Tree 12 := .close 2 0xb051b031
private theorem box19941_18_gram192_checked : box19941_18_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram192_run (by decide +kernel)

def box19941_18_gram190 : Tree 12 := .split 0 0x0 1 11 (34816164198942) box19941_18_gram191 box19941_18_gram192
private theorem box19941_18_gram190_checked : box19941_18_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram189_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram190_run box19941_18_gram190_left_eq box19941_18_gram190_right_eq box19941_18_gram191_checked box19941_18_gram192_checked

private def box19941_18_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram189_right.bind (run row19941Orientation.signs 32 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b07321535362b7a121b0b310321071b3b0732153b052b7a121b06320b310321071b3b073b2532153b05270b1b7a121b0b3103210a1b4b2532153b05221b0b3103210))).map Grid.toRows)
private def box19941_18_gram193_run0 : Option (Grid 12) := box19941_18_gram193_run0Rows.map Grid.ofRows
private theorem box19941_18_gram193_run0_eq : (box19941_18_gram189_right.bind (run row19941Orientation.signs 32 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b07321535362b7a121b0b310321071b3b0732153b052b7a121b06320b310321071b3b073b2532153b05270b1b7a121b0b3103210a1b4b2532153b05221b0b3103210)) = box19941_18_gram193_run0 := by decide +kernel

private def box19941_18_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram193_run0.bind (run row19941Orientation.signs 16 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b073))).map Grid.toRows)
private def box19941_18_gram193_run32 : Option (Grid 12) := box19941_18_gram193_run32Rows.map Grid.ofRows
private theorem box19941_18_gram193_run32_eq : (box19941_18_gram193_run0.bind (run row19941Orientation.signs 16 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b073)) = box19941_18_gram193_run32 := by decide +kernel

private theorem box19941_18_gram193_run : box19941_18_gram189_right.bind (run row19941Orientation.signs 48 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b07321535362b7a121b0b310321071b3b0732153b052b7a121b06320b310321071b3b073b2532153b05270b1b7a121b0b3103210a1b4b2532153b05221b0b3103210) = box19941_18_gram193_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b07321535362b7a121b0b310321071b3b0732153b052b7a121b06320b310321071b3b073b2532153b05270b1b7a121b0b3103210a1b4b2532153b05221b0b3103210 box19941_18_gram193_run0_eq (box19941_18_gram193_run32_eq)

def box19941_18_gram193 : Tree 12 := .close 48 0x52b3b25353626532b310321021535362b0523210b2532153536221b03210b07321535362b7a121b0b310321071b3b0732153b052b7a121b06320b310321071b3b073b2532153b05270b1b7a121b0b3103210a1b4b2532153b05221b0b3103210
private theorem box19941_18_gram193_checked : box19941_18_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram193_run (by decide +kernel)

def box19941_18_gram189 : Tree 12 := .split 19 0xb2532153b0523210b253215321b0b310321065b2b652b05221b0b253b052b210b051b231b031 4 11 (92309950884086) box19941_18_gram190 box19941_18_gram193
private theorem box19941_18_gram189_checked : box19941_18_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram188_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram189_run box19941_18_gram189_left_eq box19941_18_gram189_right_eq box19941_18_gram190_checked box19941_18_gram193_checked

private def box19941_18_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram188_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_18_gram194_run0 : Option (Grid 12) := box19941_18_gram194_run0Rows.map Grid.ofRows
private theorem box19941_18_gram194_run0_eq : (box19941_18_gram188_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_18_gram194_run0 := by decide +kernel

private theorem box19941_18_gram194_run : box19941_18_gram188_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_18_gram194_run0 :=
  box19941_18_gram194_run0_eq

private def box19941_18_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram194_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram194_left : Option (Grid 12) := box19941_18_gram194_leftRows.map Grid.ofRows
private theorem box19941_18_gram194_left_eq : splitChild? row19941Orientation.signs box19941_18_gram194_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram194_left := by decide +kernel

private def box19941_18_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram194_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram194_right : Option (Grid 12) := box19941_18_gram194_rightRows.map Grid.ofRows
private theorem box19941_18_gram194_right_eq : splitChild? row19941Orientation.signs box19941_18_gram194_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram194_right := by decide +kernel

private theorem box19941_18_gram195_run : box19941_18_gram194_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram194_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram194_left

private def box19941_18_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram194_left 0 0 4 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram195_left : Option (Grid 12) := box19941_18_gram195_leftRows.map Grid.ofRows
private theorem box19941_18_gram195_left_eq : splitChild? row19941Orientation.signs box19941_18_gram194_left 0 0 4 11 (92309950884086) false = box19941_18_gram195_left := by decide +kernel

private def box19941_18_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram194_left 0 0 4 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram195_right : Option (Grid 12) := box19941_18_gram195_rightRows.map Grid.ofRows
private theorem box19941_18_gram195_right_eq : splitChild? row19941Orientation.signs box19941_18_gram194_left 0 0 4 11 (92309950884086) true = box19941_18_gram195_right := by decide +kernel

private theorem box19941_18_gram196_run : box19941_18_gram195_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram195_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram195_left

private def box19941_18_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram195_left 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram196_left : Option (Grid 12) := box19941_18_gram196_leftRows.map Grid.ofRows
private theorem box19941_18_gram196_left_eq : splitChild? row19941Orientation.signs box19941_18_gram195_left 0 0 1 11 (57813678873000) false = box19941_18_gram196_left := by decide +kernel

private def box19941_18_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram195_left 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram196_right : Option (Grid 12) := box19941_18_gram196_rightRows.map Grid.ofRows
private theorem box19941_18_gram196_right_eq : splitChild? row19941Orientation.signs box19941_18_gram195_left 0 0 1 11 (57813678873000) true = box19941_18_gram196_right := by decide +kernel

private def box19941_18_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram196_left.bind (run row19941Orientation.signs 4 0x312032b553b1b231))).map Grid.toRows)
private def box19941_18_gram197_run0 : Option (Grid 12) := box19941_18_gram197_run0Rows.map Grid.ofRows
private theorem box19941_18_gram197_run0_eq : (box19941_18_gram196_left.bind (run row19941Orientation.signs 4 0x312032b553b1b231)) = box19941_18_gram197_run0 := by decide +kernel

private theorem box19941_18_gram197_run : box19941_18_gram196_left.bind (run row19941Orientation.signs 4 0x312032b553b1b231) = box19941_18_gram197_run0 :=
  box19941_18_gram197_run0_eq

def box19941_18_gram197 : Tree 12 := .close 4 0x312032b553b1b231
private theorem box19941_18_gram197_checked : box19941_18_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram196_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram197_run (by decide +kernel)

private def box19941_18_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram196_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231))).map Grid.toRows)
private def box19941_18_gram198_run0 : Option (Grid 12) := box19941_18_gram198_run0Rows.map Grid.ofRows
private theorem box19941_18_gram198_run0_eq : (box19941_18_gram196_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231)) = box19941_18_gram198_run0 := by decide +kernel

private theorem box19941_18_gram198_run : box19941_18_gram196_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231) = box19941_18_gram198_run0 :=
  box19941_18_gram198_run0_eq

def box19941_18_gram198 : Tree 12 := .close 8 0xb031b02121303210215353b1b051b231
private theorem box19941_18_gram198_checked : box19941_18_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram196_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram198_run (by decide +kernel)

def box19941_18_gram196 : Tree 12 := .split 0 0x0 1 11 (57813678873000) box19941_18_gram197 box19941_18_gram198
private theorem box19941_18_gram196_checked : box19941_18_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram196_run box19941_18_gram196_left_eq box19941_18_gram196_right_eq box19941_18_gram197_checked box19941_18_gram198_checked

private def box19941_18_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram195_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_18_gram199_run0 : Option (Grid 12) := box19941_18_gram199_run0Rows.map Grid.ofRows
private theorem box19941_18_gram199_run0_eq : (box19941_18_gram195_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_18_gram199_run0 := by decide +kernel

private theorem box19941_18_gram199_run : box19941_18_gram195_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_18_gram199_run0 :=
  box19941_18_gram199_run0_eq

private def box19941_18_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram199_run0 0 0 1 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram199_left : Option (Grid 12) := box19941_18_gram199_leftRows.map Grid.ofRows
private theorem box19941_18_gram199_left_eq : splitChild? row19941Orientation.signs box19941_18_gram199_run0 0 0 1 11 (57813678873000) false = box19941_18_gram199_left := by decide +kernel

private def box19941_18_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram199_run0 0 0 1 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram199_right : Option (Grid 12) := box19941_18_gram199_rightRows.map Grid.ofRows
private theorem box19941_18_gram199_right_eq : splitChild? row19941Orientation.signs box19941_18_gram199_run0 0 0 1 11 (57813678873000) true = box19941_18_gram199_right := by decide +kernel

private def box19941_18_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram199_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731))).map Grid.toRows)
private def box19941_18_gram200_run0 : Option (Grid 12) := box19941_18_gram200_run0Rows.map Grid.ofRows
private theorem box19941_18_gram200_run0_eq : (box19941_18_gram199_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731)) = box19941_18_gram200_run0 := by decide +kernel

private theorem box19941_18_gram200_run : box19941_18_gram199_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731) = box19941_18_gram200_run0 :=
  box19941_18_gram200_run0_eq

def box19941_18_gram200 : Tree 12 := .close 5 0xb07370b1b7a1b051b731
private theorem box19941_18_gram200_checked : box19941_18_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram200_run (by decide +kernel)

private def box19941_18_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram199_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231))).map Grid.toRows)
private def box19941_18_gram201_run0 : Option (Grid 12) := box19941_18_gram201_run0Rows.map Grid.ofRows
private theorem box19941_18_gram201_run0_eq : (box19941_18_gram199_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231)) = box19941_18_gram201_run0 := by decide +kernel

private theorem box19941_18_gram201_run : box19941_18_gram199_right.bind (run row19941Orientation.signs 8 0xb031b02121303210215353b1b051b231) = box19941_18_gram201_run0 :=
  box19941_18_gram201_run0_eq

def box19941_18_gram201 : Tree 12 := .close 8 0xb031b02121303210215353b1b051b231
private theorem box19941_18_gram201_checked : box19941_18_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram201_run (by decide +kernel)

def box19941_18_gram199 : Tree 12 := .split 1 0xa1b4 1 11 (57813678873000) box19941_18_gram200 box19941_18_gram201
private theorem box19941_18_gram199_checked : box19941_18_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram199_run box19941_18_gram199_left_eq box19941_18_gram199_right_eq box19941_18_gram200_checked box19941_18_gram201_checked

def box19941_18_gram195 : Tree 12 := .split 0 0x0 4 11 (92309950884086) box19941_18_gram196 box19941_18_gram199
private theorem box19941_18_gram195_checked : box19941_18_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram194_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram195_run box19941_18_gram195_left_eq box19941_18_gram195_right_eq box19941_18_gram196_checked box19941_18_gram199_checked

private def box19941_18_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram194_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_18_gram202_run0 : Option (Grid 12) := box19941_18_gram202_run0Rows.map Grid.ofRows
private theorem box19941_18_gram202_run0_eq : (box19941_18_gram194_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_18_gram202_run0 := by decide +kernel

private theorem box19941_18_gram202_run : box19941_18_gram194_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_18_gram202_run0 :=
  box19941_18_gram202_run0_eq

def box19941_18_gram202 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_18_gram202_checked : box19941_18_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram202_run (by decide +kernel)

def box19941_18_gram194 : Tree 12 := .split 1 0xb051 3 11 (-92309950884087) box19941_18_gram195 box19941_18_gram202
private theorem box19941_18_gram194_checked : box19941_18_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram188_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram194_run box19941_18_gram194_left_eq box19941_18_gram194_right_eq box19941_18_gram195_checked box19941_18_gram202_checked

def box19941_18_gram188 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram189 box19941_18_gram194
private theorem box19941_18_gram188_checked : box19941_18_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram168_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram188_run box19941_18_gram188_left_eq box19941_18_gram188_right_eq box19941_18_gram189_checked box19941_18_gram194_checked

def box19941_18_gram168 : Tree 12 := .split 0 0x0 4 11 (69312436210029) box19941_18_gram169 box19941_18_gram188
private theorem box19941_18_gram168_checked : box19941_18_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram167_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram168_run box19941_18_gram168_left_eq box19941_18_gram168_right_eq box19941_18_gram169_checked box19941_18_gram188_checked

private def box19941_18_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram167_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_18_gram203_run0 : Option (Grid 12) := box19941_18_gram203_run0Rows.map Grid.ofRows
private theorem box19941_18_gram203_run0_eq : (box19941_18_gram167_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_18_gram203_run0 := by decide +kernel

private theorem box19941_18_gram203_run : box19941_18_gram167_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_18_gram203_run0 :=
  box19941_18_gram203_run0_eq

def box19941_18_gram203 : Tree 12 := .close 2 0xb253b231
private theorem box19941_18_gram203_checked : box19941_18_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram203_run (by decide +kernel)

def box19941_18_gram167 : Tree 12 := .split 0 0x0 3 11 (-69312436210029) box19941_18_gram168 box19941_18_gram203
theorem box19941_18_gram167_checked : box19941_18_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram167_run box19941_18_gram167_left_eq box19941_18_gram167_right_eq box19941_18_gram168_checked box19941_18_gram203_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
