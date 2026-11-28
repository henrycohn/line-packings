module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram165_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram166_run0 : Option (Grid 12) := box27034_0_gram166_run0Rows.map Grid.ofRows
private theorem box27034_0_gram166_run0_eq : (box27034_0_gram165_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram166_run0 := by decide +kernel

private theorem box27034_0_gram166_run : box27034_0_gram165_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram166_run0 :=
  box27034_0_gram166_run0_eq

private def box27034_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_run0 0 0 0 11 (60506952112072) false).map Grid.toRows)
private def box27034_0_gram166_left : Option (Grid 12) := box27034_0_gram166_leftRows.map Grid.ofRows
private theorem box27034_0_gram166_left_eq : splitChild? row27034Orientation.signs box27034_0_gram166_run0 0 0 0 11 (60506952112072) false = box27034_0_gram166_left := by decide +kernel

private def box27034_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_run0 0 0 0 11 (60506952112072) true).map Grid.toRows)
private def box27034_0_gram166_right : Option (Grid 12) := box27034_0_gram166_rightRows.map Grid.ofRows
private theorem box27034_0_gram166_right_eq : splitChild? row27034Orientation.signs box27034_0_gram166_run0 0 0 0 11 (60506952112072) true = box27034_0_gram166_right := by decide +kernel

private theorem box27034_0_gram167_run : box27034_0_gram166_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram166_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram166_left

private def box27034_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_left 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram167_left : Option (Grid 12) := box27034_0_gram167_leftRows.map Grid.ofRows
private theorem box27034_0_gram167_left_eq : splitChild? row27034Orientation.signs box27034_0_gram166_left 0 0 0 6 (156520458802562) false = box27034_0_gram167_left := by decide +kernel

private def box27034_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_left 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram167_right : Option (Grid 12) := box27034_0_gram167_rightRows.map Grid.ofRows
private theorem box27034_0_gram167_right_eq : splitChild? row27034Orientation.signs box27034_0_gram166_left 0 0 0 6 (156520458802562) true = box27034_0_gram167_right := by decide +kernel

private def box27034_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram167_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_0_gram168_run0 : Option (Grid 12) := box27034_0_gram168_run0Rows.map Grid.ofRows
private theorem box27034_0_gram168_run0_eq : (box27034_0_gram167_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_0_gram168_run0 := by decide +kernel

private theorem box27034_0_gram168_run : box27034_0_gram167_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_0_gram168_run0 :=
  box27034_0_gram168_run0_eq

private def box27034_0_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram168_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram168_left : Option (Grid 12) := box27034_0_gram168_leftRows.map Grid.ofRows
private theorem box27034_0_gram168_left_eq : splitChild? row27034Orientation.signs box27034_0_gram168_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram168_left := by decide +kernel

private def box27034_0_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram168_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram168_right : Option (Grid 12) := box27034_0_gram168_rightRows.map Grid.ofRows
private theorem box27034_0_gram168_right_eq : splitChild? row27034Orientation.signs box27034_0_gram168_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram168_right := by decide +kernel

private def box27034_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram168_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram169_run0 : Option (Grid 12) := box27034_0_gram169_run0Rows.map Grid.ofRows
private theorem box27034_0_gram169_run0_eq : (box27034_0_gram168_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram169_run0 := by decide +kernel

private theorem box27034_0_gram169_run : box27034_0_gram168_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram169_run0 :=
  box27034_0_gram169_run0_eq

private def box27034_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram169_run0 0 0 0 11 (36565224289843) false).map Grid.toRows)
private def box27034_0_gram169_left : Option (Grid 12) := box27034_0_gram169_leftRows.map Grid.ofRows
private theorem box27034_0_gram169_left_eq : splitChild? row27034Orientation.signs box27034_0_gram169_run0 0 0 0 11 (36565224289843) false = box27034_0_gram169_left := by decide +kernel

private def box27034_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram169_run0 0 0 0 11 (36565224289843) true).map Grid.toRows)
private def box27034_0_gram169_right : Option (Grid 12) := box27034_0_gram169_rightRows.map Grid.ofRows
private theorem box27034_0_gram169_right_eq : splitChild? row27034Orientation.signs box27034_0_gram169_run0 0 0 0 11 (36565224289843) true = box27034_0_gram169_right := by decide +kernel

private def box27034_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram169_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram170_run0 : Option (Grid 12) := box27034_0_gram170_run0Rows.map Grid.ofRows
private theorem box27034_0_gram170_run0_eq : (box27034_0_gram169_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram170_run0 := by decide +kernel

private theorem box27034_0_gram170_run : box27034_0_gram169_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram170_run0 :=
  box27034_0_gram170_run0_eq

private def box27034_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram170_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram170_left : Option (Grid 12) := box27034_0_gram170_leftRows.map Grid.ofRows
private theorem box27034_0_gram170_left_eq : splitChild? row27034Orientation.signs box27034_0_gram170_run0 0 0 0 6 (132702028681120) false = box27034_0_gram170_left := by decide +kernel

private def box27034_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram170_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram170_right : Option (Grid 12) := box27034_0_gram170_rightRows.map Grid.ofRows
private theorem box27034_0_gram170_right_eq : splitChild? row27034Orientation.signs box27034_0_gram170_run0 0 0 0 6 (132702028681120) true = box27034_0_gram170_right := by decide +kernel

private def box27034_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram170_left.bind (run row27034Orientation.signs 3 0x90b69062b260))).map Grid.toRows)
private def box27034_0_gram171_run0 : Option (Grid 12) := box27034_0_gram171_run0Rows.map Grid.ofRows
private theorem box27034_0_gram171_run0_eq : (box27034_0_gram170_left.bind (run row27034Orientation.signs 3 0x90b69062b260)) = box27034_0_gram171_run0 := by decide +kernel

private theorem box27034_0_gram171_run : box27034_0_gram170_left.bind (run row27034Orientation.signs 3 0x90b69062b260) = box27034_0_gram171_run0 :=
  box27034_0_gram171_run0_eq

private def box27034_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram171_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram171_left : Option (Grid 12) := box27034_0_gram171_leftRows.map Grid.ofRows
private theorem box27034_0_gram171_left_eq : splitChild? row27034Orientation.signs box27034_0_gram171_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram171_left := by decide +kernel

private def box27034_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram171_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram171_right : Option (Grid 12) := box27034_0_gram171_rightRows.map Grid.ofRows
private theorem box27034_0_gram171_right_eq : splitChild? row27034Orientation.signs box27034_0_gram171_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram171_right := by decide +kernel

private def box27034_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram171_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460))).map Grid.toRows)
private def box27034_0_gram172_run0 : Option (Grid 12) := box27034_0_gram172_run0Rows.map Grid.ofRows
private theorem box27034_0_gram172_run0_eq : (box27034_0_gram171_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460)) = box27034_0_gram172_run0 := by decide +kernel

private theorem box27034_0_gram172_run : box27034_0_gram171_left.bind (run row27034Orientation.signs 6 0x6240429692b6b96442b0b460) = box27034_0_gram172_run0 :=
  box27034_0_gram172_run0_eq

def box27034_0_gram172 : Tree 12 := .close 6 0x6240429692b6b96442b0b460
private theorem box27034_0_gram172_checked : box27034_0_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram172_run (by decide +kernel)

private def box27034_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram171_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_0_gram173_run0 : Option (Grid 12) := box27034_0_gram173_run0Rows.map Grid.ofRows
private theorem box27034_0_gram173_run0_eq : (box27034_0_gram171_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_0_gram173_run0 := by decide +kernel

private theorem box27034_0_gram173_run : box27034_0_gram171_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_0_gram173_run0 :=
  box27034_0_gram173_run0_eq

def box27034_0_gram173 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_0_gram173_checked : box27034_0_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram173_run (by decide +kernel)

def box27034_0_gram171 : Tree 12 := .split 3 0x90b69062b260 4 6 (-180338888924004) box27034_0_gram172 box27034_0_gram173
private theorem box27034_0_gram171_checked : box27034_0_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram171_run box27034_0_gram171_left_eq box27034_0_gram171_right_eq box27034_0_gram172_checked box27034_0_gram173_checked

private def box27034_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram170_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340))).map Grid.toRows)
private def box27034_0_gram174_run0 : Option (Grid 12) := box27034_0_gram174_run0Rows.map Grid.ofRows
private theorem box27034_0_gram174_run0_eq : (box27034_0_gram170_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340)) = box27034_0_gram174_run0 := by decide +kernel

private theorem box27034_0_gram174_run : box27034_0_gram170_right.bind (run row27034Orientation.signs 4 0x9364b460b2606340) = box27034_0_gram174_run0 :=
  box27034_0_gram174_run0_eq

private def box27034_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram174_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram174_left : Option (Grid 12) := box27034_0_gram174_leftRows.map Grid.ofRows
private theorem box27034_0_gram174_left_eq : splitChild? row27034Orientation.signs box27034_0_gram174_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram174_left := by decide +kernel

private def box27034_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram174_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram174_right : Option (Grid 12) := box27034_0_gram174_rightRows.map Grid.ofRows
private theorem box27034_0_gram174_right_eq : splitChild? row27034Orientation.signs box27034_0_gram174_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram174_right := by decide +kernel

private def box27034_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram174_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460))).map Grid.toRows)
private def box27034_0_gram175_run0 : Option (Grid 12) := box27034_0_gram175_run0Rows.map Grid.ofRows
private theorem box27034_0_gram175_run0_eq : (box27034_0_gram174_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460)) = box27034_0_gram175_run0 := by decide +kernel

private theorem box27034_0_gram175_run : box27034_0_gram174_left.bind (run row27034Orientation.signs 5 0xb094906292b6b964b460) = box27034_0_gram175_run0 :=
  box27034_0_gram175_run0_eq

def box27034_0_gram175 : Tree 12 := .close 5 0xb094906292b6b964b460
private theorem box27034_0_gram175_checked : box27034_0_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram174_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram175_run (by decide +kernel)

private def box27034_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram174_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063))).map Grid.toRows)
private def box27034_0_gram176_run0 : Option (Grid 12) := box27034_0_gram176_run0Rows.map Grid.ofRows
private theorem box27034_0_gram176_run0_eq : (box27034_0_gram174_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063)) = box27034_0_gram176_run0 := by decide +kernel

private theorem box27034_0_gram176_run : box27034_0_gram174_right.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b9649063) = box27034_0_gram176_run0 :=
  box27034_0_gram176_run0_eq

def box27034_0_gram176 : Tree 12 := .close 7 0x9064906292b092b690b4b9649063
private theorem box27034_0_gram176_checked : box27034_0_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram176_run (by decide +kernel)

def box27034_0_gram174 : Tree 12 := .split 4 0x9364b460b2606340 4 6 (-180338888924004) box27034_0_gram175 box27034_0_gram176
private theorem box27034_0_gram174_checked : box27034_0_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram170_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram174_run box27034_0_gram174_left_eq box27034_0_gram174_right_eq box27034_0_gram175_checked box27034_0_gram176_checked

def box27034_0_gram170 : Tree 12 := .split 1 0xb410 0 6 (132702028681120) box27034_0_gram171 box27034_0_gram174
private theorem box27034_0_gram170_checked : box27034_0_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram169_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram170_run box27034_0_gram170_left_eq box27034_0_gram170_right_eq box27034_0_gram171_checked box27034_0_gram174_checked

private def box27034_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram169_right.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_0_gram177_run0 : Option (Grid 12) := box27034_0_gram177_run0Rows.map Grid.ofRows
private theorem box27034_0_gram177_run0_eq : (box27034_0_gram169_right.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_0_gram177_run0 := by decide +kernel

private theorem box27034_0_gram177_run : box27034_0_gram169_right.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_0_gram177_run0 :=
  box27034_0_gram177_run0_eq

private def box27034_0_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram177_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram177_left : Option (Grid 12) := box27034_0_gram177_leftRows.map Grid.ofRows
private theorem box27034_0_gram177_left_eq : splitChild? row27034Orientation.signs box27034_0_gram177_run0 0 0 0 6 (132702028681120) false = box27034_0_gram177_left := by decide +kernel

private def box27034_0_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram177_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram177_right : Option (Grid 12) := box27034_0_gram177_rightRows.map Grid.ofRows
private theorem box27034_0_gram177_right_eq : splitChild? row27034Orientation.signs box27034_0_gram177_run0 0 0 0 6 (132702028681120) true = box27034_0_gram177_right := by decide +kernel

private def box27034_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram177_left.bind (run row27034Orientation.signs 3 0x321021b0b260))).map Grid.toRows)
private def box27034_0_gram178_run0 : Option (Grid 12) := box27034_0_gram178_run0Rows.map Grid.ofRows
private theorem box27034_0_gram178_run0_eq : (box27034_0_gram177_left.bind (run row27034Orientation.signs 3 0x321021b0b260)) = box27034_0_gram178_run0 := by decide +kernel

private theorem box27034_0_gram178_run : box27034_0_gram177_left.bind (run row27034Orientation.signs 3 0x321021b0b260) = box27034_0_gram178_run0 :=
  box27034_0_gram178_run0_eq

private def box27034_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram178_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram178_left : Option (Grid 12) := box27034_0_gram178_leftRows.map Grid.ofRows
private theorem box27034_0_gram178_left_eq : splitChild? row27034Orientation.signs box27034_0_gram178_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram178_left := by decide +kernel

private def box27034_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram178_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram178_right : Option (Grid 12) := box27034_0_gram178_rightRows.map Grid.ofRows
private theorem box27034_0_gram178_right_eq : splitChild? row27034Orientation.signs box27034_0_gram178_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram178_right := by decide +kernel

private def box27034_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram178_left.bind (run row27034Orientation.signs 24 0x9642423192b0b96021403210429690b4b96492b3b963906242b021b0b340b14092b690b6b4966394b9649364b4606340))).map Grid.toRows)
private def box27034_0_gram179_run0 : Option (Grid 12) := box27034_0_gram179_run0Rows.map Grid.ofRows
private theorem box27034_0_gram179_run0_eq : (box27034_0_gram178_left.bind (run row27034Orientation.signs 24 0x9642423192b0b96021403210429690b4b96492b3b963906242b021b0b340b14092b690b6b4966394b9649364b4606340)) = box27034_0_gram179_run0 := by decide +kernel

private theorem box27034_0_gram179_run : box27034_0_gram178_left.bind (run row27034Orientation.signs 24 0x9642423192b0b96021403210429690b4b96492b3b963906242b021b0b340b14092b690b6b4966394b9649364b4606340) = box27034_0_gram179_run0 :=
  box27034_0_gram179_run0_eq

def box27034_0_gram179 : Tree 12 := .close 24 0x9642423192b0b96021403210429690b4b96492b3b963906242b021b0b340b14092b690b6b4966394b9649364b4606340
private theorem box27034_0_gram179_checked : box27034_0_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram179_run (by decide +kernel)

private def box27034_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram178_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_0_gram180_run0 : Option (Grid 12) := box27034_0_gram180_run0Rows.map Grid.ofRows
private theorem box27034_0_gram180_run0_eq : (box27034_0_gram178_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340)) = box27034_0_gram180_run0 := by decide +kernel

private theorem box27034_0_gram180_run : box27034_0_gram178_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340) = box27034_0_gram180_run0 :=
  box27034_0_gram180_run0_eq

def box27034_0_gram180 : Tree 12 := .close 8 0x209692b490b4b964906342b0b4606340
private theorem box27034_0_gram180_checked : box27034_0_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram180_run (by decide +kernel)

def box27034_0_gram178 : Tree 12 := .split 3 0x321021b0b260 4 6 (-180338888924004) box27034_0_gram179 box27034_0_gram180
private theorem box27034_0_gram178_checked : box27034_0_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram177_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram178_run box27034_0_gram178_left_eq box27034_0_gram178_right_eq box27034_0_gram179_checked box27034_0_gram180_checked

private def box27034_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram177_right.bind (run row27034Orientation.signs 3 0x9364b2606340))).map Grid.toRows)
private def box27034_0_gram181_run0 : Option (Grid 12) := box27034_0_gram181_run0Rows.map Grid.ofRows
private theorem box27034_0_gram181_run0_eq : (box27034_0_gram177_right.bind (run row27034Orientation.signs 3 0x9364b2606340)) = box27034_0_gram181_run0 := by decide +kernel

private theorem box27034_0_gram181_run : box27034_0_gram177_right.bind (run row27034Orientation.signs 3 0x9364b2606340) = box27034_0_gram181_run0 :=
  box27034_0_gram181_run0_eq

private def box27034_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram181_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram181_left : Option (Grid 12) := box27034_0_gram181_leftRows.map Grid.ofRows
private theorem box27034_0_gram181_left_eq : splitChild? row27034Orientation.signs box27034_0_gram181_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram181_left := by decide +kernel

private def box27034_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram181_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram181_right : Option (Grid 12) := box27034_0_gram181_rightRows.map Grid.ofRows
private theorem box27034_0_gram181_right_eq : splitChild? row27034Orientation.signs box27034_0_gram181_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram181_right := by decide +kernel

private def box27034_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram181_left.bind (run row27034Orientation.signs 15 0x302121b03240b140b42032104296423121b0b140321092b6b96421b0b460))).map Grid.toRows)
private def box27034_0_gram182_run0 : Option (Grid 12) := box27034_0_gram182_run0Rows.map Grid.ofRows
private theorem box27034_0_gram182_run0_eq : (box27034_0_gram181_left.bind (run row27034Orientation.signs 15 0x302121b03240b140b42032104296423121b0b140321092b6b96421b0b460)) = box27034_0_gram182_run0 := by decide +kernel

private theorem box27034_0_gram182_run : box27034_0_gram181_left.bind (run row27034Orientation.signs 15 0x302121b03240b140b42032104296423121b0b140321092b6b96421b0b460) = box27034_0_gram182_run0 :=
  box27034_0_gram182_run0_eq

def box27034_0_gram182 : Tree 12 := .close 15 0x302121b03240b140b42032104296423121b0b140321092b6b96421b0b460
private theorem box27034_0_gram182_checked : box27034_0_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram181_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram182_run (by decide +kernel)

private def box27034_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram181_right.bind (run row27034Orientation.signs 7 0x9064906292b090b4b9649063b460))).map Grid.toRows)
private def box27034_0_gram183_run0 : Option (Grid 12) := box27034_0_gram183_run0Rows.map Grid.ofRows
private theorem box27034_0_gram183_run0_eq : (box27034_0_gram181_right.bind (run row27034Orientation.signs 7 0x9064906292b090b4b9649063b460)) = box27034_0_gram183_run0 := by decide +kernel

private theorem box27034_0_gram183_run : box27034_0_gram181_right.bind (run row27034Orientation.signs 7 0x9064906292b090b4b9649063b460) = box27034_0_gram183_run0 :=
  box27034_0_gram183_run0_eq

def box27034_0_gram183 : Tree 12 := .close 7 0x9064906292b090b4b9649063b460
private theorem box27034_0_gram183_checked : box27034_0_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram181_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram183_run (by decide +kernel)

def box27034_0_gram181 : Tree 12 := .split 3 0x9364b2606340 4 6 (-180338888924004) box27034_0_gram182 box27034_0_gram183
private theorem box27034_0_gram181_checked : box27034_0_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram177_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram181_run box27034_0_gram181_left_eq box27034_0_gram181_right_eq box27034_0_gram182_checked box27034_0_gram183_checked

def box27034_0_gram177 : Tree 12 := .split 3 0xb140b410b310 0 6 (132702028681120) box27034_0_gram178 box27034_0_gram181
private theorem box27034_0_gram177_checked : box27034_0_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram169_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram177_run box27034_0_gram177_left_eq box27034_0_gram177_right_eq box27034_0_gram178_checked box27034_0_gram181_checked

def box27034_0_gram169 : Tree 12 := .split 2 0xb4966394 0 11 (36565224289843) box27034_0_gram170 box27034_0_gram177
private theorem box27034_0_gram169_checked : box27034_0_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram168_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram169_run box27034_0_gram169_left_eq box27034_0_gram169_right_eq box27034_0_gram170_checked box27034_0_gram177_checked

private theorem box27034_0_gram184_run : box27034_0_gram168_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram168_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram168_right

private def box27034_0_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram168_right 0 0 0 11 (36565224289843) false).map Grid.toRows)
private def box27034_0_gram184_left : Option (Grid 12) := box27034_0_gram184_leftRows.map Grid.ofRows
private theorem box27034_0_gram184_left_eq : splitChild? row27034Orientation.signs box27034_0_gram168_right 0 0 0 11 (36565224289843) false = box27034_0_gram184_left := by decide +kernel

private def box27034_0_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram168_right 0 0 0 11 (36565224289843) true).map Grid.toRows)
private def box27034_0_gram184_right : Option (Grid 12) := box27034_0_gram184_rightRows.map Grid.ofRows
private theorem box27034_0_gram184_right_eq : splitChild? row27034Orientation.signs box27034_0_gram168_right 0 0 0 11 (36565224289843) true = box27034_0_gram184_right := by decide +kernel

private def box27034_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram184_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram185_run0 : Option (Grid 12) := box27034_0_gram185_run0Rows.map Grid.ofRows
private theorem box27034_0_gram185_run0_eq : (box27034_0_gram184_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram185_run0 := by decide +kernel

private theorem box27034_0_gram185_run : box27034_0_gram184_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram185_run0 :=
  box27034_0_gram185_run0_eq

private def box27034_0_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram185_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram185_left : Option (Grid 12) := box27034_0_gram185_leftRows.map Grid.ofRows
private theorem box27034_0_gram185_left_eq : splitChild? row27034Orientation.signs box27034_0_gram185_run0 0 0 0 6 (132702028681120) false = box27034_0_gram185_left := by decide +kernel

private def box27034_0_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram185_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram185_right : Option (Grid 12) := box27034_0_gram185_rightRows.map Grid.ofRows
private theorem box27034_0_gram185_right_eq : splitChild? row27034Orientation.signs box27034_0_gram185_run0 0 0 0 6 (132702028681120) true = box27034_0_gram185_right := by decide +kernel

private def box27034_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram185_left.bind (run row27034Orientation.signs 9 0xb96464b0b94090b6b496b94242b0b460b260))).map Grid.toRows)
private def box27034_0_gram186_run0 : Option (Grid 12) := box27034_0_gram186_run0Rows.map Grid.ofRows
private theorem box27034_0_gram186_run0_eq : (box27034_0_gram185_left.bind (run row27034Orientation.signs 9 0xb96464b0b94090b6b496b94242b0b460b260)) = box27034_0_gram186_run0 := by decide +kernel

private theorem box27034_0_gram186_run : box27034_0_gram185_left.bind (run row27034Orientation.signs 9 0xb96464b0b94090b6b496b94242b0b460b260) = box27034_0_gram186_run0 :=
  box27034_0_gram186_run0_eq

def box27034_0_gram186 : Tree 12 := .close 9 0xb96464b0b94090b6b496b94242b0b460b260
private theorem box27034_0_gram186_checked : box27034_0_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram186_run (by decide +kernel)

private def box27034_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram185_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120))).map Grid.toRows)
private def box27034_0_gram187_run0 : Option (Grid 12) := box27034_0_gram187_run0Rows.map Grid.ofRows
private theorem box27034_0_gram187_run0_eq : (box27034_0_gram185_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120)) = box27034_0_gram187_run0 := by decide +kernel

private theorem box27034_0_gram187_run : box27034_0_gram185_right.bind (run row27034Orientation.signs 13 0x429692b3b9639364b34063403240631042b0b460b26061406120) = box27034_0_gram187_run0 :=
  box27034_0_gram187_run0_eq

def box27034_0_gram187 : Tree 12 := .close 13 0x429692b3b9639364b34063403240631042b0b460b26061406120
private theorem box27034_0_gram187_checked : box27034_0_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram187_run (by decide +kernel)

def box27034_0_gram185 : Tree 12 := .split 1 0xb410 0 6 (132702028681120) box27034_0_gram186 box27034_0_gram187
private theorem box27034_0_gram185_checked : box27034_0_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram184_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram185_run box27034_0_gram185_left_eq box27034_0_gram185_right_eq box27034_0_gram186_checked box27034_0_gram187_checked

private def box27034_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram184_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram188_run0 : Option (Grid 12) := box27034_0_gram188_run0Rows.map Grid.ofRows
private theorem box27034_0_gram188_run0_eq : (box27034_0_gram184_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram188_run0 := by decide +kernel

private theorem box27034_0_gram188_run : box27034_0_gram184_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram188_run0 :=
  box27034_0_gram188_run0_eq

private def box27034_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram188_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram188_left : Option (Grid 12) := box27034_0_gram188_leftRows.map Grid.ofRows
private theorem box27034_0_gram188_left_eq : splitChild? row27034Orientation.signs box27034_0_gram188_run0 0 0 0 6 (132702028681120) false = box27034_0_gram188_left := by decide +kernel

private def box27034_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram188_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram188_right : Option (Grid 12) := box27034_0_gram188_rightRows.map Grid.ofRows
private theorem box27034_0_gram188_right_eq : splitChild? row27034Orientation.signs box27034_0_gram188_run0 0 0 0 6 (132702028681120) true = box27034_0_gram188_right := by decide +kernel

private def box27034_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram188_left.bind (run row27034Orientation.signs 15 0xb963b940b3406340631090b6b4969364b94242b0b460b260634061406310))).map Grid.toRows)
private def box27034_0_gram189_run0 : Option (Grid 12) := box27034_0_gram189_run0Rows.map Grid.ofRows
private theorem box27034_0_gram189_run0_eq : (box27034_0_gram188_left.bind (run row27034Orientation.signs 15 0xb963b940b3406340631090b6b4969364b94242b0b460b260634061406310)) = box27034_0_gram189_run0 := by decide +kernel

private theorem box27034_0_gram189_run : box27034_0_gram188_left.bind (run row27034Orientation.signs 15 0xb963b940b3406340631090b6b4969364b94242b0b460b260634061406310) = box27034_0_gram189_run0 :=
  box27034_0_gram189_run0_eq

def box27034_0_gram189 : Tree 12 := .close 15 0xb963b940b3406340631090b6b4969364b94242b0b460b260634061406310
private theorem box27034_0_gram189_checked : box27034_0_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram188_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram189_run (by decide +kernel)

private def box27034_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram188_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120))).map Grid.toRows)
private def box27034_0_gram190_run0 : Option (Grid 12) := box27034_0_gram190_run0Rows.map Grid.ofRows
private theorem box27034_0_gram190_run0_eq : (box27034_0_gram188_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120)) = box27034_0_gram190_run0 := by decide +kernel

private theorem box27034_0_gram190_run : box27034_0_gram188_right.bind (run row27034Orientation.signs 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120) = box27034_0_gram190_run0 :=
  box27034_0_gram190_run0_eq

def box27034_0_gram190 : Tree 12 := .close 13 0x429692b3b963b340936442b0b460b4106310b260b16061406120
private theorem box27034_0_gram190_checked : box27034_0_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram188_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram190_run (by decide +kernel)

def box27034_0_gram188 : Tree 12 := .split 1 0xb410 0 6 (132702028681120) box27034_0_gram189 box27034_0_gram190
private theorem box27034_0_gram188_checked : box27034_0_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram184_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram188_run box27034_0_gram188_left_eq box27034_0_gram188_right_eq box27034_0_gram189_checked box27034_0_gram190_checked

def box27034_0_gram184 : Tree 12 := .split 0 0x0 0 11 (36565224289843) box27034_0_gram185 box27034_0_gram188
private theorem box27034_0_gram184_checked : box27034_0_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram168_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram184_run box27034_0_gram184_left_eq box27034_0_gram184_right_eq box27034_0_gram185_checked box27034_0_gram188_checked

def box27034_0_gram168 : Tree 12 := .split 2 0x90626140 4 6 (-156520458802562) box27034_0_gram169 box27034_0_gram184
private theorem box27034_0_gram168_checked : box27034_0_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram167_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram168_run box27034_0_gram168_left_eq box27034_0_gram168_right_eq box27034_0_gram169_checked box27034_0_gram184_checked

private def box27034_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram167_right.bind (run row27034Orientation.signs 2 0xb1406120))).map Grid.toRows)
private def box27034_0_gram191_run0 : Option (Grid 12) := box27034_0_gram191_run0Rows.map Grid.ofRows
private theorem box27034_0_gram191_run0_eq : (box27034_0_gram167_right.bind (run row27034Orientation.signs 2 0xb1406120)) = box27034_0_gram191_run0 := by decide +kernel

private theorem box27034_0_gram191_run : box27034_0_gram167_right.bind (run row27034Orientation.signs 2 0xb1406120) = box27034_0_gram191_run0 :=
  box27034_0_gram191_run0_eq

private def box27034_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram191_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram191_left : Option (Grid 12) := box27034_0_gram191_leftRows.map Grid.ofRows
private theorem box27034_0_gram191_left_eq : splitChild? row27034Orientation.signs box27034_0_gram191_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram191_left := by decide +kernel

private def box27034_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram191_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram191_right : Option (Grid 12) := box27034_0_gram191_rightRows.map Grid.ofRows
private theorem box27034_0_gram191_right_eq : splitChild? row27034Orientation.signs box27034_0_gram191_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram191_right := by decide +kernel

private def box27034_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram191_left.bind (run row27034Orientation.signs 19 0xb062b26121b0b460b140614060b2b062b261b4602160614060b2b261b1406394b46021606140))).map Grid.toRows)
private def box27034_0_gram192_run0 : Option (Grid 12) := box27034_0_gram192_run0Rows.map Grid.ofRows
private theorem box27034_0_gram192_run0_eq : (box27034_0_gram191_left.bind (run row27034Orientation.signs 19 0xb062b26121b0b460b140614060b2b062b261b4602160614060b2b261b1406394b46021606140)) = box27034_0_gram192_run0 := by decide +kernel

private theorem box27034_0_gram192_run : box27034_0_gram191_left.bind (run row27034Orientation.signs 19 0xb062b26121b0b460b140614060b2b062b261b4602160614060b2b261b1406394b46021606140) = box27034_0_gram192_run0 :=
  box27034_0_gram192_run0_eq

private def box27034_0_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram192_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram192_left : Option (Grid 12) := box27034_0_gram192_leftRows.map Grid.ofRows
private theorem box27034_0_gram192_left_eq : splitChild? row27034Orientation.signs box27034_0_gram192_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram192_left := by decide +kernel

private def box27034_0_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram192_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram192_right : Option (Grid 12) := box27034_0_gram192_rightRows.map Grid.ofRows
private theorem box27034_0_gram192_right_eq : splitChild? row27034Orientation.signs box27034_0_gram192_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram192_right := by decide +kernel

private def box27034_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram192_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_0_gram193_run0 : Option (Grid 12) := box27034_0_gram193_run0Rows.map Grid.ofRows
private theorem box27034_0_gram193_run0_eq : (box27034_0_gram192_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_0_gram193_run0 := by decide +kernel

private theorem box27034_0_gram193_run : box27034_0_gram192_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_0_gram193_run0 :=
  box27034_0_gram193_run0_eq

def box27034_0_gram193 : Tree 12 := .close 1 0x6041
private theorem box27034_0_gram193_checked : box27034_0_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram193_run (by decide +kernel)

private def box27034_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram192_right.bind (run row27034Orientation.signs 18 0x32404230321042963296923142b021b0b4103210429693649164b062b26121b06340b140))).map Grid.toRows)
private def box27034_0_gram194_run0 : Option (Grid 12) := box27034_0_gram194_run0Rows.map Grid.ofRows
private theorem box27034_0_gram194_run0_eq : (box27034_0_gram192_right.bind (run row27034Orientation.signs 18 0x32404230321042963296923142b021b0b4103210429693649164b062b26121b06340b140)) = box27034_0_gram194_run0 := by decide +kernel

private theorem box27034_0_gram194_run : box27034_0_gram192_right.bind (run row27034Orientation.signs 18 0x32404230321042963296923142b021b0b4103210429693649164b062b26121b06340b140) = box27034_0_gram194_run0 :=
  box27034_0_gram194_run0_eq

def box27034_0_gram194 : Tree 12 := .close 18 0x32404230321042963296923142b021b0b4103210429693649164b062b26121b06340b140
private theorem box27034_0_gram194_checked : box27034_0_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram194_run (by decide +kernel)

def box27034_0_gram192 : Tree 12 := .split 19 0xb062b26121b0b460b140614060b2b062b261b4602160614060b2b261b1406394b46021606140 4 6 (-180338888924004) box27034_0_gram193 box27034_0_gram194
private theorem box27034_0_gram192_checked : box27034_0_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram191_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram192_run box27034_0_gram192_left_eq box27034_0_gram192_right_eq box27034_0_gram193_checked box27034_0_gram194_checked

private theorem box27034_0_gram195_run : box27034_0_gram191_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram191_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram191_right

private def box27034_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram191_right 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram195_left : Option (Grid 12) := box27034_0_gram195_leftRows.map Grid.ofRows
private theorem box27034_0_gram195_left_eq : splitChild? row27034Orientation.signs box27034_0_gram191_right 0 0 0 6 (180338888924004) false = box27034_0_gram195_left := by decide +kernel

private def box27034_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram191_right 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram195_right : Option (Grid 12) := box27034_0_gram195_rightRows.map Grid.ofRows
private theorem box27034_0_gram195_right_eq : splitChild? row27034Orientation.signs box27034_0_gram191_right 0 0 0 6 (180338888924004) true = box27034_0_gram195_right := by decide +kernel

private def box27034_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram195_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140))).map Grid.toRows)
private def box27034_0_gram196_run0 : Option (Grid 12) := box27034_0_gram196_run0Rows.map Grid.ofRows
private theorem box27034_0_gram196_run0_eq : (box27034_0_gram195_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140)) = box27034_0_gram196_run0 := by decide +kernel

private theorem box27034_0_gram196_run : box27034_0_gram195_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140) = box27034_0_gram196_run0 :=
  box27034_0_gram196_run0_eq

private def box27034_0_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram196_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram196_left : Option (Grid 12) := box27034_0_gram196_leftRows.map Grid.ofRows
private theorem box27034_0_gram196_left_eq : splitChild? row27034Orientation.signs box27034_0_gram196_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram196_left := by decide +kernel

private def box27034_0_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram196_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram196_right : Option (Grid 12) := box27034_0_gram196_rightRows.map Grid.ofRows
private theorem box27034_0_gram196_right_eq : splitChild? row27034Orientation.signs box27034_0_gram196_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram196_right := by decide +kernel

private def box27034_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram196_left.bind (run row27034Orientation.signs 11 0x64204296923193649143634032106394936442606340))).map Grid.toRows)
private def box27034_0_gram197_run0 : Option (Grid 12) := box27034_0_gram197_run0Rows.map Grid.ofRows
private theorem box27034_0_gram197_run0_eq : (box27034_0_gram196_left.bind (run row27034Orientation.signs 11 0x64204296923193649143634032106394936442606340)) = box27034_0_gram197_run0 := by decide +kernel

private theorem box27034_0_gram197_run : box27034_0_gram196_left.bind (run row27034Orientation.signs 11 0x64204296923193649143634032106394936442606340) = box27034_0_gram197_run0 :=
  box27034_0_gram197_run0_eq

def box27034_0_gram197 : Tree 12 := .close 11 0x64204296923193649143634032106394936442606340
private theorem box27034_0_gram197_checked : box27034_0_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram197_run (by decide +kernel)

private def box27034_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram196_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140))).map Grid.toRows)
private def box27034_0_gram198_run0 : Option (Grid 12) := box27034_0_gram198_run0Rows.map Grid.ofRows
private theorem box27034_0_gram198_run0_eq : (box27034_0_gram196_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140)) = box27034_0_gram198_run0 := by decide +kernel

private theorem box27034_0_gram198_run : box27034_0_gram196_right.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140) = box27034_0_gram198_run0 :=
  box27034_0_gram198_run0_eq

def box27034_0_gram198 : Tree 12 := .close 8 0x42969231321093649164426021606140
private theorem box27034_0_gram198_checked : box27034_0_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram196_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram198_run (by decide +kernel)

def box27034_0_gram196 : Tree 12 := .split 6 0x42b0b2606310421021606140 4 6 (-132702028681120) box27034_0_gram197 box27034_0_gram198
private theorem box27034_0_gram196_checked : box27034_0_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram196_run box27034_0_gram196_left_eq box27034_0_gram196_right_eq box27034_0_gram197_checked box27034_0_gram198_checked

private def box27034_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram195_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b242b0b460b260b410b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120))).map Grid.toRows)
private def box27034_0_gram199_run0 : Option (Grid 12) := box27034_0_gram199_run0Rows.map Grid.ofRows
private theorem box27034_0_gram199_run0_eq : (box27034_0_gram195_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b242b0b460b260b410b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120)) = box27034_0_gram199_run0 := by decide +kernel

private theorem box27034_0_gram199_run : box27034_0_gram195_right.bind (run row27034Orientation.signs 27 0x6420429692b3b96360b242b0b460b260b410b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120) = box27034_0_gram199_run0 :=
  box27034_0_gram199_run0_eq

def box27034_0_gram199 : Tree 12 := .close 27 0x6420429692b3b96360b242b0b460b260b410b31063103210936460b2b062b2602160b1406140631060b2b062b261b460216061406120
private theorem box27034_0_gram199_checked : box27034_0_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram195_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram199_run (by decide +kernel)

def box27034_0_gram195 : Tree 12 := .split 0 0x0 0 6 (180338888924004) box27034_0_gram196 box27034_0_gram199
private theorem box27034_0_gram195_checked : box27034_0_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram191_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram195_run box27034_0_gram195_left_eq box27034_0_gram195_right_eq box27034_0_gram196_checked box27034_0_gram199_checked

def box27034_0_gram191 : Tree 12 := .split 2 0xb1406120 4 6 (-156520458802562) box27034_0_gram192 box27034_0_gram195
private theorem box27034_0_gram191_checked : box27034_0_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram167_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram191_run box27034_0_gram191_left_eq box27034_0_gram191_right_eq box27034_0_gram192_checked box27034_0_gram195_checked

def box27034_0_gram167 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box27034_0_gram168 box27034_0_gram191
private theorem box27034_0_gram167_checked : box27034_0_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram166_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram167_run box27034_0_gram167_left_eq box27034_0_gram167_right_eq box27034_0_gram168_checked box27034_0_gram191_checked

private theorem box27034_0_gram200_run : box27034_0_gram166_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram166_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram166_right

private def box27034_0_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_right 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram200_left : Option (Grid 12) := box27034_0_gram200_leftRows.map Grid.ofRows
private theorem box27034_0_gram200_left_eq : splitChild? row27034Orientation.signs box27034_0_gram166_right 0 0 0 6 (156520458802562) false = box27034_0_gram200_left := by decide +kernel

private def box27034_0_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram166_right 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram200_right : Option (Grid 12) := box27034_0_gram200_rightRows.map Grid.ofRows
private theorem box27034_0_gram200_right_eq : splitChild? row27034Orientation.signs box27034_0_gram166_right 0 0 0 6 (156520458802562) true = box27034_0_gram200_right := by decide +kernel

private theorem box27034_0_gram201_run : box27034_0_gram200_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram200_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram200_left

private def box27034_0_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram200_left 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram201_left : Option (Grid 12) := box27034_0_gram201_leftRows.map Grid.ofRows
private theorem box27034_0_gram201_left_eq : splitChild? row27034Orientation.signs box27034_0_gram200_left 0 0 4 6 (-156520458802562) false = box27034_0_gram201_left := by decide +kernel

private def box27034_0_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram200_left 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram201_right : Option (Grid 12) := box27034_0_gram201_rightRows.map Grid.ofRows
private theorem box27034_0_gram201_right_eq : splitChild? row27034Orientation.signs box27034_0_gram200_left 0 0 4 6 (-156520458802562) true = box27034_0_gram201_right := by decide +kernel

private def box27034_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_0_gram202_run0 : Option (Grid 12) := box27034_0_gram202_run0Rows.map Grid.ofRows
private theorem box27034_0_gram202_run0_eq : (box27034_0_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_0_gram202_run0 := by decide +kernel

private theorem box27034_0_gram202_run : box27034_0_gram201_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_0_gram202_run0 :=
  box27034_0_gram202_run0_eq

private def box27034_0_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram202_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram202_left : Option (Grid 12) := box27034_0_gram202_leftRows.map Grid.ofRows
private theorem box27034_0_gram202_left_eq : splitChild? row27034Orientation.signs box27034_0_gram202_run0 0 0 0 11 (84448679934301) false = box27034_0_gram202_left := by decide +kernel

private def box27034_0_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram202_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram202_right : Option (Grid 12) := box27034_0_gram202_rightRows.map Grid.ofRows
private theorem box27034_0_gram202_right_eq : splitChild? row27034Orientation.signs box27034_0_gram202_run0 0 0 0 11 (84448679934301) true = box27034_0_gram202_right := by decide +kernel

private def box27034_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram202_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_0_gram203_run0 : Option (Grid 12) := box27034_0_gram203_run0Rows.map Grid.ofRows
private theorem box27034_0_gram203_run0_eq : (box27034_0_gram202_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_0_gram203_run0 := by decide +kernel

private theorem box27034_0_gram203_run : box27034_0_gram202_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_0_gram203_run0 :=
  box27034_0_gram203_run0_eq

private def box27034_0_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram203_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram203_left : Option (Grid 12) := box27034_0_gram203_leftRows.map Grid.ofRows
private theorem box27034_0_gram203_left_eq : splitChild? row27034Orientation.signs box27034_0_gram203_run0 0 0 0 6 (132702028681120) false = box27034_0_gram203_left := by decide +kernel

private def box27034_0_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram203_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram203_right : Option (Grid 12) := box27034_0_gram203_rightRows.map Grid.ofRows
private theorem box27034_0_gram203_right_eq : splitChild? row27034Orientation.signs box27034_0_gram203_run0 0 0 0 6 (132702028681120) true = box27034_0_gram203_right := by decide +kernel

private def box27034_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram203_left.bind (run row27034Orientation.signs 6 0x91433210936421b0b2606340))).map Grid.toRows)
private def box27034_0_gram204_run0 : Option (Grid 12) := box27034_0_gram204_run0Rows.map Grid.ofRows
private theorem box27034_0_gram204_run0_eq : (box27034_0_gram203_left.bind (run row27034Orientation.signs 6 0x91433210936421b0b2606340)) = box27034_0_gram204_run0 := by decide +kernel

private theorem box27034_0_gram204_run : box27034_0_gram203_left.bind (run row27034Orientation.signs 6 0x91433210936421b0b2606340) = box27034_0_gram204_run0 :=
  box27034_0_gram204_run0_eq

private def box27034_0_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram204_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram204_left : Option (Grid 12) := box27034_0_gram204_leftRows.map Grid.ofRows
private theorem box27034_0_gram204_left_eq : splitChild? row27034Orientation.signs box27034_0_gram204_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram204_left := by decide +kernel

private def box27034_0_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram204_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram204_right : Option (Grid 12) := box27034_0_gram204_rightRows.map Grid.ofRows
private theorem box27034_0_gram204_right_eq : splitChild? row27034Orientation.signs box27034_0_gram204_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram204_right := by decide +kernel

private def box27034_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram204_left.bind (run row27034Orientation.signs 25 0x109490649063914391629062923161b0b140b42032104296936492b3b963914321b0b140b310b49663949364b16063406140))).map Grid.toRows)
private def box27034_0_gram205_run0 : Option (Grid 12) := box27034_0_gram205_run0Rows.map Grid.ofRows
private theorem box27034_0_gram205_run0_eq : (box27034_0_gram204_left.bind (run row27034Orientation.signs 25 0x109490649063914391629062923161b0b140b42032104296936492b3b963914321b0b140b310b49663949364b16063406140)) = box27034_0_gram205_run0 := by decide +kernel

private theorem box27034_0_gram205_run : box27034_0_gram204_left.bind (run row27034Orientation.signs 25 0x109490649063914391629062923161b0b140b42032104296936492b3b963914321b0b140b310b49663949364b16063406140) = box27034_0_gram205_run0 :=
  box27034_0_gram205_run0_eq

def box27034_0_gram205 : Tree 12 := .close 25 0x109490649063914391629062923161b0b140b42032104296936492b3b963914321b0b140b310b49663949364b16063406140
private theorem box27034_0_gram205_checked : box27034_0_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram205_run (by decide +kernel)

private def box27034_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram204_right.bind (run row27034Orientation.signs 15 0x906490539043906295415041923154b0b460b410936450b1b16063406140))).map Grid.toRows)
private def box27034_0_gram206_run0 : Option (Grid 12) := box27034_0_gram206_run0Rows.map Grid.ofRows
private theorem box27034_0_gram206_run0_eq : (box27034_0_gram204_right.bind (run row27034Orientation.signs 15 0x906490539043906295415041923154b0b460b410936450b1b16063406140)) = box27034_0_gram206_run0 := by decide +kernel

private theorem box27034_0_gram206_run : box27034_0_gram204_right.bind (run row27034Orientation.signs 15 0x906490539043906295415041923154b0b460b410936450b1b16063406140) = box27034_0_gram206_run0 :=
  box27034_0_gram206_run0_eq

def box27034_0_gram206 : Tree 12 := .close 15 0x906490539043906295415041923154b0b460b410936450b1b16063406140
private theorem box27034_0_gram206_checked : box27034_0_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram206_run (by decide +kernel)

def box27034_0_gram204 : Tree 12 := .split 6 0x91433210936421b0b2606340 4 6 (-180338888924004) box27034_0_gram205 box27034_0_gram206
private theorem box27034_0_gram204_checked : box27034_0_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram204_run box27034_0_gram204_left_eq box27034_0_gram204_right_eq box27034_0_gram205_checked box27034_0_gram206_checked

private def box27034_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram203_right.bind (run row27034Orientation.signs 32 0x32403210429692b3b9632130b32063203240429692b33241423121403210429692b3b96342312140b31032104231b1402140b420429692b3b9634231b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_0_gram207_run0 : Option (Grid 12) := box27034_0_gram207_run0Rows.map Grid.ofRows
private theorem box27034_0_gram207_run0_eq : (box27034_0_gram203_right.bind (run row27034Orientation.signs 32 0x32403210429692b3b9632130b32063203240429692b33241423121403210429692b3b96342312140b31032104231b1402140b420429692b3b9634231b310321021b0b1209364b2606340)) = box27034_0_gram207_run0 := by decide +kernel

private def box27034_0_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram207_run0.bind (run row27034Orientation.signs 5 0x32403210429692b3b963))).map Grid.toRows)
private def box27034_0_gram207_run32 : Option (Grid 12) := box27034_0_gram207_run32Rows.map Grid.ofRows
private theorem box27034_0_gram207_run32_eq : (box27034_0_gram207_run0.bind (run row27034Orientation.signs 5 0x32403210429692b3b963)) = box27034_0_gram207_run32 := by decide +kernel

private theorem box27034_0_gram207_run : box27034_0_gram203_right.bind (run row27034Orientation.signs 37 0x32403210429692b3b9632130b32063203240429692b33241423121403210429692b3b96342312140b31032104231b1402140b420429692b3b9634231b310321021b0b1209364b2606340) = box27034_0_gram207_run32 :=
  run_from_eq row27034Orientation.signs 32 5 0x32403210429692b3b9632130b32063203240429692b33241423121403210429692b3b96342312140b31032104231b1402140b420429692b3b9634231b310321021b0b1209364b2606340 box27034_0_gram207_run0_eq (box27034_0_gram207_run32_eq)

def box27034_0_gram207 : Tree 12 := .close 37 0x32403210429692b3b9632130b32063203240429692b33241423121403210429692b3b96342312140b31032104231b1402140b420429692b3b9634231b310321021b0b1209364b2606340
private theorem box27034_0_gram207_checked : box27034_0_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram203_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram207_run (by decide +kernel)

def box27034_0_gram203 : Tree 12 := .split 1 0xb140 0 6 (132702028681120) box27034_0_gram204 box27034_0_gram207
private theorem box27034_0_gram203_checked : box27034_0_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram202_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram203_run box27034_0_gram203_left_eq box27034_0_gram203_right_eq box27034_0_gram204_checked box27034_0_gram207_checked

private def box27034_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram202_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_0_gram208_run0 : Option (Grid 12) := box27034_0_gram208_run0Rows.map Grid.ofRows
private theorem box27034_0_gram208_run0_eq : (box27034_0_gram202_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_0_gram208_run0 := by decide +kernel

private theorem box27034_0_gram208_run : box27034_0_gram202_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_0_gram208_run0 :=
  box27034_0_gram208_run0_eq

private def box27034_0_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram208_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram208_left : Option (Grid 12) := box27034_0_gram208_leftRows.map Grid.ofRows
private theorem box27034_0_gram208_left_eq : splitChild? row27034Orientation.signs box27034_0_gram208_run0 0 0 0 6 (132702028681120) false = box27034_0_gram208_left := by decide +kernel

private def box27034_0_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram208_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram208_right : Option (Grid 12) := box27034_0_gram208_rightRows.map Grid.ofRows
private theorem box27034_0_gram208_right_eq : splitChild? row27034Orientation.signs box27034_0_gram208_run0 0 0 0 6 (132702028681120) true = box27034_0_gram208_right := by decide +kernel

private def box27034_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram208_left.bind (run row27034Orientation.signs 9 0xb3104231b1203210936421b0b26042606340))).map Grid.toRows)
private def box27034_0_gram209_run0 : Option (Grid 12) := box27034_0_gram209_run0Rows.map Grid.ofRows
private theorem box27034_0_gram209_run0_eq : (box27034_0_gram208_left.bind (run row27034Orientation.signs 9 0xb3104231b1203210936421b0b26042606340)) = box27034_0_gram209_run0 := by decide +kernel

private theorem box27034_0_gram209_run : box27034_0_gram208_left.bind (run row27034Orientation.signs 9 0xb3104231b1203210936421b0b26042606340) = box27034_0_gram209_run0 :=
  box27034_0_gram209_run0_eq

private def box27034_0_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram209_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box27034_0_gram209_left : Option (Grid 12) := box27034_0_gram209_leftRows.map Grid.ofRows
private theorem box27034_0_gram209_left_eq : splitChild? row27034Orientation.signs box27034_0_gram209_run0 0 0 4 6 (-180338888924004) false = box27034_0_gram209_left := by decide +kernel

private def box27034_0_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram209_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box27034_0_gram209_right : Option (Grid 12) := box27034_0_gram209_rightRows.map Grid.ofRows
private theorem box27034_0_gram209_right_eq : splitChild? row27034Orientation.signs box27034_0_gram209_run0 0 0 4 6 (-180338888924004) true = box27034_0_gram209_right := by decide +kernel

private def box27034_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram209_left.bind (run row27034Orientation.signs 14 0x429692b492b3b963b41042966394936492b3b9634260b16063406140))).map Grid.toRows)
private def box27034_0_gram210_run0 : Option (Grid 12) := box27034_0_gram210_run0Rows.map Grid.ofRows
private theorem box27034_0_gram210_run0_eq : (box27034_0_gram209_left.bind (run row27034Orientation.signs 14 0x429692b492b3b963b41042966394936492b3b9634260b16063406140)) = box27034_0_gram210_run0 := by decide +kernel

private theorem box27034_0_gram210_run : box27034_0_gram209_left.bind (run row27034Orientation.signs 14 0x429692b492b3b963b41042966394936492b3b9634260b16063406140) = box27034_0_gram210_run0 :=
  box27034_0_gram210_run0_eq

def box27034_0_gram210 : Tree 12 := .close 14 0x429692b492b3b963b41042966394936492b3b9634260b16063406140
private theorem box27034_0_gram210_checked : box27034_0_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram209_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram210_run (by decide +kernel)

private def box27034_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram209_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340))).map Grid.toRows)
private def box27034_0_gram211_run0 : Option (Grid 12) := box27034_0_gram211_run0Rows.map Grid.ofRows
private theorem box27034_0_gram211_run0_eq : (box27034_0_gram209_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340)) = box27034_0_gram211_run0 := by decide +kernel

private theorem box27034_0_gram211_run : box27034_0_gram209_right.bind (run row27034Orientation.signs 5 0x429692b3b96342606340) = box27034_0_gram211_run0 :=
  box27034_0_gram211_run0_eq

def box27034_0_gram211 : Tree 12 := .close 5 0x429692b3b96342606340
private theorem box27034_0_gram211_checked : box27034_0_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram209_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram211_run (by decide +kernel)

def box27034_0_gram209 : Tree 12 := .split 9 0xb3104231b1203210936421b0b26042606340 4 6 (-180338888924004) box27034_0_gram210 box27034_0_gram211
private theorem box27034_0_gram209_checked : box27034_0_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram208_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram209_run box27034_0_gram209_left_eq box27034_0_gram209_right_eq box27034_0_gram210_checked box27034_0_gram211_checked

private def box27034_0_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram208_right.bind (run row27034Orientation.signs 21 0x429692b442312140b420429692b3b963423121b0b120b410b31032104296936421b0b260b16063406120))).map Grid.toRows)
private def box27034_0_gram212_run0 : Option (Grid 12) := box27034_0_gram212_run0Rows.map Grid.ofRows
private theorem box27034_0_gram212_run0_eq : (box27034_0_gram208_right.bind (run row27034Orientation.signs 21 0x429692b442312140b420429692b3b963423121b0b120b410b31032104296936421b0b260b16063406120)) = box27034_0_gram212_run0 := by decide +kernel

private theorem box27034_0_gram212_run : box27034_0_gram208_right.bind (run row27034Orientation.signs 21 0x429692b442312140b420429692b3b963423121b0b120b410b31032104296936421b0b260b16063406120) = box27034_0_gram212_run0 :=
  box27034_0_gram212_run0_eq

def box27034_0_gram212 : Tree 12 := .close 21 0x429692b442312140b420429692b3b963423121b0b120b410b31032104296936421b0b260b16063406120
private theorem box27034_0_gram212_checked : box27034_0_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram212_run (by decide +kernel)

def box27034_0_gram208 : Tree 12 := .split 1 0xb140 0 6 (132702028681120) box27034_0_gram209 box27034_0_gram212
private theorem box27034_0_gram208_checked : box27034_0_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram202_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram208_run box27034_0_gram208_left_eq box27034_0_gram208_right_eq box27034_0_gram209_checked box27034_0_gram212_checked

def box27034_0_gram202 : Tree 12 := .split 2 0xb4966394 0 11 (84448679934301) box27034_0_gram203 box27034_0_gram208
private theorem box27034_0_gram202_checked : box27034_0_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram201_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram202_run box27034_0_gram202_left_eq box27034_0_gram202_right_eq box27034_0_gram203_checked box27034_0_gram208_checked

private theorem box27034_0_gram213_run : box27034_0_gram201_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram201_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram201_right

private def box27034_0_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram201_right 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram213_left : Option (Grid 12) := box27034_0_gram213_leftRows.map Grid.ofRows
private theorem box27034_0_gram213_left_eq : splitChild? row27034Orientation.signs box27034_0_gram201_right 0 0 0 11 (84448679934301) false = box27034_0_gram213_left := by decide +kernel

private def box27034_0_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram201_right 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram213_right : Option (Grid 12) := box27034_0_gram213_rightRows.map Grid.ofRows
private theorem box27034_0_gram213_right_eq : splitChild? row27034Orientation.signs box27034_0_gram201_right 0 0 0 11 (84448679934301) true = box27034_0_gram213_right := by decide +kernel

private def box27034_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram213_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_0_gram214_run0 : Option (Grid 12) := box27034_0_gram214_run0Rows.map Grid.ofRows
private theorem box27034_0_gram214_run0_eq : (box27034_0_gram213_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_0_gram214_run0 := by decide +kernel

private theorem box27034_0_gram214_run : box27034_0_gram213_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_0_gram214_run0 :=
  box27034_0_gram214_run0_eq

private def box27034_0_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram214_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram214_left : Option (Grid 12) := box27034_0_gram214_leftRows.map Grid.ofRows
private theorem box27034_0_gram214_left_eq : splitChild? row27034Orientation.signs box27034_0_gram214_run0 0 0 0 6 (132702028681120) false = box27034_0_gram214_left := by decide +kernel

private def box27034_0_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram214_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram214_right : Option (Grid 12) := box27034_0_gram214_rightRows.map Grid.ofRows
private theorem box27034_0_gram214_right_eq : splitChild? row27034Orientation.signs box27034_0_gram214_run0 0 0 0 6 (132702028681120) true = box27034_0_gram214_right := by decide +kernel

private def box27034_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram214_left.bind (run row27034Orientation.signs 14 0x429692b3b963b94242b0b4609364b46363406310321021b0b2606140))).map Grid.toRows)
private def box27034_0_gram215_run0 : Option (Grid 12) := box27034_0_gram215_run0Rows.map Grid.ofRows
private theorem box27034_0_gram215_run0_eq : (box27034_0_gram214_left.bind (run row27034Orientation.signs 14 0x429692b3b963b94242b0b4609364b46363406310321021b0b2606140)) = box27034_0_gram215_run0 := by decide +kernel

private theorem box27034_0_gram215_run : box27034_0_gram214_left.bind (run row27034Orientation.signs 14 0x429692b3b963b94242b0b4609364b46363406310321021b0b2606140) = box27034_0_gram215_run0 :=
  box27034_0_gram215_run0_eq

def box27034_0_gram215 : Tree 12 := .close 14 0x429692b3b963b94242b0b4609364b46363406310321021b0b2606140
private theorem box27034_0_gram215_checked : box27034_0_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram214_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram215_run (by decide +kernel)

private def box27034_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram214_right.bind (run row27034Orientation.signs 18 0x209692b490b492b3b96390639062b340936442b0b4606340b4106310b260b16061406120))).map Grid.toRows)
private def box27034_0_gram216_run0 : Option (Grid 12) := box27034_0_gram216_run0Rows.map Grid.ofRows
private theorem box27034_0_gram216_run0_eq : (box27034_0_gram214_right.bind (run row27034Orientation.signs 18 0x209692b490b492b3b96390639062b340936442b0b4606340b4106310b260b16061406120)) = box27034_0_gram216_run0 := by decide +kernel

private theorem box27034_0_gram216_run : box27034_0_gram214_right.bind (run row27034Orientation.signs 18 0x209692b490b492b3b96390639062b340936442b0b4606340b4106310b260b16061406120) = box27034_0_gram216_run0 :=
  box27034_0_gram216_run0_eq

def box27034_0_gram216 : Tree 12 := .close 18 0x209692b490b492b3b96390639062b340936442b0b4606340b4106310b260b16061406120
private theorem box27034_0_gram216_checked : box27034_0_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram214_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram216_run (by decide +kernel)

def box27034_0_gram214 : Tree 12 := .split 1 0xb310 0 6 (132702028681120) box27034_0_gram215 box27034_0_gram216
private theorem box27034_0_gram214_checked : box27034_0_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram214_run box27034_0_gram214_left_eq box27034_0_gram214_right_eq box27034_0_gram215_checked box27034_0_gram216_checked

private def box27034_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram213_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_0_gram217_run0 : Option (Grid 12) := box27034_0_gram217_run0Rows.map Grid.ofRows
private theorem box27034_0_gram217_run0_eq : (box27034_0_gram213_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_0_gram217_run0 := by decide +kernel

private theorem box27034_0_gram217_run : box27034_0_gram213_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_0_gram217_run0 :=
  box27034_0_gram217_run0_eq

private def box27034_0_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram217_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram217_left : Option (Grid 12) := box27034_0_gram217_leftRows.map Grid.ofRows
private theorem box27034_0_gram217_left_eq : splitChild? row27034Orientation.signs box27034_0_gram217_run0 0 0 0 6 (132702028681120) false = box27034_0_gram217_left := by decide +kernel

private def box27034_0_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram217_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram217_right : Option (Grid 12) := box27034_0_gram217_rightRows.map Grid.ofRows
private theorem box27034_0_gram217_right_eq : splitChild? row27034Orientation.signs box27034_0_gram217_run0 0 0 0 6 (132702028681120) true = box27034_0_gram217_right := by decide +kernel

private def box27034_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram217_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140))).map Grid.toRows)
private def box27034_0_gram218_run0 : Option (Grid 12) := box27034_0_gram218_run0Rows.map Grid.ofRows
private theorem box27034_0_gram218_run0_eq : (box27034_0_gram217_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140)) = box27034_0_gram218_run0 := by decide +kernel

private theorem box27034_0_gram218_run : box27034_0_gram217_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140) = box27034_0_gram218_run0 :=
  box27034_0_gram218_run0_eq

def box27034_0_gram218 : Tree 12 := .close 14 0x429692b3b96342b0b4609364b4636340b3106310321021b0b2606140
private theorem box27034_0_gram218_checked : box27034_0_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram217_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram218_run (by decide +kernel)

private def box27034_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram217_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_0_gram219_run0 : Option (Grid 12) := box27034_0_gram219_run0Rows.map Grid.ofRows
private theorem box27034_0_gram219_run0_eq : (box27034_0_gram217_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_0_gram219_run0 := by decide +kernel

private theorem box27034_0_gram219_run : box27034_0_gram217_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_0_gram219_run0 :=
  box27034_0_gram219_run0_eq

def box27034_0_gram219 : Tree 12 := .close 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_0_gram219_checked : box27034_0_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram219_run (by decide +kernel)

def box27034_0_gram217 : Tree 12 := .split 1 0xb140 0 6 (132702028681120) box27034_0_gram218 box27034_0_gram219
private theorem box27034_0_gram217_checked : box27034_0_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram213_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram217_run box27034_0_gram217_left_eq box27034_0_gram217_right_eq box27034_0_gram218_checked box27034_0_gram219_checked

def box27034_0_gram213 : Tree 12 := .split 0 0x0 0 11 (84448679934301) box27034_0_gram214 box27034_0_gram217
private theorem box27034_0_gram213_checked : box27034_0_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram201_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram213_run box27034_0_gram213_left_eq box27034_0_gram213_right_eq box27034_0_gram214_checked box27034_0_gram217_checked

def box27034_0_gram201 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box27034_0_gram202 box27034_0_gram213
private theorem box27034_0_gram201_checked : box27034_0_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram200_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram201_run box27034_0_gram201_left_eq box27034_0_gram201_right_eq box27034_0_gram202_checked box27034_0_gram213_checked

private def box27034_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram200_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_0_gram220_run0 : Option (Grid 12) := box27034_0_gram220_run0Rows.map Grid.ofRows
private theorem box27034_0_gram220_run0_eq : (box27034_0_gram200_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram220_run0 := by decide +kernel

private theorem box27034_0_gram220_run : box27034_0_gram200_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram220_run0 :=
  box27034_0_gram220_run0_eq

private def box27034_0_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram220_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box27034_0_gram220_left : Option (Grid 12) := box27034_0_gram220_leftRows.map Grid.ofRows
private theorem box27034_0_gram220_left_eq : splitChild? row27034Orientation.signs box27034_0_gram220_run0 0 0 4 6 (-156520458802562) false = box27034_0_gram220_left := by decide +kernel

private def box27034_0_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram220_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box27034_0_gram220_right : Option (Grid 12) := box27034_0_gram220_rightRows.map Grid.ofRows
private theorem box27034_0_gram220_right_eq : splitChild? row27034Orientation.signs box27034_0_gram220_run0 0 0 4 6 (-156520458802562) true = box27034_0_gram220_right := by decide +kernel

private def box27034_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram220_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140))).map Grid.toRows)
private def box27034_0_gram221_run0 : Option (Grid 12) := box27034_0_gram221_run0Rows.map Grid.ofRows
private theorem box27034_0_gram221_run0_eq : (box27034_0_gram220_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140)) = box27034_0_gram221_run0 := by decide +kernel

private theorem box27034_0_gram221_run : box27034_0_gram220_left.bind (run row27034Orientation.signs 5 0x9364b496639463406140) = box27034_0_gram221_run0 :=
  box27034_0_gram221_run0_eq

private def box27034_0_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram221_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram221_left : Option (Grid 12) := box27034_0_gram221_leftRows.map Grid.ofRows
private theorem box27034_0_gram221_left_eq : splitChild? row27034Orientation.signs box27034_0_gram221_run0 0 0 0 11 (84448679934301) false = box27034_0_gram221_left := by decide +kernel

private def box27034_0_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram221_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram221_right : Option (Grid 12) := box27034_0_gram221_rightRows.map Grid.ofRows
private theorem box27034_0_gram221_right_eq : splitChild? row27034Orientation.signs box27034_0_gram221_run0 0 0 0 11 (84448679934301) true = box27034_0_gram221_right := by decide +kernel

private def box27034_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram221_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310))).map Grid.toRows)
private def box27034_0_gram222_run0 : Option (Grid 12) := box27034_0_gram222_run0Rows.map Grid.ofRows
private theorem box27034_0_gram222_run0_eq : (box27034_0_gram221_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310)) = box27034_0_gram222_run0 := by decide +kernel

private theorem box27034_0_gram222_run : box27034_0_gram221_left.bind (run row27034Orientation.signs 6 0x92b6b96321b0b260b140b310) = box27034_0_gram222_run0 :=
  box27034_0_gram222_run0_eq

private def box27034_0_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram222_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram222_left : Option (Grid 12) := box27034_0_gram222_leftRows.map Grid.ofRows
private theorem box27034_0_gram222_left_eq : splitChild? row27034Orientation.signs box27034_0_gram222_run0 0 0 0 6 (180338888924004) false = box27034_0_gram222_left := by decide +kernel

private def box27034_0_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram222_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram222_right : Option (Grid 12) := box27034_0_gram222_rightRows.map Grid.ofRows
private theorem box27034_0_gram222_right_eq : splitChild? row27034Orientation.signs box27034_0_gram222_run0 0 0 0 6 (180338888924004) true = box27034_0_gram222_right := by decide +kernel

private def box27034_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram222_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420b120429692b390639062b26063103210))).map Grid.toRows)
private def box27034_0_gram223_run0 : Option (Grid 12) := box27034_0_gram223_run0Rows.map Grid.ofRows
private theorem box27034_0_gram223_run0_eq : (box27034_0_gram222_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420b120429692b390639062b26063103210)) = box27034_0_gram223_run0 := by decide +kernel

private theorem box27034_0_gram223_run : box27034_0_gram222_left.bind (run row27034Orientation.signs 17 0x3240321042963241423192b021b0b140b420b120429692b390639062b26063103210) = box27034_0_gram223_run0 :=
  box27034_0_gram223_run0_eq

def box27034_0_gram223 : Tree 12 := .close 17 0x3240321042963241423192b021b0b140b420b120429692b390639062b26063103210
private theorem box27034_0_gram223_checked : box27034_0_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram222_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram223_run (by decide +kernel)

private def box27034_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram222_right.bind (run row27034Orientation.signs 1 0x6130))).map Grid.toRows)
private def box27034_0_gram224_run0 : Option (Grid 12) := box27034_0_gram224_run0Rows.map Grid.ofRows
private theorem box27034_0_gram224_run0_eq : (box27034_0_gram222_right.bind (run row27034Orientation.signs 1 0x6130)) = box27034_0_gram224_run0 := by decide +kernel

private theorem box27034_0_gram224_run : box27034_0_gram222_right.bind (run row27034Orientation.signs 1 0x6130) = box27034_0_gram224_run0 :=
  box27034_0_gram224_run0_eq

def box27034_0_gram224 : Tree 12 := .close 1 0x6130
private theorem box27034_0_gram224_checked : box27034_0_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram222_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram224_run (by decide +kernel)

def box27034_0_gram222 : Tree 12 := .split 6 0x92b6b96321b0b260b140b310 0 6 (180338888924004) box27034_0_gram223 box27034_0_gram224
private theorem box27034_0_gram222_checked : box27034_0_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram221_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram222_run box27034_0_gram222_left_eq box27034_0_gram222_right_eq box27034_0_gram223_checked box27034_0_gram224_checked

private def box27034_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram221_right.bind (run row27034Orientation.signs 32 0x429692b3b963b2614231642163213240214042303210429692b3b2613241b1402140b4203210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140))).map Grid.toRows)
private def box27034_0_gram225_run0 : Option (Grid 12) := box27034_0_gram225_run0Rows.map Grid.ofRows
private theorem box27034_0_gram225_run0_eq : (box27034_0_gram221_right.bind (run row27034Orientation.signs 32 0x429692b3b963b2614231642163213240214042303210429692b3b2613241b1402140b4203210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140)) = box27034_0_gram225_run0 := by decide +kernel

private def box27034_0_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram225_run0.bind (run row27034Orientation.signs 6 0x429692b3b963b26142316421))).map Grid.toRows)
private def box27034_0_gram225_run32 : Option (Grid 12) := box27034_0_gram225_run32Rows.map Grid.ofRows
private theorem box27034_0_gram225_run32_eq : (box27034_0_gram225_run0.bind (run row27034Orientation.signs 6 0x429692b3b963b26142316421)) = box27034_0_gram225_run32 := by decide +kernel

private theorem box27034_0_gram225_run : box27034_0_gram221_right.bind (run row27034Orientation.signs 38 0x429692b3b963b2614231642163213240214042303210429692b3b2613241b1402140b4203210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140) = box27034_0_gram225_run32 :=
  run_from_eq row27034Orientation.signs 32 6 0x429692b3b963b2614231642163213240214042303210429692b3b2613241b1402140b4203210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140 box27034_0_gram225_run0_eq (box27034_0_gram225_run32_eq)

def box27034_0_gram225 : Tree 12 := .close 38 0x429692b3b963b2614231642163213240214042303210429692b3b2613241b1402140b4203210429692b3b96342312140b3103210429692b3b963423121b0b120b3103210429621b0b260b140
private theorem box27034_0_gram225_checked : box27034_0_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram221_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram225_run (by decide +kernel)

def box27034_0_gram221 : Tree 12 := .split 5 0x9364b496639463406140 0 11 (84448679934301) box27034_0_gram222 box27034_0_gram225
private theorem box27034_0_gram221_checked : box27034_0_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram220_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram221_run box27034_0_gram221_left_eq box27034_0_gram221_right_eq box27034_0_gram222_checked box27034_0_gram225_checked

private theorem box27034_0_gram226_run : box27034_0_gram220_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram220_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram220_right

private def box27034_0_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram220_right 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram226_left : Option (Grid 12) := box27034_0_gram226_leftRows.map Grid.ofRows
private theorem box27034_0_gram226_left_eq : splitChild? row27034Orientation.signs box27034_0_gram220_right 0 0 0 11 (84448679934301) false = box27034_0_gram226_left := by decide +kernel

private def box27034_0_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram220_right 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram226_right : Option (Grid 12) := box27034_0_gram226_rightRows.map Grid.ofRows
private theorem box27034_0_gram226_right_eq : splitChild? row27034Orientation.signs box27034_0_gram220_right 0 0 0 11 (84448679934301) true = box27034_0_gram226_right := by decide +kernel

private def box27034_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram226_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410))).map Grid.toRows)
private def box27034_0_gram227_run0 : Option (Grid 12) := box27034_0_gram227_run0Rows.map Grid.ofRows
private theorem box27034_0_gram227_run0_eq : (box27034_0_gram226_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410)) = box27034_0_gram227_run0 := by decide +kernel

private theorem box27034_0_gram227_run : box27034_0_gram226_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b140b410) = box27034_0_gram227_run0 :=
  box27034_0_gram227_run0_eq

private def box27034_0_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram227_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram227_left : Option (Grid 12) := box27034_0_gram227_leftRows.map Grid.ofRows
private theorem box27034_0_gram227_left_eq : splitChild? row27034Orientation.signs box27034_0_gram227_run0 0 0 0 6 (180338888924004) false = box27034_0_gram227_left := by decide +kernel

private def box27034_0_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram227_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram227_right : Option (Grid 12) := box27034_0_gram227_rightRows.map Grid.ofRows
private theorem box27034_0_gram227_right_eq : splitChild? row27034Orientation.signs box27034_0_gram227_run0 0 0 0 6 (180338888924004) true = box27034_0_gram227_right := by decide +kernel

private def box27034_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram227_left.bind (run row27034Orientation.signs 8 0xb3109364b12063103210b26063406140))).map Grid.toRows)
private def box27034_0_gram228_run0 : Option (Grid 12) := box27034_0_gram228_run0Rows.map Grid.ofRows
private theorem box27034_0_gram228_run0_eq : (box27034_0_gram227_left.bind (run row27034Orientation.signs 8 0xb3109364b12063103210b26063406140)) = box27034_0_gram228_run0 := by decide +kernel

private theorem box27034_0_gram228_run : box27034_0_gram227_left.bind (run row27034Orientation.signs 8 0xb3109364b12063103210b26063406140) = box27034_0_gram228_run0 :=
  box27034_0_gram228_run0_eq

private def box27034_0_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram228_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram228_left : Option (Grid 12) := box27034_0_gram228_leftRows.map Grid.ofRows
private theorem box27034_0_gram228_left_eq : splitChild? row27034Orientation.signs box27034_0_gram228_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram228_left := by decide +kernel

private def box27034_0_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram228_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram228_right : Option (Grid 12) := box27034_0_gram228_rightRows.map Grid.ofRows
private theorem box27034_0_gram228_right_eq : splitChild? row27034Orientation.signs box27034_0_gram228_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram228_right := by decide +kernel

private def box27034_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram228_left.bind (run row27034Orientation.signs 11 0x429692b3b96363403210639493644260216063406140))).map Grid.toRows)
private def box27034_0_gram229_run0 : Option (Grid 12) := box27034_0_gram229_run0Rows.map Grid.ofRows
private theorem box27034_0_gram229_run0_eq : (box27034_0_gram228_left.bind (run row27034Orientation.signs 11 0x429692b3b96363403210639493644260216063406140)) = box27034_0_gram229_run0 := by decide +kernel

private theorem box27034_0_gram229_run : box27034_0_gram228_left.bind (run row27034Orientation.signs 11 0x429692b3b96363403210639493644260216063406140) = box27034_0_gram229_run0 :=
  box27034_0_gram229_run0_eq

def box27034_0_gram229 : Tree 12 := .close 11 0x429692b3b96363403210639493644260216063406140
private theorem box27034_0_gram229_checked : box27034_0_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram228_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram229_run (by decide +kernel)

private def box27034_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram228_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_0_gram230_run0 : Option (Grid 12) := box27034_0_gram230_run0Rows.map Grid.ofRows
private theorem box27034_0_gram230_run0_eq : (box27034_0_gram228_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_0_gram230_run0 := by decide +kernel

private theorem box27034_0_gram230_run : box27034_0_gram228_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_0_gram230_run0 :=
  box27034_0_gram230_run0_eq

def box27034_0_gram230 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_0_gram230_checked : box27034_0_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram228_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram230_run (by decide +kernel)

def box27034_0_gram228 : Tree 12 := .split 8 0xb3109364b12063103210b26063406140 4 6 (-132702028681120) box27034_0_gram229 box27034_0_gram230
private theorem box27034_0_gram228_checked : box27034_0_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram228_run box27034_0_gram228_left_eq box27034_0_gram228_right_eq box27034_0_gram229_checked box27034_0_gram230_checked

private def box27034_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram227_right.bind (run row27034Orientation.signs 7 0xb310321060b2b260216061406120))).map Grid.toRows)
private def box27034_0_gram231_run0 : Option (Grid 12) := box27034_0_gram231_run0Rows.map Grid.ofRows
private theorem box27034_0_gram231_run0_eq : (box27034_0_gram227_right.bind (run row27034Orientation.signs 7 0xb310321060b2b260216061406120)) = box27034_0_gram231_run0 := by decide +kernel

private theorem box27034_0_gram231_run : box27034_0_gram227_right.bind (run row27034Orientation.signs 7 0xb310321060b2b260216061406120) = box27034_0_gram231_run0 :=
  box27034_0_gram231_run0_eq

private def box27034_0_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram231_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram231_left : Option (Grid 12) := box27034_0_gram231_leftRows.map Grid.ofRows
private theorem box27034_0_gram231_left_eq : splitChild? row27034Orientation.signs box27034_0_gram231_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram231_left := by decide +kernel

private def box27034_0_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram231_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram231_right : Option (Grid 12) := box27034_0_gram231_rightRows.map Grid.ofRows
private theorem box27034_0_gram231_right_eq : splitChild? row27034Orientation.signs box27034_0_gram231_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram231_right := by decide +kernel

private def box27034_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram231_left.bind (run row27034Orientation.signs 16 0x32404296329693649231423121b0b1403210639493649164b460216063406140))).map Grid.toRows)
private def box27034_0_gram232_run0 : Option (Grid 12) := box27034_0_gram232_run0Rows.map Grid.ofRows
private theorem box27034_0_gram232_run0_eq : (box27034_0_gram231_left.bind (run row27034Orientation.signs 16 0x32404296329693649231423121b0b1403210639493649164b460216063406140)) = box27034_0_gram232_run0 := by decide +kernel

private theorem box27034_0_gram232_run : box27034_0_gram231_left.bind (run row27034Orientation.signs 16 0x32404296329693649231423121b0b1403210639493649164b460216063406140) = box27034_0_gram232_run0 :=
  box27034_0_gram232_run0_eq

def box27034_0_gram232 : Tree 12 := .close 16 0x32404296329693649231423121b0b1403210639493649164b460216063406140
private theorem box27034_0_gram232_checked : box27034_0_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram231_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram232_run (by decide +kernel)

private def box27034_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram231_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_0_gram233_run0 : Option (Grid 12) := box27034_0_gram233_run0Rows.map Grid.ofRows
private theorem box27034_0_gram233_run0_eq : (box27034_0_gram231_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_0_gram233_run0 := by decide +kernel

private theorem box27034_0_gram233_run : box27034_0_gram231_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_0_gram233_run0 :=
  box27034_0_gram233_run0_eq

def box27034_0_gram233 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_0_gram233_checked : box27034_0_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram231_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram233_run (by decide +kernel)

def box27034_0_gram231 : Tree 12 := .split 7 0xb310321060b2b260216061406120 4 6 (-132702028681120) box27034_0_gram232 box27034_0_gram233
private theorem box27034_0_gram231_checked : box27034_0_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram227_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram231_run box27034_0_gram231_left_eq box27034_0_gram231_right_eq box27034_0_gram232_checked box27034_0_gram233_checked

def box27034_0_gram227 : Tree 12 := .split 6 0x42b0421021b0b260b140b410 0 6 (180338888924004) box27034_0_gram228 box27034_0_gram231
private theorem box27034_0_gram227_checked : box27034_0_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram226_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram227_run box27034_0_gram227_left_eq box27034_0_gram227_right_eq box27034_0_gram228_checked box27034_0_gram231_checked

private def box27034_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram226_right.bind (run row27034Orientation.signs 5 0x42314210321021b0b260))).map Grid.toRows)
private def box27034_0_gram234_run0 : Option (Grid 12) := box27034_0_gram234_run0Rows.map Grid.ofRows
private theorem box27034_0_gram234_run0_eq : (box27034_0_gram226_right.bind (run row27034Orientation.signs 5 0x42314210321021b0b260)) = box27034_0_gram234_run0 := by decide +kernel

private theorem box27034_0_gram234_run : box27034_0_gram226_right.bind (run row27034Orientation.signs 5 0x42314210321021b0b260) = box27034_0_gram234_run0 :=
  box27034_0_gram234_run0_eq

private def box27034_0_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram234_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram234_left : Option (Grid 12) := box27034_0_gram234_leftRows.map Grid.ofRows
private theorem box27034_0_gram234_left_eq : splitChild? row27034Orientation.signs box27034_0_gram234_run0 0 0 0 6 (180338888924004) false = box27034_0_gram234_left := by decide +kernel

private def box27034_0_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram234_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram234_right : Option (Grid 12) := box27034_0_gram234_rightRows.map Grid.ofRows
private theorem box27034_0_gram234_right_eq : splitChild? row27034Orientation.signs box27034_0_gram234_run0 0 0 0 6 (180338888924004) true = box27034_0_gram234_right := by decide +kernel

private def box27034_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram234_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b3109364b1206310b260426063406140))).map Grid.toRows)
private def box27034_0_gram235_run0 : Option (Grid 12) := box27034_0_gram235_run0Rows.map Grid.ofRows
private theorem box27034_0_gram235_run0_eq : (box27034_0_gram234_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b3109364b1206310b260426063406140)) = box27034_0_gram235_run0 := by decide +kernel

private theorem box27034_0_gram235_run : box27034_0_gram234_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b963b3109364b1206310b260426063406140) = box27034_0_gram235_run0 :=
  box27034_0_gram235_run0_eq

def box27034_0_gram235 : Tree 12 := .close 13 0x62406420429692b3b963b3109364b1206310b260426063406140
private theorem box27034_0_gram235_checked : box27034_0_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram234_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram235_run (by decide +kernel)

private def box27034_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram234_right.bind (run row27034Orientation.signs 8 0xb3103210936421b0b1206310b2606120))).map Grid.toRows)
private def box27034_0_gram236_run0 : Option (Grid 12) := box27034_0_gram236_run0Rows.map Grid.ofRows
private theorem box27034_0_gram236_run0_eq : (box27034_0_gram234_right.bind (run row27034Orientation.signs 8 0xb3103210936421b0b1206310b2606120)) = box27034_0_gram236_run0 := by decide +kernel

private theorem box27034_0_gram236_run : box27034_0_gram234_right.bind (run row27034Orientation.signs 8 0xb3103210936421b0b1206310b2606120) = box27034_0_gram236_run0 :=
  box27034_0_gram236_run0_eq

private def box27034_0_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram236_run0 0 0 4 6 (-132702028681120) false).map Grid.toRows)
private def box27034_0_gram236_left : Option (Grid 12) := box27034_0_gram236_leftRows.map Grid.ofRows
private theorem box27034_0_gram236_left_eq : splitChild? row27034Orientation.signs box27034_0_gram236_run0 0 0 4 6 (-132702028681120) false = box27034_0_gram236_left := by decide +kernel

private def box27034_0_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram236_run0 0 0 4 6 (-132702028681120) true).map Grid.toRows)
private def box27034_0_gram236_right : Option (Grid 12) := box27034_0_gram236_rightRows.map Grid.ofRows
private theorem box27034_0_gram236_right_eq : splitChild? row27034Orientation.signs box27034_0_gram236_run0 0 0 4 6 (-132702028681120) true = box27034_0_gram236_right := by decide +kernel

private def box27034_0_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram236_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140))).map Grid.toRows)
private def box27034_0_gram237_run0 : Option (Grid 12) := box27034_0_gram237_run0Rows.map Grid.ofRows
private theorem box27034_0_gram237_run0_eq : (box27034_0_gram236_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140)) = box27034_0_gram237_run0 := by decide +kernel

private theorem box27034_0_gram237_run : box27034_0_gram236_left.bind (run row27034Orientation.signs 13 0x429692b3b963423121b0b140321063949364b460216063406140) = box27034_0_gram237_run0 :=
  box27034_0_gram237_run0_eq

def box27034_0_gram237 : Tree 12 := .close 13 0x429692b3b963423121b0b140321063949364b460216063406140
private theorem box27034_0_gram237_checked : box27034_0_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram236_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram237_run (by decide +kernel)

private def box27034_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram236_right.bind (run row27034Orientation.signs 12 0x6294926492b3b963423121404296936492b3b96342606340))).map Grid.toRows)
private def box27034_0_gram238_run0 : Option (Grid 12) := box27034_0_gram238_run0Rows.map Grid.ofRows
private theorem box27034_0_gram238_run0_eq : (box27034_0_gram236_right.bind (run row27034Orientation.signs 12 0x6294926492b3b963423121404296936492b3b96342606340)) = box27034_0_gram238_run0 := by decide +kernel

private theorem box27034_0_gram238_run : box27034_0_gram236_right.bind (run row27034Orientation.signs 12 0x6294926492b3b963423121404296936492b3b96342606340) = box27034_0_gram238_run0 :=
  box27034_0_gram238_run0_eq

def box27034_0_gram238 : Tree 12 := .close 12 0x6294926492b3b963423121404296936492b3b96342606340
private theorem box27034_0_gram238_checked : box27034_0_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram236_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram238_run (by decide +kernel)

def box27034_0_gram236 : Tree 12 := .split 8 0xb3103210936421b0b1206310b2606120 4 6 (-132702028681120) box27034_0_gram237 box27034_0_gram238
private theorem box27034_0_gram236_checked : box27034_0_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram234_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram236_run box27034_0_gram236_left_eq box27034_0_gram236_right_eq box27034_0_gram237_checked box27034_0_gram238_checked

def box27034_0_gram234 : Tree 12 := .split 5 0x42314210321021b0b260 0 6 (180338888924004) box27034_0_gram235 box27034_0_gram236
private theorem box27034_0_gram234_checked : box27034_0_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram226_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram234_run box27034_0_gram234_left_eq box27034_0_gram234_right_eq box27034_0_gram235_checked box27034_0_gram236_checked

def box27034_0_gram226 : Tree 12 := .split 0 0x0 0 11 (84448679934301) box27034_0_gram227 box27034_0_gram234
private theorem box27034_0_gram226_checked : box27034_0_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram220_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram226_run box27034_0_gram226_left_eq box27034_0_gram226_right_eq box27034_0_gram227_checked box27034_0_gram234_checked

def box27034_0_gram220 : Tree 12 := .split 1 0x6120 4 6 (-156520458802562) box27034_0_gram221 box27034_0_gram226
private theorem box27034_0_gram220_checked : box27034_0_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram220_run box27034_0_gram220_left_eq box27034_0_gram220_right_eq box27034_0_gram221_checked box27034_0_gram226_checked

def box27034_0_gram200 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box27034_0_gram201 box27034_0_gram220
private theorem box27034_0_gram200_checked : box27034_0_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram166_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram200_run box27034_0_gram200_left_eq box27034_0_gram200_right_eq box27034_0_gram201_checked box27034_0_gram220_checked

def box27034_0_gram166 : Tree 12 := .split 2 0xb4966394 0 11 (60506952112072) box27034_0_gram167 box27034_0_gram200
theorem box27034_0_gram166_checked : box27034_0_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram166_run box27034_0_gram166_left_eq box27034_0_gram166_right_eq box27034_0_gram167_checked box27034_0_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
