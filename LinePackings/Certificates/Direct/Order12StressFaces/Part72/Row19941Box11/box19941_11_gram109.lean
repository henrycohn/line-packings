module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram83_right.bind (run row19941Orientation.signs 7 0x74bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_11_gram109_run0 : Option (Grid 12) := box19941_11_gram109_run0Rows.map Grid.ofRows
private theorem box19941_11_gram109_run0_eq : (box19941_11_gram83_right.bind (run row19941Orientation.signs 7 0x74bab74174bab74174bab74174ba)) = box19941_11_gram109_run0 := by decide +kernel

private theorem box19941_11_gram109_run : box19941_11_gram83_right.bind (run row19941Orientation.signs 7 0x74bab74174bab74174bab74174ba) = box19941_11_gram109_run0 :=
  box19941_11_gram109_run0_eq

private def box19941_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram109_run0 0 0 3 11 (-149096770332920) false).map Grid.toRows)
private def box19941_11_gram109_left : Option (Grid 12) := box19941_11_gram109_leftRows.map Grid.ofRows
private theorem box19941_11_gram109_left_eq : splitChild? row19941Orientation.signs box19941_11_gram109_run0 0 0 3 11 (-149096770332920) false = box19941_11_gram109_left := by decide +kernel

private def box19941_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram109_run0 0 0 3 11 (-149096770332920) true).map Grid.toRows)
private def box19941_11_gram109_right : Option (Grid 12) := box19941_11_gram109_rightRows.map Grid.ofRows
private theorem box19941_11_gram109_right_eq : splitChild? row19941Orientation.signs box19941_11_gram109_run0 0 0 3 11 (-149096770332920) true = box19941_11_gram109_right := by decide +kernel

private def box19941_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram109_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_11_gram110_run0 : Option (Grid 12) := box19941_11_gram110_run0Rows.map Grid.ofRows
private theorem box19941_11_gram110_run0_eq : (box19941_11_gram109_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_11_gram110_run0 := by decide +kernel

private theorem box19941_11_gram110_run : box19941_11_gram109_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_11_gram110_run0 :=
  box19941_11_gram110_run0_eq

def box19941_11_gram110 : Tree 12 := .close 1 0xb031
private theorem box19941_11_gram110_checked : box19941_11_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram110_run (by decide +kernel)

private def box19941_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram109_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_11_gram111_run0 : Option (Grid 12) := box19941_11_gram111_run0Rows.map Grid.ofRows
private theorem box19941_11_gram111_run0_eq : (box19941_11_gram109_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741)) = box19941_11_gram111_run0 := by decide +kernel

private theorem box19941_11_gram111_run : box19941_11_gram109_right.bind (run row19941Orientation.signs 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741) = box19941_11_gram111_run0 :=
  box19941_11_gram111_run0_eq

private def box19941_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram111_run0 0 0 1 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram111_left : Option (Grid 12) := box19941_11_gram111_leftRows.map Grid.ofRows
private theorem box19941_11_gram111_left_eq : splitChild? row19941Orientation.signs box19941_11_gram111_run0 0 0 1 11 (89453929917238) false = box19941_11_gram111_left := by decide +kernel

private def box19941_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram111_run0 0 0 1 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram111_right : Option (Grid 12) := box19941_11_gram111_rightRows.map Grid.ofRows
private theorem box19941_11_gram111_right_eq : splitChild? row19941Orientation.signs box19941_11_gram111_run0 0 0 1 11 (89453929917238) true = box19941_11_gram111_right := by decide +kernel

private def box19941_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram111_left.bind (run row19941Orientation.signs 6 0xb47174bab7a474b1b471b741))).map Grid.toRows)
private def box19941_11_gram112_run0 : Option (Grid 12) := box19941_11_gram112_run0Rows.map Grid.ofRows
private theorem box19941_11_gram112_run0_eq : (box19941_11_gram111_left.bind (run row19941Orientation.signs 6 0xb47174bab7a474b1b471b741)) = box19941_11_gram112_run0 := by decide +kernel

private theorem box19941_11_gram112_run : box19941_11_gram111_left.bind (run row19941Orientation.signs 6 0xb47174bab7a474b1b471b741) = box19941_11_gram112_run0 :=
  box19941_11_gram112_run0_eq

def box19941_11_gram112 : Tree 12 := .close 6 0xb47174bab7a474b1b471b741
private theorem box19941_11_gram112_checked : box19941_11_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram112_run (by decide +kernel)

private def box19941_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram111_right.bind (run row19941Orientation.signs 17 0xb6a7a674653264b06320b6a7a674605250b1b073b34170b4435174ba54b1b051b731))).map Grid.toRows)
private def box19941_11_gram113_run0 : Option (Grid 12) := box19941_11_gram113_run0Rows.map Grid.ofRows
private theorem box19941_11_gram113_run0_eq : (box19941_11_gram111_right.bind (run row19941Orientation.signs 17 0xb6a7a674653264b06320b6a7a674605250b1b073b34170b4435174ba54b1b051b731)) = box19941_11_gram113_run0 := by decide +kernel

private theorem box19941_11_gram113_run : box19941_11_gram111_right.bind (run row19941Orientation.signs 17 0xb6a7a674653264b06320b6a7a674605250b1b073b34170b4435174ba54b1b051b731) = box19941_11_gram113_run0 :=
  box19941_11_gram113_run0_eq

private def box19941_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram113_run0 0 0 4 11 (89453929917238) false).map Grid.toRows)
private def box19941_11_gram113_left : Option (Grid 12) := box19941_11_gram113_leftRows.map Grid.ofRows
private theorem box19941_11_gram113_left_eq : splitChild? row19941Orientation.signs box19941_11_gram113_run0 0 0 4 11 (89453929917238) false = box19941_11_gram113_left := by decide +kernel

private def box19941_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram113_run0 0 0 4 11 (89453929917238) true).map Grid.toRows)
private def box19941_11_gram113_right : Option (Grid 12) := box19941_11_gram113_rightRows.map Grid.ofRows
private theorem box19941_11_gram113_right_eq : splitChild? row19941Orientation.signs box19941_11_gram113_run0 0 0 4 11 (89453929917238) true = box19941_11_gram113_right := by decide +kernel

private def box19941_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram113_left.bind (run row19941Orientation.signs 32 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b491a4a974b674a67487b381b3b0736052653264b150b1b671b741b3414031612074bab6a76375a5b475b4a1b461b460b4a674b07354b143b1b671b741b34164b0))).map Grid.toRows)
private def box19941_11_gram114_run0 : Option (Grid 12) := box19941_11_gram114_run0Rows.map Grid.ofRows
private theorem box19941_11_gram114_run0_eq : (box19941_11_gram113_left.bind (run row19941Orientation.signs 32 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b491a4a974b674a67487b381b3b0736052653264b150b1b671b741b3414031612074bab6a76375a5b475b4a1b461b460b4a674b07354b143b1b671b741b34164b0)) = box19941_11_gram114_run0 := by decide +kernel

private def box19941_11_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram114_run0.bind (run row19941Orientation.signs 23 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b4))).map Grid.toRows)
private def box19941_11_gram114_run32 : Option (Grid 12) := box19941_11_gram114_run32Rows.map Grid.ofRows
private theorem box19941_11_gram114_run32_eq : (box19941_11_gram114_run0.bind (run row19941Orientation.signs 23 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b4)) = box19941_11_gram114_run32 := by decide +kernel

private theorem box19941_11_gram114_run : box19941_11_gram113_left.bind (run row19941Orientation.signs 55 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b491a4a974b674a67487b381b3b0736052653264b150b1b671b741b3414031612074bab6a76375a5b475b4a1b461b460b4a674b07354b143b1b671b741b34164b0) = box19941_11_gram114_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b491a4a974b674a67487b381b3b0736052653264b150b1b671b741b3414031612074bab6a76375a5b475b4a1b461b460b4a674b07354b143b1b671b741b34164b0 box19941_11_gram114_run0_eq (box19941_11_gram114_run32_eq)

def box19941_11_gram114 : Tree 12 := .close 55 0x41a77496a19664b561b5a67561b4a9749174b65471836532976163b0612074bab6a7a675637597b475b461b460b491a4a974b674a67487b381b3b0736052653264b150b1b671b741b3414031612074bab6a76375a5b475b4a1b461b460b4a674b07354b143b1b671b741b34164b0
private theorem box19941_11_gram114_checked : box19941_11_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram114_run (by decide +kernel)

private def box19941_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram113_right.bind (run row19941Orientation.signs 22 0x61a7a675a5b475b4a1b471b461b4b674a674b4715471b741754164b074bab6a775b4a67454b1b671b74164b0))).map Grid.toRows)
private def box19941_11_gram115_run0 : Option (Grid 12) := box19941_11_gram115_run0Rows.map Grid.ofRows
private theorem box19941_11_gram115_run0_eq : (box19941_11_gram113_right.bind (run row19941Orientation.signs 22 0x61a7a675a5b475b4a1b471b461b4b674a674b4715471b741754164b074bab6a775b4a67454b1b671b74164b0)) = box19941_11_gram115_run0 := by decide +kernel

private theorem box19941_11_gram115_run : box19941_11_gram113_right.bind (run row19941Orientation.signs 22 0x61a7a675a5b475b4a1b471b461b4b674a674b4715471b741754164b074bab6a775b4a67454b1b671b74164b0) = box19941_11_gram115_run0 :=
  box19941_11_gram115_run0_eq

def box19941_11_gram115 : Tree 12 := .close 22 0x61a7a675a5b475b4a1b471b461b4b674a674b4715471b741754164b074bab6a775b4a67454b1b671b74164b0
private theorem box19941_11_gram115_checked : box19941_11_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram115_run (by decide +kernel)

def box19941_11_gram113 : Tree 12 := .split 17 0xb6a7a674653264b06320b6a7a674605250b1b073b34170b4435174ba54b1b051b731 4 11 (89453929917238) box19941_11_gram114 box19941_11_gram115
private theorem box19941_11_gram113_checked : box19941_11_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram113_run box19941_11_gram113_left_eq box19941_11_gram113_right_eq box19941_11_gram114_checked box19941_11_gram115_checked

def box19941_11_gram111 : Tree 12 := .split 24 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab741 1 11 (89453929917238) box19941_11_gram112 box19941_11_gram113
private theorem box19941_11_gram111_checked : box19941_11_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram111_run box19941_11_gram111_left_eq box19941_11_gram111_right_eq box19941_11_gram112_checked box19941_11_gram113_checked

def box19941_11_gram109 : Tree 12 := .split 7 0x74bab74174bab74174bab74174ba 3 11 (-149096770332920) box19941_11_gram110 box19941_11_gram111
theorem box19941_11_gram109_checked : box19941_11_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram109_run box19941_11_gram109_left_eq box19941_11_gram109_right_eq box19941_11_gram110_checked box19941_11_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
