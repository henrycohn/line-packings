module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_10_gram119_run : box19941_10_gram91_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram91_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram91_right

private def box19941_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_right 0 0 3 11 (-149196761651284) false).map Grid.toRows)
private def box19941_10_gram119_left : Option (Grid 12) := box19941_10_gram119_leftRows.map Grid.ofRows
private theorem box19941_10_gram119_left_eq : splitChild? row19941Orientation.signs box19941_10_gram91_right 0 0 3 11 (-149196761651284) false = box19941_10_gram119_left := by decide +kernel

private def box19941_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_right 0 0 3 11 (-149196761651284) true).map Grid.toRows)
private def box19941_10_gram119_right : Option (Grid 12) := box19941_10_gram119_rightRows.map Grid.ofRows
private theorem box19941_10_gram119_right_eq : splitChild? row19941Orientation.signs box19941_10_gram91_right 0 0 3 11 (-149196761651284) true = box19941_10_gram119_right := by decide +kernel

private def box19941_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram119_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram120_run0 : Option (Grid 12) := box19941_10_gram120_run0Rows.map Grid.ofRows
private theorem box19941_10_gram120_run0_eq : (box19941_10_gram119_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram120_run0 := by decide +kernel

private theorem box19941_10_gram120_run : box19941_10_gram119_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram120_run0 :=
  box19941_10_gram120_run0_eq

def box19941_10_gram120 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram120_checked : box19941_10_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram119_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram120_run (by decide +kernel)

private def box19941_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram119_right.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_10_gram121_run0 : Option (Grid 12) := box19941_10_gram121_run0Rows.map Grid.ofRows
private theorem box19941_10_gram121_run0_eq : (box19941_10_gram119_right.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba)) = box19941_10_gram121_run0 := by decide +kernel

private theorem box19941_10_gram121_run : box19941_10_gram119_right.bind (run row19941Orientation.signs 23 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba) = box19941_10_gram121_run0 :=
  box19941_10_gram121_run0_eq

private def box19941_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram121_run0 0 0 1 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram121_left : Option (Grid 12) := box19941_10_gram121_leftRows.map Grid.ofRows
private theorem box19941_10_gram121_left_eq : splitChild? row19941Orientation.signs box19941_10_gram121_run0 0 0 1 11 (89047139133544) false = box19941_10_gram121_left := by decide +kernel

private def box19941_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram121_run0 0 0 1 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram121_right : Option (Grid 12) := box19941_10_gram121_rightRows.map Grid.ofRows
private theorem box19941_10_gram121_right_eq : splitChild? row19941Orientation.signs box19941_10_gram121_run0 0 0 1 11 (89047139133544) true = box19941_10_gram121_right := by decide +kernel

private def box19941_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram121_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b7a474b1b471))).map Grid.toRows)
private def box19941_10_gram122_run0 : Option (Grid 12) := box19941_10_gram122_run0Rows.map Grid.ofRows
private theorem box19941_10_gram122_run0_eq : (box19941_10_gram121_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b7a474b1b471)) = box19941_10_gram122_run0 := by decide +kernel

private theorem box19941_10_gram122_run : box19941_10_gram121_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b7a474b1b471) = box19941_10_gram122_run0 :=
  box19941_10_gram122_run0_eq

def box19941_10_gram122 : Tree 12 := .close 6 0xb1a7a1b471b4b7a474b1b471
private theorem box19941_10_gram122_checked : box19941_10_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram122_run (by decide +kernel)

private def box19941_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram121_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b671b74164b0b6a7a67464b06532b6716320612074bab6a7a674605250b1b74164b074bab6a7a674b073b741b34174ba70b4435154b1b051b731))).map Grid.toRows)
private def box19941_10_gram123_run0 : Option (Grid 12) := box19941_10_gram123_run0Rows.map Grid.ofRows
private theorem box19941_10_gram123_run0_eq : (box19941_10_gram121_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b671b74164b0b6a7a67464b06532b6716320612074bab6a7a674605250b1b74164b074bab6a7a674b073b741b34174ba70b4435154b1b051b731)) = box19941_10_gram123_run0 := by decide +kernel

private theorem box19941_10_gram123_run : box19941_10_gram121_right.bind (run row19941Orientation.signs 32 0x74bab6a7a674b671b74164b0b6a7a67464b06532b6716320612074bab6a7a674605250b1b74164b074bab6a7a674b073b741b34174ba70b4435154b1b051b731) = box19941_10_gram123_run0 :=
  box19941_10_gram123_run0_eq

private def box19941_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram123_run0 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram123_left : Option (Grid 12) := box19941_10_gram123_leftRows.map Grid.ofRows
private theorem box19941_10_gram123_left_eq : splitChild? row19941Orientation.signs box19941_10_gram123_run0 0 0 4 11 (89047139133544) false = box19941_10_gram123_left := by decide +kernel

private def box19941_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram123_run0 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram123_right : Option (Grid 12) := box19941_10_gram123_rightRows.map Grid.ofRows
private theorem box19941_10_gram123_right_eq : splitChild? row19941Orientation.signs box19941_10_gram123_run0 0 0 4 11 (89047139133544) true = box19941_10_gram123_right := by decide +kernel

private def box19941_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram123_left.bind (run row19941Orientation.signs 32 0x219661b521b561b49174b654b263653264b192719761726163b0b6a7637597b461b460b491a4a974b67461526052653264b150b1b671b741b341612074ba71bab6a7637575b4a1b461b460b461b3b07354b143b1b671b741b341))).map Grid.toRows)
private def box19941_10_gram124_run0 : Option (Grid 12) := box19941_10_gram124_run0Rows.map Grid.ofRows
private theorem box19941_10_gram124_run0_eq : (box19941_10_gram123_left.bind (run row19941Orientation.signs 32 0x219661b521b561b49174b654b263653264b192719761726163b0b6a7637597b461b460b491a4a974b67461526052653264b150b1b671b741b341612074ba71bab6a7637575b4a1b461b460b461b3b07354b143b1b671b741b341)) = box19941_10_gram124_run0 := by decide +kernel

private def box19941_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram124_run0.bind (run row19941Orientation.signs 13 0x219661b521b561b49174b654b263653264b192719761726163b0))).map Grid.toRows)
private def box19941_10_gram124_run32 : Option (Grid 12) := box19941_10_gram124_run32Rows.map Grid.ofRows
private theorem box19941_10_gram124_run32_eq : (box19941_10_gram124_run0.bind (run row19941Orientation.signs 13 0x219661b521b561b49174b654b263653264b192719761726163b0)) = box19941_10_gram124_run32 := by decide +kernel

private theorem box19941_10_gram124_run : box19941_10_gram123_left.bind (run row19941Orientation.signs 45 0x219661b521b561b49174b654b263653264b192719761726163b0b6a7637597b461b460b491a4a974b67461526052653264b150b1b671b741b341612074ba71bab6a7637575b4a1b461b460b461b3b07354b143b1b671b741b341) = box19941_10_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x219661b521b561b49174b654b263653264b192719761726163b0b6a7637597b461b460b491a4a974b67461526052653264b150b1b671b741b341612074ba71bab6a7637575b4a1b461b460b461b3b07354b143b1b671b741b341 box19941_10_gram124_run0_eq (box19941_10_gram124_run32_eq)

def box19941_10_gram124 : Tree 12 := .close 45 0x219661b521b561b49174b654b263653264b192719761726163b0b6a7637597b461b460b491a4a974b67461526052653264b150b1b671b741b341612074ba71bab6a7637575b4a1b461b460b461b3b07354b143b1b671b741b341
private theorem box19941_10_gram124_checked : box19941_10_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram124_run (by decide +kernel)

private def box19941_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram123_right.bind (run row19941Orientation.signs 16 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a67461b374b1b74164b0))).map Grid.toRows)
private def box19941_10_gram125_run0 : Option (Grid 12) := box19941_10_gram125_run0Rows.map Grid.ofRows
private theorem box19941_10_gram125_run0_eq : (box19941_10_gram123_right.bind (run row19941Orientation.signs 16 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a67461b374b1b74164b0)) = box19941_10_gram125_run0 := by decide +kernel

private theorem box19941_10_gram125_run : box19941_10_gram123_right.bind (run row19941Orientation.signs 16 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a67461b374b1b74164b0) = box19941_10_gram125_run0 :=
  box19941_10_gram125_run0_eq

def box19941_10_gram125 : Tree 12 := .close 16 0xb6a1b671a671b74174ba71ba61a7a1b471b461b4b674a67461b374b1b74164b0
private theorem box19941_10_gram125_checked : box19941_10_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram125_run (by decide +kernel)

def box19941_10_gram123 : Tree 12 := .split 32 0x74bab6a7a674b671b74164b0b6a7a67464b06532b6716320612074bab6a7a674605250b1b74164b074bab6a7a674b073b741b34174ba70b4435154b1b051b731 4 11 (89047139133544) box19941_10_gram124 box19941_10_gram125
private theorem box19941_10_gram123_checked : box19941_10_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram121_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram123_run box19941_10_gram123_left_eq box19941_10_gram123_right_eq box19941_10_gram124_checked box19941_10_gram125_checked

def box19941_10_gram121 : Tree 12 := .split 23 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174ba 1 11 (89047139133544) box19941_10_gram122 box19941_10_gram123
private theorem box19941_10_gram121_checked : box19941_10_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram121_run box19941_10_gram121_left_eq box19941_10_gram121_right_eq box19941_10_gram122_checked box19941_10_gram123_checked

def box19941_10_gram119 : Tree 12 := .split 0 0x0 3 11 (-149196761651284) box19941_10_gram120 box19941_10_gram121
theorem box19941_10_gram119_checked : box19941_10_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram119_run box19941_10_gram119_left_eq box19941_10_gram119_right_eq box19941_10_gram120_checked box19941_10_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
