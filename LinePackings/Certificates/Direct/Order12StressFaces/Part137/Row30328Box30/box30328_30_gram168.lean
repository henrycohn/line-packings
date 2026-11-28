module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7))).map Grid.toRows)
private def box30328_30_gram168_run0 : Option (Grid 12) := box30328_30_gram168_run0Rows.map Grid.ofRows
private theorem box30328_30_gram168_run0_eq : (box30328_30_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7)) = box30328_30_gram168_run0 := by decide +kernel

private theorem box30328_30_gram168_run : box30328_30_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7) = box30328_30_gram168_run0 :=
  box30328_30_gram168_run0_eq

private def box30328_30_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram168_run0 0 0 0 5 (74785813889194) false).map Grid.toRows)
private def box30328_30_gram168_left : Option (Grid 12) := box30328_30_gram168_leftRows.map Grid.ofRows
private theorem box30328_30_gram168_left_eq : splitChild? row30328Orientation.signs box30328_30_gram168_run0 0 0 0 5 (74785813889194) false = box30328_30_gram168_left := by decide +kernel

private def box30328_30_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram168_run0 0 0 0 5 (74785813889194) true).map Grid.toRows)
private def box30328_30_gram168_right : Option (Grid 12) := box30328_30_gram168_rightRows.map Grid.ofRows
private theorem box30328_30_gram168_right_eq : splitChild? row30328Orientation.signs box30328_30_gram168_run0 0 0 0 5 (74785813889194) true = box30328_30_gram168_right := by decide +kernel

private def box30328_30_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram168_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150))).map Grid.toRows)
private def box30328_30_gram169_run0 : Option (Grid 12) := box30328_30_gram169_run0Rows.map Grid.ofRows
private theorem box30328_30_gram169_run0_eq : (box30328_30_gram168_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150)) = box30328_30_gram169_run0 := by decide +kernel

private theorem box30328_30_gram169_run : box30328_30_gram168_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150) = box30328_30_gram169_run0 :=
  box30328_30_gram169_run0_eq

def box30328_30_gram169 : Tree 12 := .close 6 0x205121505021215050212150
private theorem box30328_30_gram169_checked : box30328_30_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram169_run (by decide +kernel)

private def box30328_30_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram168_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_30_gram170_run0 : Option (Grid 12) := box30328_30_gram170_run0Rows.map Grid.ofRows
private theorem box30328_30_gram170_run0_eq : (box30328_30_gram168_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_30_gram170_run0 := by decide +kernel

private theorem box30328_30_gram170_run : box30328_30_gram168_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_30_gram170_run0 :=
  box30328_30_gram170_run0_eq

private def box30328_30_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram170_run0 0 0 0 7 (74785813889194) false).map Grid.toRows)
private def box30328_30_gram170_left : Option (Grid 12) := box30328_30_gram170_leftRows.map Grid.ofRows
private theorem box30328_30_gram170_left_eq : splitChild? row30328Orientation.signs box30328_30_gram170_run0 0 0 0 7 (74785813889194) false = box30328_30_gram170_left := by decide +kernel

private def box30328_30_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram170_run0 0 0 0 7 (74785813889194) true).map Grid.toRows)
private def box30328_30_gram170_right : Option (Grid 12) := box30328_30_gram170_rightRows.map Grid.ofRows
private theorem box30328_30_gram170_right_eq : splitChild? row30328Orientation.signs box30328_30_gram170_run0 0 0 0 7 (74785813889194) true = box30328_30_gram170_right := by decide +kernel

private def box30328_30_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram170_left.bind (run row30328Orientation.signs 3 0x706560526570))).map Grid.toRows)
private def box30328_30_gram171_run0 : Option (Grid 12) := box30328_30_gram171_run0Rows.map Grid.ofRows
private theorem box30328_30_gram171_run0_eq : (box30328_30_gram170_left.bind (run row30328Orientation.signs 3 0x706560526570)) = box30328_30_gram171_run0 := by decide +kernel

private theorem box30328_30_gram171_run : box30328_30_gram170_left.bind (run row30328Orientation.signs 3 0x706560526570) = box30328_30_gram171_run0 :=
  box30328_30_gram171_run0_eq

def box30328_30_gram171 : Tree 12 := .close 3 0x706560526570
private theorem box30328_30_gram171_checked : box30328_30_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram171_run (by decide +kernel)

private def box30328_30_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram170_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_30_gram172_run0 : Option (Grid 12) := box30328_30_gram172_run0Rows.map Grid.ofRows
private theorem box30328_30_gram172_run0_eq : (box30328_30_gram170_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_30_gram172_run0 := by decide +kernel

private theorem box30328_30_gram172_run : box30328_30_gram170_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_30_gram172_run0 :=
  box30328_30_gram172_run0_eq

private def box30328_30_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram172_run0 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram172_left : Option (Grid 12) := box30328_30_gram172_leftRows.map Grid.ofRows
private theorem box30328_30_gram172_left_eq : splitChild? row30328Orientation.signs box30328_30_gram172_run0 0 0 5 7 (-93275503996543) false = box30328_30_gram172_left := by decide +kernel

private def box30328_30_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram172_run0 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram172_right : Option (Grid 12) := box30328_30_gram172_rightRows.map Grid.ofRows
private theorem box30328_30_gram172_right_eq : splitChild? row30328Orientation.signs box30328_30_gram172_run0 0 0 5 7 (-93275503996543) true = box30328_30_gram172_right := by decide +kernel

private def box30328_30_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram172_left.bind (run row30328Orientation.signs 10 0x605265706075607272b565b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_30_gram173_run0 : Option (Grid 12) := box30328_30_gram173_run0Rows.map Grid.ofRows
private theorem box30328_30_gram173_run0_eq : (box30328_30_gram172_left.bind (run row30328Orientation.signs 10 0x605265706075607272b565b7b2a672a6a6b5ba75)) = box30328_30_gram173_run0 := by decide +kernel

private theorem box30328_30_gram173_run : box30328_30_gram172_left.bind (run row30328Orientation.signs 10 0x605265706075607272b565b7b2a672a6a6b5ba75) = box30328_30_gram173_run0 :=
  box30328_30_gram173_run0_eq

def box30328_30_gram173 : Tree 12 := .close 10 0x605265706075607272b565b7b2a672a6a6b5ba75
private theorem box30328_30_gram173_checked : box30328_30_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram173_run (by decide +kernel)

private def box30328_30_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram172_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_30_gram174_run0 : Option (Grid 12) := box30328_30_gram174_run0Rows.map Grid.ofRows
private theorem box30328_30_gram174_run0_eq : (box30328_30_gram172_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_30_gram174_run0 := by decide +kernel

private theorem box30328_30_gram174_run : box30328_30_gram172_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_30_gram174_run0 :=
  box30328_30_gram174_run0_eq

def box30328_30_gram174 : Tree 12 := .close 3 0x807580738750
private theorem box30328_30_gram174_checked : box30328_30_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram174_run (by decide +kernel)

def box30328_30_gram172 : Tree 12 := .split 1 0x8073 5 7 (-93275503996543) box30328_30_gram173 box30328_30_gram174
private theorem box30328_30_gram172_checked : box30328_30_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram170_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram172_run box30328_30_gram172_left_eq box30328_30_gram172_right_eq box30328_30_gram173_checked box30328_30_gram174_checked

def box30328_30_gram170 : Tree 12 := .split 1 0x6052 0 7 (74785813889194) box30328_30_gram171 box30328_30_gram172
private theorem box30328_30_gram170_checked : box30328_30_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram170_run box30328_30_gram170_left_eq box30328_30_gram170_right_eq box30328_30_gram171_checked box30328_30_gram172_checked

def box30328_30_gram168 : Tree 12 := .split 4 0x876565b775a665a7 0 5 (74785813889194) box30328_30_gram169 box30328_30_gram170
theorem box30328_30_gram168_checked : box30328_30_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram168_run box30328_30_gram168_left_eq box30328_30_gram168_right_eq box30328_30_gram169_checked box30328_30_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
