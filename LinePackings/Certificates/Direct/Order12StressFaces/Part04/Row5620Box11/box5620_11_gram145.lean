module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram95_right.bind (run row5620Orientation.signs 5 0x32102130321021303296))).map Grid.toRows)
private def box5620_11_gram145_run0 : Option (Grid 12) := box5620_11_gram145_run0Rows.map Grid.ofRows
private theorem box5620_11_gram145_run0_eq : (box5620_11_gram95_right.bind (run row5620Orientation.signs 5 0x32102130321021303296)) = box5620_11_gram145_run0 := by decide +kernel

private theorem box5620_11_gram145_run : box5620_11_gram95_right.bind (run row5620Orientation.signs 5 0x32102130321021303296) = box5620_11_gram145_run0 :=
  box5620_11_gram145_run0_eq

private def box5620_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram145_run0 0 0 7 9 (-71177256309251) false).map Grid.toRows)
private def box5620_11_gram145_left : Option (Grid 12) := box5620_11_gram145_leftRows.map Grid.ofRows
private theorem box5620_11_gram145_left_eq : splitChild? row5620Orientation.signs box5620_11_gram145_run0 0 0 7 9 (-71177256309251) false = box5620_11_gram145_left := by decide +kernel

private def box5620_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram145_run0 0 0 7 9 (-71177256309251) true).map Grid.toRows)
private def box5620_11_gram145_right : Option (Grid 12) := box5620_11_gram145_rightRows.map Grid.ofRows
private theorem box5620_11_gram145_right_eq : splitChild? row5620Orientation.signs box5620_11_gram145_run0 0 0 7 9 (-71177256309251) true = box5620_11_gram145_right := by decide +kernel

private def box5620_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram145_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293))).map Grid.toRows)
private def box5620_11_gram146_run0 : Option (Grid 12) := box5620_11_gram146_run0Rows.map Grid.ofRows
private theorem box5620_11_gram146_run0_eq : (box5620_11_gram145_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293)) = box5620_11_gram146_run0 := by decide +kernel

private theorem box5620_11_gram146_run : box5620_11_gram145_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293) = box5620_11_gram146_run0 :=
  box5620_11_gram146_run0_eq

private def box5620_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram146_run0 0 0 1 9 (57013623548550) false).map Grid.toRows)
private def box5620_11_gram146_left : Option (Grid 12) := box5620_11_gram146_leftRows.map Grid.ofRows
private theorem box5620_11_gram146_left_eq : splitChild? row5620Orientation.signs box5620_11_gram146_run0 0 0 1 9 (57013623548550) false = box5620_11_gram146_left := by decide +kernel

private def box5620_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram146_run0 0 0 1 9 (57013623548550) true).map Grid.toRows)
private def box5620_11_gram146_right : Option (Grid 12) := box5620_11_gram146_rightRows.map Grid.ofRows
private theorem box5620_11_gram146_right_eq : splitChild? row5620Orientation.signs box5620_11_gram146_run0 0 0 1 9 (57013623548550) true = box5620_11_gram146_right := by decide +kernel

private def box5620_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram146_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321))).map Grid.toRows)
private def box5620_11_gram147_run0 : Option (Grid 12) := box5620_11_gram147_run0Rows.map Grid.ofRows
private theorem box5620_11_gram147_run0_eq : (box5620_11_gram146_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321)) = box5620_11_gram147_run0 := by decide +kernel

private theorem box5620_11_gram147_run : box5620_11_gram146_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321) = box5620_11_gram147_run0 :=
  box5620_11_gram147_run0_eq

def box5620_11_gram147 : Tree 12 := .close 7 0x9062903260323291923190319321
private theorem box5620_11_gram147_checked : box5620_11_gram147.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram146_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram147_run (by decide +kernel)

private def box5620_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram146_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_11_gram148_run0 : Option (Grid 12) := box5620_11_gram148_run0Rows.map Grid.ofRows
private theorem box5620_11_gram148_run0_eq : (box5620_11_gram146_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_11_gram148_run0 := by decide +kernel

private theorem box5620_11_gram148_run : box5620_11_gram146_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_11_gram148_run0 :=
  box5620_11_gram148_run0_eq

def box5620_11_gram148 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_11_gram148_checked : box5620_11_gram148.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram146_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram148_run (by decide +kernel)

def box5620_11_gram146 : Tree 12 := .split 7 0x8194918481629832913293218293 1 9 (57013623548550) box5620_11_gram147 box5620_11_gram148
private theorem box5620_11_gram146_checked : box5620_11_gram146.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram145_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram146_run box5620_11_gram146_left_eq box5620_11_gram146_right_eq box5620_11_gram147_checked box5620_11_gram148_checked

private def box5620_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram145_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293))).map Grid.toRows)
private def box5620_11_gram149_run0 : Option (Grid 12) := box5620_11_gram149_run0Rows.map Grid.ofRows
private theorem box5620_11_gram149_run0_eq : (box5620_11_gram145_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293)) = box5620_11_gram149_run0 := by decide +kernel

private theorem box5620_11_gram149_run : box5620_11_gram145_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293) = box5620_11_gram149_run0 :=
  box5620_11_gram149_run0_eq

private def box5620_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram149_run0 0 0 1 9 (57013623548550) false).map Grid.toRows)
private def box5620_11_gram149_left : Option (Grid 12) := box5620_11_gram149_leftRows.map Grid.ofRows
private theorem box5620_11_gram149_left_eq : splitChild? row5620Orientation.signs box5620_11_gram149_run0 0 0 1 9 (57013623548550) false = box5620_11_gram149_left := by decide +kernel

private def box5620_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram149_run0 0 0 1 9 (57013623548550) true).map Grid.toRows)
private def box5620_11_gram149_right : Option (Grid 12) := box5620_11_gram149_rightRows.map Grid.ofRows
private theorem box5620_11_gram149_right_eq : splitChild? row5620Orientation.signs box5620_11_gram149_run0 0 0 1 9 (57013623548550) true = box5620_11_gram149_right := by decide +kernel

private def box5620_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram149_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321))).map Grid.toRows)
private def box5620_11_gram150_run0 : Option (Grid 12) := box5620_11_gram150_run0Rows.map Grid.ofRows
private theorem box5620_11_gram150_run0_eq : (box5620_11_gram149_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321)) = box5620_11_gram150_run0 := by decide +kernel

private theorem box5620_11_gram150_run : box5620_11_gram149_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321) = box5620_11_gram150_run0 :=
  box5620_11_gram150_run0_eq

def box5620_11_gram150 : Tree 12 := .close 7 0x9062903260323291923190319321
private theorem box5620_11_gram150_checked : box5620_11_gram150.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram150_run (by decide +kernel)

private def box5620_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram149_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_11_gram151_run0 : Option (Grid 12) := box5620_11_gram151_run0Rows.map Grid.ofRows
private theorem box5620_11_gram151_run0_eq : (box5620_11_gram149_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_11_gram151_run0 := by decide +kernel

private theorem box5620_11_gram151_run : box5620_11_gram149_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_11_gram151_run0 :=
  box5620_11_gram151_run0_eq

def box5620_11_gram151 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_11_gram151_checked : box5620_11_gram151.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram149_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram151_run (by decide +kernel)

def box5620_11_gram149 : Tree 12 := .split 7 0x8194918481629832913293218293 1 9 (57013623548550) box5620_11_gram150 box5620_11_gram151
private theorem box5620_11_gram149_checked : box5620_11_gram149.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram145_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram149_run box5620_11_gram149_left_eq box5620_11_gram149_right_eq box5620_11_gram150_checked box5620_11_gram151_checked

def box5620_11_gram145 : Tree 12 := .split 5 0x32102130321021303296 7 9 (-71177256309251) box5620_11_gram146 box5620_11_gram149
theorem box5620_11_gram145_checked : box5620_11_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram145_run box5620_11_gram145_left_eq box5620_11_gram145_right_eq box5620_11_gram146_checked box5620_11_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
