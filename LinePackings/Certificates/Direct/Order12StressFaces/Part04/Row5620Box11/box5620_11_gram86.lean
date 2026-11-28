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
private def box5620_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram2_right.bind (run row5620Orientation.signs 5 0x32102130321021303296))).map Grid.toRows)
private def box5620_11_gram86_run0 : Option (Grid 12) := box5620_11_gram86_run0Rows.map Grid.ofRows
private theorem box5620_11_gram86_run0_eq : (box5620_11_gram2_right.bind (run row5620Orientation.signs 5 0x32102130321021303296)) = box5620_11_gram86_run0 := by decide +kernel

private theorem box5620_11_gram86_run : box5620_11_gram2_right.bind (run row5620Orientation.signs 5 0x32102130321021303296) = box5620_11_gram86_run0 :=
  box5620_11_gram86_run0_eq

private def box5620_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram86_run0 0 0 7 9 (-162539828117555) false).map Grid.toRows)
private def box5620_11_gram86_left : Option (Grid 12) := box5620_11_gram86_leftRows.map Grid.ofRows
private theorem box5620_11_gram86_left_eq : splitChild? row5620Orientation.signs box5620_11_gram86_run0 0 0 7 9 (-162539828117555) false = box5620_11_gram86_left := by decide +kernel

private def box5620_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram86_run0 0 0 7 9 (-162539828117555) true).map Grid.toRows)
private def box5620_11_gram86_right : Option (Grid 12) := box5620_11_gram86_rightRows.map Grid.ofRows
private theorem box5620_11_gram86_right_eq : splitChild? row5620Orientation.signs box5620_11_gram86_run0 0 0 7 9 (-162539828117555) true = box5620_11_gram86_right := by decide +kernel

private def box5620_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram86_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293))).map Grid.toRows)
private def box5620_11_gram87_run0 : Option (Grid 12) := box5620_11_gram87_run0Rows.map Grid.ofRows
private theorem box5620_11_gram87_run0_eq : (box5620_11_gram86_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293)) = box5620_11_gram87_run0 := by decide +kernel

private theorem box5620_11_gram87_run : box5620_11_gram86_left.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293) = box5620_11_gram87_run0 :=
  box5620_11_gram87_run0_eq

private def box5620_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram87_run0 0 0 1 9 (57013623548550) false).map Grid.toRows)
private def box5620_11_gram87_left : Option (Grid 12) := box5620_11_gram87_leftRows.map Grid.ofRows
private theorem box5620_11_gram87_left_eq : splitChild? row5620Orientation.signs box5620_11_gram87_run0 0 0 1 9 (57013623548550) false = box5620_11_gram87_left := by decide +kernel

private def box5620_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram87_run0 0 0 1 9 (57013623548550) true).map Grid.toRows)
private def box5620_11_gram87_right : Option (Grid 12) := box5620_11_gram87_rightRows.map Grid.ofRows
private theorem box5620_11_gram87_right_eq : splitChild? row5620Orientation.signs box5620_11_gram87_run0 0 0 1 9 (57013623548550) true = box5620_11_gram87_right := by decide +kernel

private def box5620_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram87_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321))).map Grid.toRows)
private def box5620_11_gram88_run0 : Option (Grid 12) := box5620_11_gram88_run0Rows.map Grid.ofRows
private theorem box5620_11_gram88_run0_eq : (box5620_11_gram87_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321)) = box5620_11_gram88_run0 := by decide +kernel

private theorem box5620_11_gram88_run : box5620_11_gram87_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321) = box5620_11_gram88_run0 :=
  box5620_11_gram88_run0_eq

def box5620_11_gram88 : Tree 12 := .close 7 0x9062903260323291923190319321
private theorem box5620_11_gram88_checked : box5620_11_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram88_run (by decide +kernel)

private def box5620_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram87_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_11_gram89_run0 : Option (Grid 12) := box5620_11_gram89_run0Rows.map Grid.ofRows
private theorem box5620_11_gram89_run0_eq : (box5620_11_gram87_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_11_gram89_run0 := by decide +kernel

private theorem box5620_11_gram89_run : box5620_11_gram87_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_11_gram89_run0 :=
  box5620_11_gram89_run0_eq

def box5620_11_gram89 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_11_gram89_checked : box5620_11_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram89_run (by decide +kernel)

def box5620_11_gram87 : Tree 12 := .split 7 0x8194918481629832913293218293 1 9 (57013623548550) box5620_11_gram88 box5620_11_gram89
private theorem box5620_11_gram87_checked : box5620_11_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram87_run box5620_11_gram87_left_eq box5620_11_gram87_right_eq box5620_11_gram88_checked box5620_11_gram89_checked

private def box5620_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram86_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293))).map Grid.toRows)
private def box5620_11_gram90_run0 : Option (Grid 12) := box5620_11_gram90_run0Rows.map Grid.ofRows
private theorem box5620_11_gram90_run0_eq : (box5620_11_gram86_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293)) = box5620_11_gram90_run0 := by decide +kernel

private theorem box5620_11_gram90_run : box5620_11_gram86_right.bind (run row5620Orientation.signs 7 0x8194918481629832913293218293) = box5620_11_gram90_run0 :=
  box5620_11_gram90_run0_eq

private def box5620_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram90_run0 0 0 1 9 (57013623548550) false).map Grid.toRows)
private def box5620_11_gram90_left : Option (Grid 12) := box5620_11_gram90_leftRows.map Grid.ofRows
private theorem box5620_11_gram90_left_eq : splitChild? row5620Orientation.signs box5620_11_gram90_run0 0 0 1 9 (57013623548550) false = box5620_11_gram90_left := by decide +kernel

private def box5620_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram90_run0 0 0 1 9 (57013623548550) true).map Grid.toRows)
private def box5620_11_gram90_right : Option (Grid 12) := box5620_11_gram90_rightRows.map Grid.ofRows
private theorem box5620_11_gram90_right_eq : splitChild? row5620Orientation.signs box5620_11_gram90_run0 0 0 1 9 (57013623548550) true = box5620_11_gram90_right := by decide +kernel

private def box5620_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram90_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321))).map Grid.toRows)
private def box5620_11_gram91_run0 : Option (Grid 12) := box5620_11_gram91_run0Rows.map Grid.ofRows
private theorem box5620_11_gram91_run0_eq : (box5620_11_gram90_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321)) = box5620_11_gram91_run0 := by decide +kernel

private theorem box5620_11_gram91_run : box5620_11_gram90_left.bind (run row5620Orientation.signs 7 0x9062903260323291923190319321) = box5620_11_gram91_run0 :=
  box5620_11_gram91_run0_eq

def box5620_11_gram91 : Tree 12 := .close 7 0x9062903260323291923190319321
private theorem box5620_11_gram91_checked : box5620_11_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram91_run (by decide +kernel)

private def box5620_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram90_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321))).map Grid.toRows)
private def box5620_11_gram92_run0 : Option (Grid 12) := box5620_11_gram92_run0Rows.map Grid.ofRows
private theorem box5620_11_gram92_run0_eq : (box5620_11_gram90_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321)) = box5620_11_gram92_run0 := by decide +kernel

private theorem box5620_11_gram92_run : box5620_11_gram90_right.bind (run row5620Orientation.signs 6 0x218681949832829198419321) = box5620_11_gram92_run0 :=
  box5620_11_gram92_run0_eq

def box5620_11_gram92 : Tree 12 := .close 6 0x218681949832829198419321
private theorem box5620_11_gram92_checked : box5620_11_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram92_run (by decide +kernel)

def box5620_11_gram90 : Tree 12 := .split 7 0x8194918481629832913293218293 1 9 (57013623548550) box5620_11_gram91 box5620_11_gram92
private theorem box5620_11_gram90_checked : box5620_11_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram90_run box5620_11_gram90_left_eq box5620_11_gram90_right_eq box5620_11_gram91_checked box5620_11_gram92_checked

def box5620_11_gram86 : Tree 12 := .split 5 0x32102130321021303296 7 9 (-162539828117555) box5620_11_gram87 box5620_11_gram90
theorem box5620_11_gram86_checked : box5620_11_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram86_run box5620_11_gram86_left_eq box5620_11_gram86_right_eq box5620_11_gram87_checked box5620_11_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
