module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram780_left.bind (run row27686Orientation.signs 9 0x213032102130321082a7217375a132718731))).map Grid.toRows)
private def box27686_2_gram781_run0 : Option (Grid 12) := box27686_2_gram781_run0Rows.map Grid.ofRows
private theorem box27686_2_gram781_run0_eq : (box27686_2_gram780_left.bind (run row27686Orientation.signs 9 0x213032102130321082a7217375a132718731)) = box27686_2_gram781_run0 := by decide +kernel

private theorem box27686_2_gram781_run : box27686_2_gram780_left.bind (run row27686Orientation.signs 9 0x213032102130321082a7217375a132718731) = box27686_2_gram781_run0 :=
  box27686_2_gram781_run0_eq

private def box27686_2_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram781_run0 0 0 3 7 (131560554921533) false).map Grid.toRows)
private def box27686_2_gram781_left : Option (Grid 12) := box27686_2_gram781_leftRows.map Grid.ofRows
private theorem box27686_2_gram781_left_eq : splitChild? row27686Orientation.signs box27686_2_gram781_run0 0 0 3 7 (131560554921533) false = box27686_2_gram781_left := by decide +kernel

private def box27686_2_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram781_run0 0 0 3 7 (131560554921533) true).map Grid.toRows)
private def box27686_2_gram781_right : Option (Grid 12) := box27686_2_gram781_rightRows.map Grid.ofRows
private theorem box27686_2_gram781_right_eq : splitChild? row27686Orientation.signs box27686_2_gram781_run0 0 0 3 7 (131560554921533) true = box27686_2_gram781_right := by decide +kernel

private def box27686_2_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram781_left.bind (run row27686Orientation.signs 3 0xa27382737031))).map Grid.toRows)
private def box27686_2_gram782_run0 : Option (Grid 12) := box27686_2_gram782_run0Rows.map Grid.ofRows
private theorem box27686_2_gram782_run0_eq : (box27686_2_gram781_left.bind (run row27686Orientation.signs 3 0xa27382737031)) = box27686_2_gram782_run0 := by decide +kernel

private theorem box27686_2_gram782_run : box27686_2_gram781_left.bind (run row27686Orientation.signs 3 0xa27382737031) = box27686_2_gram782_run0 :=
  box27686_2_gram782_run0_eq

private def box27686_2_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram782_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram782_left : Option (Grid 12) := box27686_2_gram782_leftRows.map Grid.ofRows
private theorem box27686_2_gram782_left_eq : splitChild? row27686Orientation.signs box27686_2_gram782_run0 0 0 1 10 (85803722768117) false = box27686_2_gram782_left := by decide +kernel

private def box27686_2_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram782_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram782_right : Option (Grid 12) := box27686_2_gram782_rightRows.map Grid.ofRows
private theorem box27686_2_gram782_right_eq : splitChild? row27686Orientation.signs box27686_2_gram782_run0 0 0 1 10 (85803722768117) true = box27686_2_gram782_right := by decide +kernel

private def box27686_2_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram782_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_2_gram783_run0 : Option (Grid 12) := box27686_2_gram783_run0Rows.map Grid.ofRows
private theorem box27686_2_gram783_run0_eq : (box27686_2_gram782_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_2_gram783_run0 := by decide +kernel

private theorem box27686_2_gram783_run : box27686_2_gram782_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_2_gram783_run0 :=
  box27686_2_gram783_run0_eq

def box27686_2_gram783 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_2_gram783_checked : box27686_2_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram783_run (by decide +kernel)

private def box27686_2_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram782_right.bind (run row27686Orientation.signs 11 0x817481738490983084a7807387a187a282a1a471a271))).map Grid.toRows)
private def box27686_2_gram784_run0 : Option (Grid 12) := box27686_2_gram784_run0Rows.map Grid.ofRows
private theorem box27686_2_gram784_run0_eq : (box27686_2_gram782_right.bind (run row27686Orientation.signs 11 0x817481738490983084a7807387a187a282a1a471a271)) = box27686_2_gram784_run0 := by decide +kernel

private theorem box27686_2_gram784_run : box27686_2_gram782_right.bind (run row27686Orientation.signs 11 0x817481738490983084a7807387a187a282a1a471a271) = box27686_2_gram784_run0 :=
  box27686_2_gram784_run0_eq

def box27686_2_gram784 : Tree 12 := .close 11 0x817481738490983084a7807387a187a282a1a471a271
private theorem box27686_2_gram784_checked : box27686_2_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram782_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram784_run (by decide +kernel)

def box27686_2_gram782 : Tree 12 := .split 3 0xa27382737031 1 10 (85803722768117) box27686_2_gram783 box27686_2_gram784
private theorem box27686_2_gram782_checked : box27686_2_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram781_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram782_run box27686_2_gram782_left_eq box27686_2_gram782_right_eq box27686_2_gram783_checked box27686_2_gram784_checked

private def box27686_2_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram781_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531))).map Grid.toRows)
private def box27686_2_gram785_run0 : Option (Grid 12) := box27686_2_gram785_run0Rows.map Grid.ofRows
private theorem box27686_2_gram785_run0_eq : (box27686_2_gram781_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531)) = box27686_2_gram785_run0 := by decide +kernel

private theorem box27686_2_gram785_run : box27686_2_gram781_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531) = box27686_2_gram785_run0 :=
  box27686_2_gram785_run0_eq

def box27686_2_gram785 : Tree 12 := .close 6 0x81a787a5857387a187317531
private theorem box27686_2_gram785_checked : box27686_2_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram785_run (by decide +kernel)

def box27686_2_gram781 : Tree 12 := .split 9 0x213032102130321082a7217375a132718731 3 7 (131560554921533) box27686_2_gram782 box27686_2_gram785
theorem box27686_2_gram781_checked : box27686_2_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram781_run box27686_2_gram781_left_eq box27686_2_gram781_right_eq box27686_2_gram782_checked box27686_2_gram785_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
