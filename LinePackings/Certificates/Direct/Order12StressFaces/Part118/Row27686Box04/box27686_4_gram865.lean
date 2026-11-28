module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram864_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731))).map Grid.toRows)
private def box27686_4_gram865_run0 : Option (Grid 12) := box27686_4_gram865_run0Rows.map Grid.ofRows
private theorem box27686_4_gram865_run0_eq : (box27686_4_gram864_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731)) = box27686_4_gram865_run0 := by decide +kernel

private theorem box27686_4_gram865_run : box27686_4_gram864_left.bind (run row27686Orientation.signs 7 0x21303210213082a775a132718731) = box27686_4_gram865_run0 :=
  box27686_4_gram865_run0_eq

private def box27686_4_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram865_run0 0 0 3 7 (132090466355364) false).map Grid.toRows)
private def box27686_4_gram865_left : Option (Grid 12) := box27686_4_gram865_leftRows.map Grid.ofRows
private theorem box27686_4_gram865_left_eq : splitChild? row27686Orientation.signs box27686_4_gram865_run0 0 0 3 7 (132090466355364) false = box27686_4_gram865_left := by decide +kernel

private def box27686_4_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram865_run0 0 0 3 7 (132090466355364) true).map Grid.toRows)
private def box27686_4_gram865_right : Option (Grid 12) := box27686_4_gram865_rightRows.map Grid.ofRows
private theorem box27686_4_gram865_right_eq : splitChild? row27686Orientation.signs box27686_4_gram865_run0 0 0 3 7 (132090466355364) true = box27686_4_gram865_right := by decide +kernel

private def box27686_4_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram865_left.bind (run row27686Orientation.signs 3 0xa27382737031))).map Grid.toRows)
private def box27686_4_gram866_run0 : Option (Grid 12) := box27686_4_gram866_run0Rows.map Grid.ofRows
private theorem box27686_4_gram866_run0_eq : (box27686_4_gram865_left.bind (run row27686Orientation.signs 3 0xa27382737031)) = box27686_4_gram866_run0 := by decide +kernel

private theorem box27686_4_gram866_run : box27686_4_gram865_left.bind (run row27686Orientation.signs 3 0xa27382737031) = box27686_4_gram866_run0 :=
  box27686_4_gram866_run0_eq

private def box27686_4_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram866_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram866_left : Option (Grid 12) := box27686_4_gram866_leftRows.map Grid.ofRows
private theorem box27686_4_gram866_left_eq : splitChild? row27686Orientation.signs box27686_4_gram866_run0 0 0 1 10 (86612758542120) false = box27686_4_gram866_left := by decide +kernel

private def box27686_4_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram866_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram866_right : Option (Grid 12) := box27686_4_gram866_rightRows.map Grid.ofRows
private theorem box27686_4_gram866_right_eq : splitChild? row27686Orientation.signs box27686_4_gram866_run0 0 0 1 10 (86612758542120) true = box27686_4_gram866_right := by decide +kernel

private def box27686_4_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram866_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_4_gram867_run0 : Option (Grid 12) := box27686_4_gram867_run0Rows.map Grid.ofRows
private theorem box27686_4_gram867_run0_eq : (box27686_4_gram866_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_4_gram867_run0 := by decide +kernel

private theorem box27686_4_gram867_run : box27686_4_gram866_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_4_gram867_run0 :=
  box27686_4_gram867_run0_eq

def box27686_4_gram867 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_4_gram867_checked : box27686_4_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram867_run (by decide +kernel)

private def box27686_4_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram866_right.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a78173807387a187a282a1a471a271))).map Grid.toRows)
private def box27686_4_gram868_run0 : Option (Grid 12) := box27686_4_gram868_run0Rows.map Grid.ofRows
private theorem box27686_4_gram868_run0_eq : (box27686_4_gram866_right.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a78173807387a187a282a1a471a271)) = box27686_4_gram868_run0 := by decide +kernel

private theorem box27686_4_gram868_run : box27686_4_gram866_right.bind (run row27686Orientation.signs 13 0x8174817387a18490983084a78173807387a187a282a1a471a271) = box27686_4_gram868_run0 :=
  box27686_4_gram868_run0_eq

def box27686_4_gram868 : Tree 12 := .close 13 0x8174817387a18490983084a78173807387a187a282a1a471a271
private theorem box27686_4_gram868_checked : box27686_4_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram868_run (by decide +kernel)

def box27686_4_gram866 : Tree 12 := .split 3 0xa27382737031 1 10 (86612758542120) box27686_4_gram867 box27686_4_gram868
private theorem box27686_4_gram866_checked : box27686_4_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram865_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram866_run box27686_4_gram866_left_eq box27686_4_gram866_right_eq box27686_4_gram867_checked box27686_4_gram868_checked

private def box27686_4_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram865_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531))).map Grid.toRows)
private def box27686_4_gram869_run0 : Option (Grid 12) := box27686_4_gram869_run0Rows.map Grid.ofRows
private theorem box27686_4_gram869_run0_eq : (box27686_4_gram865_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531)) = box27686_4_gram869_run0 := by decide +kernel

private theorem box27686_4_gram869_run : box27686_4_gram865_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531) = box27686_4_gram869_run0 :=
  box27686_4_gram869_run0_eq

def box27686_4_gram869 : Tree 12 := .close 6 0x81a787a5857387a187317531
private theorem box27686_4_gram869_checked : box27686_4_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram865_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram869_run (by decide +kernel)

def box27686_4_gram865 : Tree 12 := .split 7 0x21303210213082a775a132718731 3 7 (132090466355364) box27686_4_gram866 box27686_4_gram869
theorem box27686_4_gram865_checked : box27686_4_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram865_run box27686_4_gram865_left_eq box27686_4_gram865_right_eq box27686_4_gram866_checked box27686_4_gram869_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
