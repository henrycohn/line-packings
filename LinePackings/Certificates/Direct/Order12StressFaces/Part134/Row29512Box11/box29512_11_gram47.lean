module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_11_gram47_run : box29512_11_gram46_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram46_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram46_left

private def box29512_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram46_left 0 0 4 8 (-71177256309251) false).map Grid.toRows)
private def box29512_11_gram47_left : Option (Grid 12) := box29512_11_gram47_leftRows.map Grid.ofRows
private theorem box29512_11_gram47_left_eq : splitChild? row29512Orientation.signs box29512_11_gram46_left 0 0 4 8 (-71177256309251) false = box29512_11_gram47_left := by decide +kernel

private def box29512_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram46_left 0 0 4 8 (-71177256309251) true).map Grid.toRows)
private def box29512_11_gram47_right : Option (Grid 12) := box29512_11_gram47_rightRows.map Grid.ofRows
private theorem box29512_11_gram47_right_eq : splitChild? row29512Orientation.signs box29512_11_gram46_left 0 0 4 8 (-71177256309251) true = box29512_11_gram47_right := by decide +kernel

private def box29512_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram47_left.bind (run row29512Orientation.signs 3 0x81a483408140))).map Grid.toRows)
private def box29512_11_gram48_run0 : Option (Grid 12) := box29512_11_gram48_run0Rows.map Grid.ofRows
private theorem box29512_11_gram48_run0_eq : (box29512_11_gram47_left.bind (run row29512Orientation.signs 3 0x81a483408140)) = box29512_11_gram48_run0 := by decide +kernel

private theorem box29512_11_gram48_run : box29512_11_gram47_left.bind (run row29512Orientation.signs 3 0x81a483408140) = box29512_11_gram48_run0 :=
  box29512_11_gram48_run0_eq

private def box29512_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram48_run0 0 0 0 8 (74273345197498) false).map Grid.toRows)
private def box29512_11_gram48_left : Option (Grid 12) := box29512_11_gram48_leftRows.map Grid.ofRows
private theorem box29512_11_gram48_left_eq : splitChild? row29512Orientation.signs box29512_11_gram48_run0 0 0 0 8 (74273345197498) false = box29512_11_gram48_left := by decide +kernel

private def box29512_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram48_run0 0 0 0 8 (74273345197498) true).map Grid.toRows)
private def box29512_11_gram48_right : Option (Grid 12) := box29512_11_gram48_rightRows.map Grid.ofRows
private theorem box29512_11_gram48_right_eq : splitChild? row29512Orientation.signs box29512_11_gram48_run0 0 0 0 8 (74273345197498) true = box29512_11_gram48_right := by decide +kernel

private def box29512_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram48_left.bind (run row29512Orientation.signs 5 0x87318740814081308310))).map Grid.toRows)
private def box29512_11_gram49_run0 : Option (Grid 12) := box29512_11_gram49_run0Rows.map Grid.ofRows
private theorem box29512_11_gram49_run0_eq : (box29512_11_gram48_left.bind (run row29512Orientation.signs 5 0x87318740814081308310)) = box29512_11_gram49_run0 := by decide +kernel

private theorem box29512_11_gram49_run : box29512_11_gram48_left.bind (run row29512Orientation.signs 5 0x87318740814081308310) = box29512_11_gram49_run0 :=
  box29512_11_gram49_run0_eq

def box29512_11_gram49 : Tree 12 := .close 5 0x87318740814081308310
private theorem box29512_11_gram49_checked : box29512_11_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram49_run (by decide +kernel)

private def box29512_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram48_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720))).map Grid.toRows)
private def box29512_11_gram50_run0 : Option (Grid 12) := box29512_11_gram50_run0Rows.map Grid.ofRows
private theorem box29512_11_gram50_run0_eq : (box29512_11_gram48_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720)) = box29512_11_gram50_run0 := by decide +kernel

private theorem box29512_11_gram50_run : box29512_11_gram48_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720) = box29512_11_gram50_run0 :=
  box29512_11_gram50_run0_eq

private def box29512_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram50_run0 0 0 4 8 (-94017899261327) false).map Grid.toRows)
private def box29512_11_gram50_left : Option (Grid 12) := box29512_11_gram50_leftRows.map Grid.ofRows
private theorem box29512_11_gram50_left_eq : splitChild? row29512Orientation.signs box29512_11_gram50_run0 0 0 4 8 (-94017899261327) false = box29512_11_gram50_left := by decide +kernel

private def box29512_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram50_run0 0 0 4 8 (-94017899261327) true).map Grid.toRows)
private def box29512_11_gram50_right : Option (Grid 12) := box29512_11_gram50_rightRows.map Grid.ofRows
private theorem box29512_11_gram50_right_eq : splitChild? row29512Orientation.signs box29512_11_gram50_run0 0 0 4 8 (-94017899261327) true = box29512_11_gram50_right := by decide +kernel

private def box29512_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram50_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084))).map Grid.toRows)
private def box29512_11_gram51_run0 : Option (Grid 12) := box29512_11_gram51_run0Rows.map Grid.ofRows
private theorem box29512_11_gram51_run0_eq : (box29512_11_gram50_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084)) = box29512_11_gram51_run0 := by decide +kernel

private theorem box29512_11_gram51_run : box29512_11_gram50_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084) = box29512_11_gram51_run0 :=
  box29512_11_gram51_run0_eq

def box29512_11_gram51 : Tree 12 := .close 4 0x40a8a09880a4a084
private theorem box29512_11_gram51_checked : box29512_11_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram51_run (by decide +kernel)

private def box29512_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram50_right.bind (run row29512Orientation.signs 5 0x83718341847087408140))).map Grid.toRows)
private def box29512_11_gram52_run0 : Option (Grid 12) := box29512_11_gram52_run0Rows.map Grid.ofRows
private theorem box29512_11_gram52_run0_eq : (box29512_11_gram50_right.bind (run row29512Orientation.signs 5 0x83718341847087408140)) = box29512_11_gram52_run0 := by decide +kernel

private theorem box29512_11_gram52_run : box29512_11_gram50_right.bind (run row29512Orientation.signs 5 0x83718341847087408140) = box29512_11_gram52_run0 :=
  box29512_11_gram52_run0_eq

def box29512_11_gram52 : Tree 12 := .close 5 0x83718341847087408140
private theorem box29512_11_gram52_checked : box29512_11_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram52_run (by decide +kernel)

def box29512_11_gram50 : Tree 12 := .split 7 0xa098904394739781814081308720 4 8 (-94017899261327) box29512_11_gram51 box29512_11_gram52
private theorem box29512_11_gram50_checked : box29512_11_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram50_run box29512_11_gram50_left_eq box29512_11_gram50_right_eq box29512_11_gram51_checked box29512_11_gram52_checked

def box29512_11_gram48 : Tree 12 := .split 3 0x81a483408140 0 8 (74273345197498) box29512_11_gram49 box29512_11_gram50
private theorem box29512_11_gram48_checked : box29512_11_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram48_run box29512_11_gram48_left_eq box29512_11_gram48_right_eq box29512_11_gram49_checked box29512_11_gram50_checked

private def box29512_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram47_right.bind (run row29512Orientation.signs 26 0x865485a38371854187a054a0a780648064b7b4876084a374a074a082867287428140813076b864a84287a784a284817483708740))).map Grid.toRows)
private def box29512_11_gram53_run0 : Option (Grid 12) := box29512_11_gram53_run0Rows.map Grid.ofRows
private theorem box29512_11_gram53_run0_eq : (box29512_11_gram47_right.bind (run row29512Orientation.signs 26 0x865485a38371854187a054a0a780648064b7b4876084a374a074a082867287428140813076b864a84287a784a284817483708740)) = box29512_11_gram53_run0 := by decide +kernel

private theorem box29512_11_gram53_run : box29512_11_gram47_right.bind (run row29512Orientation.signs 26 0x865485a38371854187a054a0a780648064b7b4876084a374a074a082867287428140813076b864a84287a784a284817483708740) = box29512_11_gram53_run0 :=
  box29512_11_gram53_run0_eq

def box29512_11_gram53 : Tree 12 := .close 26 0x865485a38371854187a054a0a780648064b7b4876084a374a074a082867287428140813076b864a84287a784a284817483708740
private theorem box29512_11_gram53_checked : box29512_11_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram53_run (by decide +kernel)

def box29512_11_gram47 : Tree 12 := .split 0 0x0 4 8 (-71177256309251) box29512_11_gram48 box29512_11_gram53
theorem box29512_11_gram47_checked : box29512_11_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram47_run box29512_11_gram47_left_eq box29512_11_gram47_right_eq box29512_11_gram48_checked box29512_11_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
