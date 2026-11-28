module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06.Bounds

/-! # Gram checks for row 29675 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram0_left.bind (run row29675Orientation.signs 14 0xba40b451b05150217310321021b5b185718481b56082b89180418721))).map Grid.toRows)
private def box29675_6_gram1_run0 : Option (Grid 12) := box29675_6_gram1_run0Rows.map Grid.ofRows
private theorem box29675_6_gram1_run0_eq : (box29675_6_gram0_left.bind (run row29675Orientation.signs 14 0xba40b451b05150217310321021b5b185718481b56082b89180418721)) = box29675_6_gram1_run0 := by decide +kernel

private theorem box29675_6_gram1_run : box29675_6_gram0_left.bind (run row29675Orientation.signs 14 0xba40b451b05150217310321021b5b185718481b56082b89180418721) = box29675_6_gram1_run0 :=
  box29675_6_gram1_run0_eq

private def box29675_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram1_run0 0 0 0 8 (83778618482627) false).map Grid.toRows)
private def box29675_6_gram1_left : Option (Grid 12) := box29675_6_gram1_leftRows.map Grid.ofRows
private theorem box29675_6_gram1_left_eq : splitChild? row29675Orientation.signs box29675_6_gram1_run0 0 0 0 8 (83778618482627) false = box29675_6_gram1_left := by decide +kernel

private def box29675_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_6_gram1_run0 0 0 0 8 (83778618482627) true).map Grid.toRows)
private def box29675_6_gram1_right : Option (Grid 12) := box29675_6_gram1_rightRows.map Grid.ofRows
private theorem box29675_6_gram1_right_eq : splitChild? row29675Orientation.signs box29675_6_gram1_run0 0 0 0 8 (83778618482627) true = box29675_6_gram1_right := by decide +kernel

private def box29675_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram1_left.bind (run row29675Orientation.signs 21 0xb172b762b781b271b761b261b8517621217021306187b7a6718461836182708283717680328087408720))).map Grid.toRows)
private def box29675_6_gram2_run0 : Option (Grid 12) := box29675_6_gram2_run0Rows.map Grid.ofRows
private theorem box29675_6_gram2_run0_eq : (box29675_6_gram1_left.bind (run row29675Orientation.signs 21 0xb172b762b781b271b761b261b8517621217021306187b7a6718461836182708283717680328087408720)) = box29675_6_gram2_run0 := by decide +kernel

private theorem box29675_6_gram2_run : box29675_6_gram1_left.bind (run row29675Orientation.signs 21 0xb172b762b781b271b761b261b8517621217021306187b7a6718461836182708283717680328087408720) = box29675_6_gram2_run0 :=
  box29675_6_gram2_run0_eq

def box29675_6_gram2 : Tree 12 := .close 21 0xb172b762b781b271b761b261b8517621217021306187b7a6718461836182708283717680328087408720
private theorem box29675_6_gram2_checked : box29675_6_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_6_gram2_run (by decide +kernel)

private def box29675_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_6_gram1_right.bind (run row29675Orientation.signs 17 0xb0a4b054b0525481b0815081b451b8415041b4a08130b4855481b081803181308310))).map Grid.toRows)
private def box29675_6_gram3_run0 : Option (Grid 12) := box29675_6_gram3_run0Rows.map Grid.ofRows
private theorem box29675_6_gram3_run0_eq : (box29675_6_gram1_right.bind (run row29675Orientation.signs 17 0xb0a4b054b0525481b0815081b451b8415041b4a08130b4855481b081803181308310)) = box29675_6_gram3_run0 := by decide +kernel

private theorem box29675_6_gram3_run : box29675_6_gram1_right.bind (run row29675Orientation.signs 17 0xb0a4b054b0525481b0815081b451b8415041b4a08130b4855481b081803181308310) = box29675_6_gram3_run0 :=
  box29675_6_gram3_run0_eq

def box29675_6_gram3 : Tree 12 := .close 17 0xb0a4b054b0525481b0815081b451b8415041b4a08130b4855481b081803181308310
private theorem box29675_6_gram3_checked : box29675_6_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box29675_6_gram3_run (by decide +kernel)

def box29675_6_gram1 : Tree 12 := .split 14 0xba40b451b05150217310321021b5b185718481b56082b89180418721 0 8 (83778618482627) box29675_6_gram2 box29675_6_gram3
theorem box29675_6_gram1_checked : box29675_6_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_6_gram1_run box29675_6_gram1_left_eq box29675_6_gram1_right_eq box29675_6_gram2_checked box29675_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
