module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

/-! # Gram checks for row 29675 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram0_left.bind (run row29675Orientation.signs 19 0xb7a6ba40b491b051731021b5b1857184b451502176a081b521b5b1856082b891928180418721))).map Grid.toRows)
private def box29675_7_gram1_run0 : Option (Grid 12) := box29675_7_gram1_run0Rows.map Grid.ofRows
private theorem box29675_7_gram1_run0_eq : (box29675_7_gram0_left.bind (run row29675Orientation.signs 19 0xb7a6ba40b491b051731021b5b1857184b451502176a081b521b5b1856082b891928180418721)) = box29675_7_gram1_run0 := by decide +kernel

private theorem box29675_7_gram1_run : box29675_7_gram0_left.bind (run row29675Orientation.signs 19 0xb7a6ba40b491b051731021b5b1857184b451502176a081b521b5b1856082b891928180418721) = box29675_7_gram1_run0 :=
  box29675_7_gram1_run0_eq

private def box29675_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram1_run0 0 0 0 8 (83625027065458) false).map Grid.toRows)
private def box29675_7_gram1_left : Option (Grid 12) := box29675_7_gram1_leftRows.map Grid.ofRows
private theorem box29675_7_gram1_left_eq : splitChild? row29675Orientation.signs box29675_7_gram1_run0 0 0 0 8 (83625027065458) false = box29675_7_gram1_left := by decide +kernel

private def box29675_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram1_run0 0 0 0 8 (83625027065458) true).map Grid.toRows)
private def box29675_7_gram1_right : Option (Grid 12) := box29675_7_gram1_rightRows.map Grid.ofRows
private theorem box29675_7_gram1_right_eq : splitChild? row29675Orientation.signs box29675_7_gram1_run0 0 0 0 8 (83625027065458) true = box29675_7_gram1_right := by decide +kernel

private def box29675_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram1_left.bind (run row29675Orientation.signs 29 0xb072b762b062b791b781b281b081b871b271b76176212170813061876087b7a67184618397826182708286728172807283717680874081308720))).map Grid.toRows)
private def box29675_7_gram2_run0 : Option (Grid 12) := box29675_7_gram2_run0Rows.map Grid.ofRows
private theorem box29675_7_gram2_run0_eq : (box29675_7_gram1_left.bind (run row29675Orientation.signs 29 0xb072b762b062b791b781b281b081b871b271b76176212170813061876087b7a67184618397826182708286728172807283717680874081308720)) = box29675_7_gram2_run0 := by decide +kernel

private theorem box29675_7_gram2_run : box29675_7_gram1_left.bind (run row29675Orientation.signs 29 0xb072b762b062b791b781b281b081b871b271b76176212170813061876087b7a67184618397826182708286728172807283717680874081308720) = box29675_7_gram2_run0 :=
  box29675_7_gram2_run0_eq

def box29675_7_gram2 : Tree 12 := .close 29 0xb072b762b062b791b781b281b081b871b271b76176212170813061876087b7a67184618397826182708286728172807283717680874081308720
private theorem box29675_7_gram2_checked : box29675_7_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram2_run (by decide +kernel)

private def box29675_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram1_right.bind (run row29675Orientation.signs 12 0xb0a4b071b451a4b0b7a0b4a0ba40b4815481b081b8518130))).map Grid.toRows)
private def box29675_7_gram3_run0 : Option (Grid 12) := box29675_7_gram3_run0Rows.map Grid.ofRows
private theorem box29675_7_gram3_run0_eq : (box29675_7_gram1_right.bind (run row29675Orientation.signs 12 0xb0a4b071b451a4b0b7a0b4a0ba40b4815481b081b8518130)) = box29675_7_gram3_run0 := by decide +kernel

private theorem box29675_7_gram3_run : box29675_7_gram1_right.bind (run row29675Orientation.signs 12 0xb0a4b071b451a4b0b7a0b4a0ba40b4815481b081b8518130) = box29675_7_gram3_run0 :=
  box29675_7_gram3_run0_eq

def box29675_7_gram3 : Tree 12 := .close 12 0xb0a4b071b451a4b0b7a0b4a0ba40b4815481b081b8518130
private theorem box29675_7_gram3_checked : box29675_7_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram3_run (by decide +kernel)

def box29675_7_gram1 : Tree 12 := .split 19 0xb7a6ba40b491b051731021b5b1857184b451502176a081b521b5b1856082b891928180418721 0 8 (83625027065458) box29675_7_gram2 box29675_7_gram3
theorem box29675_7_gram1_checked : box29675_7_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram1_run box29675_7_gram1_left_eq box29675_7_gram1_right_eq box29675_7_gram2_checked box29675_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
