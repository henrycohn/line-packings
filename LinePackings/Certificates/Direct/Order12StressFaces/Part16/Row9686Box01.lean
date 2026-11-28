module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box9686_1_start : Option (Grid 12) := box9686_1_startRows.map Grid.ofRows
private theorem box9686_1_start_eq : (some (angleStart row9686Pattern row9686Cuts (205265626766245, 206743370393976))) = box9686_1_start := by decide +kernel

private def box9686_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_start.bind (run row9686Orientation.signs 3 0x708374a687b3))).map Grid.toRows)
private def box9686_1_gram0_run0 : Option (Grid 12) := box9686_1_gram0_run0Rows.map Grid.ofRows
private theorem box9686_1_gram0_run0_eq : (box9686_1_start.bind (run row9686Orientation.signs 3 0x708374a687b3)) = box9686_1_gram0_run0 := by decide +kernel

private theorem box9686_1_gram0_run : box9686_1_start.bind (run row9686Orientation.signs 3 0x708374a687b3) = box9686_1_gram0_run0 :=
  box9686_1_gram0_run0_eq

private def box9686_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_1_gram0_run0 0 0 3 4 (101522644348593) false).map Grid.toRows)
private def box9686_1_gram0_left : Option (Grid 12) := box9686_1_gram0_leftRows.map Grid.ofRows
private theorem box9686_1_gram0_left_eq : splitChild? row9686Orientation.signs box9686_1_gram0_run0 0 0 3 4 (101522644348593) false = box9686_1_gram0_left := by decide +kernel

private def box9686_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_1_gram0_run0 0 0 3 4 (101522644348593) true).map Grid.toRows)
private def box9686_1_gram0_right : Option (Grid 12) := box9686_1_gram0_rightRows.map Grid.ofRows
private theorem box9686_1_gram0_right_eq : splitChild? row9686Orientation.signs box9686_1_gram0_run0 0 0 3 4 (101522644348593) true = box9686_1_gram0_right := by decide +kernel

private def box9686_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram0_left.bind (run row9686Orientation.signs 14 0x32404031438074a9a497824140314380213074a94031438040313210))).map Grid.toRows)
private def box9686_1_gram1_run0 : Option (Grid 12) := box9686_1_gram1_run0Rows.map Grid.ofRows
private theorem box9686_1_gram1_run0_eq : (box9686_1_gram0_left.bind (run row9686Orientation.signs 14 0x32404031438074a9a497824140314380213074a94031438040313210)) = box9686_1_gram1_run0 := by decide +kernel

private theorem box9686_1_gram1_run : box9686_1_gram0_left.bind (run row9686Orientation.signs 14 0x32404031438074a9a497824140314380213074a94031438040313210) = box9686_1_gram1_run0 :=
  box9686_1_gram1_run0_eq

private def box9686_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_1_gram1_run0 0 0 4 7 (-90458763266814) false).map Grid.toRows)
private def box9686_1_gram1_left : Option (Grid 12) := box9686_1_gram1_leftRows.map Grid.ofRows
private theorem box9686_1_gram1_left_eq : splitChild? row9686Orientation.signs box9686_1_gram1_run0 0 0 4 7 (-90458763266814) false = box9686_1_gram1_left := by decide +kernel

private def box9686_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_1_gram1_run0 0 0 4 7 (-90458763266814) true).map Grid.toRows)
private def box9686_1_gram1_right : Option (Grid 12) := box9686_1_gram1_rightRows.map Grid.ofRows
private theorem box9686_1_gram1_right_eq : splitChild? row9686Orientation.signs box9686_1_gram1_run0 0 0 4 7 (-90458763266814) true = box9686_1_gram1_right := by decide +kernel

private def box9686_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram1_left.bind (run row9686Orientation.signs 32 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031324075ba74a943a7a697a497b476a073a043a34274a9a497a2b5ba759674b274ba647293924375ba74a9a697a497b476927672a49674726474a9a49774a9a497))).map Grid.toRows)
private def box9686_1_gram2_run0 : Option (Grid 12) := box9686_1_gram2_run0Rows.map Grid.ofRows
private theorem box9686_1_gram2_run0_eq : (box9686_1_gram1_left.bind (run row9686Orientation.signs 32 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031324075ba74a943a7a697a497b476a073a043a34274a9a497a2b5ba759674b274ba647293924375ba74a9a697a497b476927672a49674726474a9a49774a9a497)) = box9686_1_gram2_run0 := by decide +kernel

private def box9686_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram2_run0.bind (run row9686Orientation.signs 24 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031))).map Grid.toRows)
private def box9686_1_gram2_run32 : Option (Grid 12) := box9686_1_gram2_run32Rows.map Grid.ofRows
private theorem box9686_1_gram2_run32_eq : (box9686_1_gram2_run0.bind (run row9686Orientation.signs 24 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031)) = box9686_1_gram2_run32 := by decide +kernel

private theorem box9686_1_gram2_run : box9686_1_gram1_left.bind (run row9686Orientation.signs 56 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031324075ba74a943a7a697a497b476a073a043a34274a9a497a2b5ba759674b274ba647293924375ba74a9a697a497b476927672a49674726474a9a49774a9a497) = box9686_1_gram2_run32 :=
  run_from_eq row9686Orientation.signs 32 24 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031324075ba74a943a7a697a497b476a073a043a34274a9a497a2b5ba759674b274ba647293924375ba74a9a697a497b476927672a49674726474a9a49774a9a497 box9686_1_gram2_run0_eq (box9686_1_gram2_run32_eq)

def box9686_1_gram2 : Tree 12 := .close 56 0x82b6b2a5b274ba64726472939243b4a28642a2408240324043a7a2b5ba758674b274ba64829372939243a043a0424031324075ba74a943a7a697a497b476a073a043a34274a9a497a2b5ba759674b274ba647293924375ba74a9a697a497b476927672a49674726474a9a49774a9a497
private theorem box9686_1_gram2_checked : box9686_1_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_1_gram2_run (by decide +kernel)

private def box9686_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram1_right.bind (run row9686Orientation.signs 32 0x84b0b480b420b084b062403143a760a4b284a074a073a3427042703240318240324043a782b6a2b58642a34240313240b29843a782b68642a3428240a2b5b274ba64b9648293729392437243a697b476a476927696747264))).map Grid.toRows)
private def box9686_1_gram3_run0 : Option (Grid 12) := box9686_1_gram3_run0Rows.map Grid.ofRows
private theorem box9686_1_gram3_run0_eq : (box9686_1_gram1_right.bind (run row9686Orientation.signs 32 0x84b0b480b420b084b062403143a760a4b284a074a073a3427042703240318240324043a782b6a2b58642a34240313240b29843a782b68642a3428240a2b5b274ba64b9648293729392437243a697b476a476927696747264)) = box9686_1_gram3_run0 := by decide +kernel

private def box9686_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram3_run0.bind (run row9686Orientation.signs 12 0x84b0b480b420b084b062403143a760a4b284a074a073a342))).map Grid.toRows)
private def box9686_1_gram3_run32 : Option (Grid 12) := box9686_1_gram3_run32Rows.map Grid.ofRows
private theorem box9686_1_gram3_run32_eq : (box9686_1_gram3_run0.bind (run row9686Orientation.signs 12 0x84b0b480b420b084b062403143a760a4b284a074a073a342)) = box9686_1_gram3_run32 := by decide +kernel

private theorem box9686_1_gram3_run : box9686_1_gram1_right.bind (run row9686Orientation.signs 44 0x84b0b480b420b084b062403143a760a4b284a074a073a3427042703240318240324043a782b6a2b58642a34240313240b29843a782b68642a3428240a2b5b274ba64b9648293729392437243a697b476a476927696747264) = box9686_1_gram3_run32 :=
  run_from_eq row9686Orientation.signs 32 12 0x84b0b480b420b084b062403143a760a4b284a074a073a3427042703240318240324043a782b6a2b58642a34240313240b29843a782b68642a3428240a2b5b274ba64b9648293729392437243a697b476a476927696747264 box9686_1_gram3_run0_eq (box9686_1_gram3_run32_eq)

def box9686_1_gram3 : Tree 12 := .close 44 0x84b0b480b420b084b062403143a760a4b284a074a073a3427042703240318240324043a782b6a2b58642a34240313240b29843a782b68642a3428240a2b5b274ba64b9648293729392437243a697b476a476927696747264
private theorem box9686_1_gram3_checked : box9686_1_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_1_gram3_run (by decide +kernel)

def box9686_1_gram1 : Tree 12 := .split 14 0x32404031438074a9a497824140314380213074a94031438040313210 4 7 (-90458763266814) box9686_1_gram2 box9686_1_gram3
private theorem box9686_1_gram1_checked : box9686_1_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_1_gram1_run box9686_1_gram1_left_eq box9686_1_gram1_right_eq box9686_1_gram2_checked box9686_1_gram3_checked

private def box9686_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_1_gram0_right.bind (run row9686Orientation.signs 1 0x3041))).map Grid.toRows)
private def box9686_1_gram4_run0 : Option (Grid 12) := box9686_1_gram4_run0Rows.map Grid.ofRows
private theorem box9686_1_gram4_run0_eq : (box9686_1_gram0_right.bind (run row9686Orientation.signs 1 0x3041)) = box9686_1_gram4_run0 := by decide +kernel

private theorem box9686_1_gram4_run : box9686_1_gram0_right.bind (run row9686Orientation.signs 1 0x3041) = box9686_1_gram4_run0 :=
  box9686_1_gram4_run0_eq

def box9686_1_gram4 : Tree 12 := .close 1 0x3041
private theorem box9686_1_gram4_checked : box9686_1_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_1_gram4_run (by decide +kernel)

def box9686_1_gram0 : Tree 12 := .split 3 0x708374a687b3 3 4 (101522644348593) box9686_1_gram1 box9686_1_gram4
private theorem box9686_1_gram0_checked : box9686_1_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_1_start = true :=
  Tree.checkToFrom_split_eq box9686_1_gram0_run box9686_1_gram0_left_eq box9686_1_gram0_right_eq box9686_1_gram1_checked box9686_1_gram4_checked

def box9686_1 : CoherenceTree 12 := .box box9686_1_gram0

theorem box9686_1_checked : box9686_1.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box9686_1_gram0)
    box9686_1_start_eq box9686_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
