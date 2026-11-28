module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box9686_6_start : Option (Grid 12) := box9686_6_startRows.map Grid.ofRows
private theorem box9686_6_start_eq : (some (angleStart row9686Pattern row9686Cuts (209329421742506, 209698857649439))) = box9686_6_start := by decide +kernel

private def box9686_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_start.bind (run row9686Orientation.signs 14 0x4031431074a94031438040314380431040314380431074a640212140))).map Grid.toRows)
private def box9686_6_gram0_run0 : Option (Grid 12) := box9686_6_gram0_run0Rows.map Grid.ofRows
private theorem box9686_6_gram0_run0_eq : (box9686_6_start.bind (run row9686Orientation.signs 14 0x4031431074a94031438040314380431040314380431074a640212140)) = box9686_6_gram0_run0 := by decide +kernel

private theorem box9686_6_gram0_run : box9686_6_start.bind (run row9686Orientation.signs 14 0x4031431074a94031438040314380431040314380431074a640212140) = box9686_6_gram0_run0 :=
  box9686_6_gram0_run0_eq

private def box9686_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_6_gram0_run0 0 0 3 4 (101033465408584) false).map Grid.toRows)
private def box9686_6_gram0_left : Option (Grid 12) := box9686_6_gram0_leftRows.map Grid.ofRows
private theorem box9686_6_gram0_left_eq : splitChild? row9686Orientation.signs box9686_6_gram0_run0 0 0 3 4 (101033465408584) false = box9686_6_gram0_left := by decide +kernel

private def box9686_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_6_gram0_run0 0 0 3 4 (101033465408584) true).map Grid.toRows)
private def box9686_6_gram0_right : Option (Grid 12) := box9686_6_gram0_rightRows.map Grid.ofRows
private theorem box9686_6_gram0_right_eq : splitChild? row9686Orientation.signs box9686_6_gram0_run0 0 0 3 4 (101033465408584) true = box9686_6_gram0_right := by decide +kernel

private def box9686_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_gram0_left.bind (run row9686Orientation.signs 28 0x438082403240b96470834031438074a9a497b476967487b34031438074a9a4978231403143803240214074a9a49781438241403143803210))).map Grid.toRows)
private def box9686_6_gram1_run0 : Option (Grid 12) := box9686_6_gram1_run0Rows.map Grid.ofRows
private theorem box9686_6_gram1_run0_eq : (box9686_6_gram0_left.bind (run row9686Orientation.signs 28 0x438082403240b96470834031438074a9a497b476967487b34031438074a9a4978231403143803240214074a9a49781438241403143803210)) = box9686_6_gram1_run0 := by decide +kernel

private theorem box9686_6_gram1_run : box9686_6_gram0_left.bind (run row9686Orientation.signs 28 0x438082403240b96470834031438074a9a497b476967487b34031438074a9a4978231403143803240214074a9a49781438241403143803210) = box9686_6_gram1_run0 :=
  box9686_6_gram1_run0_eq

private def box9686_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_6_gram1_run0 0 0 4 7 (-95549295976936) false).map Grid.toRows)
private def box9686_6_gram1_left : Option (Grid 12) := box9686_6_gram1_leftRows.map Grid.ofRows
private theorem box9686_6_gram1_left_eq : splitChild? row9686Orientation.signs box9686_6_gram1_run0 0 0 4 7 (-95549295976936) false = box9686_6_gram1_left := by decide +kernel

private def box9686_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_6_gram1_run0 0 0 4 7 (-95549295976936) true).map Grid.toRows)
private def box9686_6_gram1_right : Option (Grid 12) := box9686_6_gram1_rightRows.map Grid.ofRows
private theorem box9686_6_gram1_right_eq : splitChild? row9686Orientation.signs box9686_6_gram1_run0 0 0 4 7 (-95549295976936) true = box9686_6_gram1_right := by decide +kernel

private def box9686_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b062a2b5ba7560a4b284ba64a043a342a04275baa49782b6b4768674a074ba64a264a0738642a342704274a9a697a49782b672a496748674b274a2747264864274a9a497b487))).map Grid.toRows)
private def box9686_6_gram2_run0 : Option (Grid 12) := box9686_6_gram2_run0Rows.map Grid.ofRows
private theorem box9686_6_gram2_run0_eq : (box9686_6_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b062a2b5ba7560a4b284ba64a043a342a04275baa49782b6b4768674a074ba64a264a0738642a342704274a9a697a49782b672a496748674b274a2747264864274a9a497b487)) = box9686_6_gram2_run0 := by decide +kernel

private def box9686_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_gram2_run0.bind (run row9686Orientation.signs 5 0x40b8b4a2b062a2b5ba75))).map Grid.toRows)
private def box9686_6_gram2_run32 : Option (Grid 12) := box9686_6_gram2_run32Rows.map Grid.ofRows
private theorem box9686_6_gram2_run32_eq : (box9686_6_gram2_run0.bind (run row9686Orientation.signs 5 0x40b8b4a2b062a2b5ba75)) = box9686_6_gram2_run32 := by decide +kernel

private theorem box9686_6_gram2_run : box9686_6_gram1_left.bind (run row9686Orientation.signs 37 0x40b8b4a2b062a2b5ba7560a4b284ba64a043a342a04275baa49782b6b4768674a074ba64a264a0738642a342704274a9a697a49782b672a496748674b274a2747264864274a9a497b487) = box9686_6_gram2_run32 :=
  run_from_eq row9686Orientation.signs 32 5 0x40b8b4a2b062a2b5ba7560a4b284ba64a043a342a04275baa49782b6b4768674a074ba64a264a0738642a342704274a9a697a49782b672a496748674b274a2747264864274a9a497b487 box9686_6_gram2_run0_eq (box9686_6_gram2_run32_eq)

def box9686_6_gram2 : Tree 12 := .close 37 0x40b8b4a2b062a2b5ba7560a4b284ba64a043a342a04275baa49782b6b4768674a074ba64a264a0738642a342704274a9a697a49782b672a496748674b274a2747264864274a9a497b487
private theorem box9686_6_gram2_checked : box9686_6_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_6_gram2_run (by decide +kernel)

private def box9686_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_gram1_right.bind (run row9686Orientation.signs 30 0x40b88043b06260a4b284a074a042403143a782b6a0738642a342704272a6a2b5b284ba64b298a69782b6b976b476a476927696748674b27472648642))).map Grid.toRows)
private def box9686_6_gram3_run0 : Option (Grid 12) := box9686_6_gram3_run0Rows.map Grid.ofRows
private theorem box9686_6_gram3_run0_eq : (box9686_6_gram1_right.bind (run row9686Orientation.signs 30 0x40b88043b06260a4b284a074a042403143a782b6a0738642a342704272a6a2b5b284ba64b298a69782b6b976b476a476927696748674b27472648642)) = box9686_6_gram3_run0 := by decide +kernel

private theorem box9686_6_gram3_run : box9686_6_gram1_right.bind (run row9686Orientation.signs 30 0x40b88043b06260a4b284a074a042403143a782b6a0738642a342704272a6a2b5b284ba64b298a69782b6b976b476a476927696748674b27472648642) = box9686_6_gram3_run0 :=
  box9686_6_gram3_run0_eq

def box9686_6_gram3 : Tree 12 := .close 30 0x40b88043b06260a4b284a074a042403143a782b6a0738642a342704272a6a2b5b284ba64b298a69782b6b976b476a476927696748674b27472648642
private theorem box9686_6_gram3_checked : box9686_6_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_6_gram3_run (by decide +kernel)

def box9686_6_gram1 : Tree 12 := .split 28 0x438082403240b96470834031438074a9a497b476967487b34031438074a9a4978231403143803240214074a9a49781438241403143803210 4 7 (-95549295976936) box9686_6_gram2 box9686_6_gram3
private theorem box9686_6_gram1_checked : box9686_6_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_6_gram1_run box9686_6_gram1_left_eq box9686_6_gram1_right_eq box9686_6_gram2_checked box9686_6_gram3_checked

private def box9686_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_6_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210))).map Grid.toRows)
private def box9686_6_gram4_run0 : Option (Grid 12) := box9686_6_gram4_run0Rows.map Grid.ofRows
private theorem box9686_6_gram4_run0_eq : (box9686_6_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210)) = box9686_6_gram4_run0 := by decide +kernel

private theorem box9686_6_gram4_run : box9686_6_gram0_right.bind (run row9686Orientation.signs 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210) = box9686_6_gram4_run0 :=
  box9686_6_gram4_run0_eq

def box9686_6_gram4 : Tree 12 := .close 27 0x40b8b4638043b362b06263426032b2717261604172314031324021304310b184b163814321436342403132404310b463403143103210
private theorem box9686_6_gram4_checked : box9686_6_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_6_gram4_run (by decide +kernel)

def box9686_6_gram0 : Tree 12 := .split 14 0x4031431074a94031438040314380431040314380431074a640212140 3 4 (101033465408584) box9686_6_gram1 box9686_6_gram4
private theorem box9686_6_gram0_checked : box9686_6_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_6_start = true :=
  Tree.checkToFrom_split_eq box9686_6_gram0_run box9686_6_gram0_left_eq box9686_6_gram0_right_eq box9686_6_gram1_checked box9686_6_gram4_checked

def box9686_6 : CoherenceTree 12 := .box box9686_6_gram0

theorem box9686_6_checked : box9686_6.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9686_6_gram0)
    box9686_6_start_eq box9686_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
