module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box16955_0_start : Option (Grid 12) := box16955_0_startRows.map Grid.ofRows
private theorem box16955_0_start_eq : (some (angleStart row16955Pattern row16955Cuts (203787883138514, 204526754952379))) = box16955_0_start := by decide +kernel

private def box16955_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_start.bind (run row16955Orientation.signs 5 0x61a8a8b6a04240212140))).map Grid.toRows)
private def box16955_0_gram0_run0 : Option (Grid 12) := box16955_0_gram0_run0Rows.map Grid.ofRows
private theorem box16955_0_gram0_run0_eq : (box16955_0_start.bind (run row16955Orientation.signs 5 0x61a8a8b6a04240212140)) = box16955_0_gram0_run0 := by decide +kernel

private theorem box16955_0_gram0_run : box16955_0_start.bind (run row16955Orientation.signs 5 0x61a8a8b6a04240212140) = box16955_0_gram0_run0 :=
  box16955_0_gram0_run0_eq

private def box16955_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram0_run0 0 0 0 4 (66351091630874) false).map Grid.toRows)
private def box16955_0_gram0_left : Option (Grid 12) := box16955_0_gram0_leftRows.map Grid.ofRows
private theorem box16955_0_gram0_left_eq : splitChild? row16955Orientation.signs box16955_0_gram0_run0 0 0 0 4 (66351091630874) false = box16955_0_gram0_left := by decide +kernel

private def box16955_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram0_run0 0 0 0 4 (66351091630874) true).map Grid.toRows)
private def box16955_0_gram0_right : Option (Grid 12) := box16955_0_gram0_rightRows.map Grid.ofRows
private theorem box16955_0_gram0_right_eq : splitChild? row16955Orientation.signs box16955_0_gram0_run0 0 0 0 4 (66351091630874) true = box16955_0_gram0_right := by decide +kernel

private def box16955_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064))).map Grid.toRows)
private def box16955_0_gram1_run0 : Option (Grid 12) := box16955_0_gram1_run0Rows.map Grid.ofRows
private theorem box16955_0_gram1_run0_eq : (box16955_0_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064)) = box16955_0_gram1_run0 := by decide +kernel

private theorem box16955_0_gram1_run : box16955_0_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064) = box16955_0_gram1_run0 :=
  box16955_0_gram1_run0_eq

private def box16955_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram1_run0 0 0 0 4 (39980484852392) false).map Grid.toRows)
private def box16955_0_gram1_left : Option (Grid 12) := box16955_0_gram1_leftRows.map Grid.ofRows
private theorem box16955_0_gram1_left_eq : splitChild? row16955Orientation.signs box16955_0_gram1_run0 0 0 0 4 (39980484852392) false = box16955_0_gram1_left := by decide +kernel

private def box16955_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram1_run0 0 0 0 4 (39980484852392) true).map Grid.toRows)
private def box16955_0_gram1_right : Option (Grid 12) := box16955_0_gram1_rightRows.map Grid.ofRows
private theorem box16955_0_gram1_right_eq : splitChild? row16955Orientation.signs box16955_0_gram1_run0 0 0 0 4 (39980484852392) true = box16955_0_gram1_right := by decide +kernel

private def box16955_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram1_left.bind (run row16955Orientation.signs 12 0x42a5a2405420a08650a460425432a0414321324021404310))).map Grid.toRows)
private def box16955_0_gram2_run0 : Option (Grid 12) := box16955_0_gram2_run0Rows.map Grid.ofRows
private theorem box16955_0_gram2_run0_eq : (box16955_0_gram1_left.bind (run row16955Orientation.signs 12 0x42a5a2405420a08650a460425432a0414321324021404310)) = box16955_0_gram2_run0 := by decide +kernel

private theorem box16955_0_gram2_run : box16955_0_gram1_left.bind (run row16955Orientation.signs 12 0x42a5a2405420a08650a460425432a0414321324021404310) = box16955_0_gram2_run0 :=
  box16955_0_gram2_run0_eq

def box16955_0_gram2 : Tree 12 := .close 12 0x42a5a2405420a08650a460425432a0414321324021404310
private theorem box16955_0_gram2_checked : box16955_0_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box16955_0_gram2_run (by decide +kernel)

private def box16955_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram1_right.bind (run row16955Orientation.signs 7 0x42a55432a2818271324021404310))).map Grid.toRows)
private def box16955_0_gram3_run0 : Option (Grid 12) := box16955_0_gram3_run0Rows.map Grid.ofRows
private theorem box16955_0_gram3_run0_eq : (box16955_0_gram1_right.bind (run row16955Orientation.signs 7 0x42a55432a2818271324021404310)) = box16955_0_gram3_run0 := by decide +kernel

private theorem box16955_0_gram3_run : box16955_0_gram1_right.bind (run row16955Orientation.signs 7 0x42a55432a2818271324021404310) = box16955_0_gram3_run0 :=
  box16955_0_gram3_run0_eq

def box16955_0_gram3 : Tree 12 := .close 7 0x42a55432a2818271324021404310
private theorem box16955_0_gram3_checked : box16955_0_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_0_gram3_run (by decide +kernel)

def box16955_0_gram1 : Tree 12 := .split 4 0xa086607270427064 0 4 (39980484852392) box16955_0_gram2 box16955_0_gram3
private theorem box16955_0_gram1_checked : box16955_0_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_0_gram1_run box16955_0_gram1_left_eq box16955_0_gram1_right_eq box16955_0_gram2_checked box16955_0_gram3_checked

private def box16955_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram0_right.bind (run row16955Orientation.signs 31 0x519780b6b0a6a286a186b08651a47164607261427042402191402140b0a68271a04140219460214080a6a186706491438572614260428271402121404310))).map Grid.toRows)
private def box16955_0_gram4_run0 : Option (Grid 12) := box16955_0_gram4_run0Rows.map Grid.ofRows
private theorem box16955_0_gram4_run0_eq : (box16955_0_gram0_right.bind (run row16955Orientation.signs 31 0x519780b6b0a6a286a186b08651a47164607261427042402191402140b0a68271a04140219460214080a6a186706491438572614260428271402121404310)) = box16955_0_gram4_run0 := by decide +kernel

private theorem box16955_0_gram4_run : box16955_0_gram0_right.bind (run row16955Orientation.signs 31 0x519780b6b0a6a286a186b08651a47164607261427042402191402140b0a68271a04140219460214080a6a186706491438572614260428271402121404310) = box16955_0_gram4_run0 :=
  box16955_0_gram4_run0_eq

private def box16955_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram4_run0 0 0 0 4 (87564290136965) false).map Grid.toRows)
private def box16955_0_gram4_left : Option (Grid 12) := box16955_0_gram4_leftRows.map Grid.ofRows
private theorem box16955_0_gram4_left_eq : splitChild? row16955Orientation.signs box16955_0_gram4_run0 0 0 0 4 (87564290136965) false = box16955_0_gram4_left := by decide +kernel

private def box16955_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_0_gram4_run0 0 0 0 4 (87564290136965) true).map Grid.toRows)
private def box16955_0_gram4_right : Option (Grid 12) := box16955_0_gram4_rightRows.map Grid.ofRows
private theorem box16955_0_gram4_right_eq : splitChild? row16955Orientation.signs box16955_0_gram4_run0 0 0 0 4 (87564290136965) true = box16955_0_gram4_right := by decide +kernel

private def box16955_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram4_left.bind (run row16955Orientation.signs 16 0x328585a482a4a25454a38532843254328271a34185218460a340324021404310))).map Grid.toRows)
private def box16955_0_gram5_run0 : Option (Grid 12) := box16955_0_gram5_run0Rows.map Grid.ofRows
private theorem box16955_0_gram5_run0_eq : (box16955_0_gram4_left.bind (run row16955Orientation.signs 16 0x328585a482a4a25454a38532843254328271a34185218460a340324021404310)) = box16955_0_gram5_run0 := by decide +kernel

private theorem box16955_0_gram5_run : box16955_0_gram4_left.bind (run row16955Orientation.signs 16 0x328585a482a4a25454a38532843254328271a34185218460a340324021404310) = box16955_0_gram5_run0 :=
  box16955_0_gram5_run0_eq

def box16955_0_gram5 : Tree 12 := .close 16 0x328585a482a4a25454a38532843254328271a34185218460a340324021404310
private theorem box16955_0_gram5_checked : box16955_0_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box16955_0_gram5_run (by decide +kernel)

private def box16955_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_0_gram4_right.bind (run row16955Orientation.signs 18 0xb286b2a5a25454a35493b283b5636542a2818271a341a321b36063403240a14021404310))).map Grid.toRows)
private def box16955_0_gram6_run0 : Option (Grid 12) := box16955_0_gram6_run0Rows.map Grid.ofRows
private theorem box16955_0_gram6_run0_eq : (box16955_0_gram4_right.bind (run row16955Orientation.signs 18 0xb286b2a5a25454a35493b283b5636542a2818271a341a321b36063403240a14021404310)) = box16955_0_gram6_run0 := by decide +kernel

private theorem box16955_0_gram6_run : box16955_0_gram4_right.bind (run row16955Orientation.signs 18 0xb286b2a5a25454a35493b283b5636542a2818271a341a321b36063403240a14021404310) = box16955_0_gram6_run0 :=
  box16955_0_gram6_run0_eq

def box16955_0_gram6 : Tree 12 := .close 18 0xb286b2a5a25454a35493b283b5636542a2818271a341a321b36063403240a14021404310
private theorem box16955_0_gram6_checked : box16955_0_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box16955_0_gram6_run (by decide +kernel)

def box16955_0_gram4 : Tree 12 := .split 31 0x519780b6b0a6a286a186b08651a47164607261427042402191402140b0a68271a04140219460214080a6a186706491438572614260428271402121404310 0 4 (87564290136965) box16955_0_gram5 box16955_0_gram6
private theorem box16955_0_gram4_checked : box16955_0_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_0_gram4_run box16955_0_gram4_left_eq box16955_0_gram4_right_eq box16955_0_gram5_checked box16955_0_gram6_checked

def box16955_0_gram0 : Tree 12 := .split 5 0x61a8a8b6a04240212140 0 4 (66351091630874) box16955_0_gram1 box16955_0_gram4
private theorem box16955_0_gram0_checked : box16955_0_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_0_start = true :=
  Tree.checkToFrom_split_eq box16955_0_gram0_run box16955_0_gram0_left_eq box16955_0_gram0_right_eq box16955_0_gram1_checked box16955_0_gram4_checked

def box16955_0 : CoherenceTree 12 := .box box16955_0_gram0

theorem box16955_0_checked : box16955_0.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box16955_0_gram0)
    box16955_0_start_eq box16955_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
