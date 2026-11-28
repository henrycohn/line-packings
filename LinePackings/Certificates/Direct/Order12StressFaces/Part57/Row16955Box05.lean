module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box16955_5_start : Option (Grid 12) := box16955_5_startRows.map Grid.ofRows
private theorem box16955_5_start_eq : (some (angleStart row16955Pattern row16955Cuts (206004498580110, 206373934487043))) = box16955_5_start := by decide +kernel

private def box16955_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542))).map Grid.toRows)
private def box16955_5_gram0_run0 : Option (Grid 12) := box16955_5_gram0_run0Rows.map Grid.ofRows
private theorem box16955_5_gram0_run0_eq : (box16955_5_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542)) = box16955_5_gram0_run0 := by decide +kernel

private theorem box16955_5_gram0_run : box16955_5_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542) = box16955_5_gram0_run0 :=
  box16955_5_gram0_run0_eq

private def box16955_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram0_run0 0 0 0 4 (68120551173760) false).map Grid.toRows)
private def box16955_5_gram0_left : Option (Grid 12) := box16955_5_gram0_leftRows.map Grid.ofRows
private theorem box16955_5_gram0_left_eq : splitChild? row16955Orientation.signs box16955_5_gram0_run0 0 0 0 4 (68120551173760) false = box16955_5_gram0_left := by decide +kernel

private def box16955_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram0_run0 0 0 0 4 (68120551173760) true).map Grid.toRows)
private def box16955_5_gram0_right : Option (Grid 12) := box16955_5_gram0_rightRows.map Grid.ofRows
private theorem box16955_5_gram0_right_eq : splitChild? row16955Orientation.signs box16955_5_gram0_run0 0 0 0 4 (68120551173760) true = box16955_5_gram0_right := by decide +kernel

private def box16955_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram0_left.bind (run row16955Orientation.signs 1 0xa186))).map Grid.toRows)
private def box16955_5_gram1_run0 : Option (Grid 12) := box16955_5_gram1_run0Rows.map Grid.ofRows
private theorem box16955_5_gram1_run0_eq : (box16955_5_gram0_left.bind (run row16955Orientation.signs 1 0xa186)) = box16955_5_gram1_run0 := by decide +kernel

private theorem box16955_5_gram1_run : box16955_5_gram0_left.bind (run row16955Orientation.signs 1 0xa186) = box16955_5_gram1_run0 :=
  box16955_5_gram1_run0_eq

private def box16955_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram1_run0 0 0 0 4 (44092329629869) false).map Grid.toRows)
private def box16955_5_gram1_left : Option (Grid 12) := box16955_5_gram1_leftRows.map Grid.ofRows
private theorem box16955_5_gram1_left_eq : splitChild? row16955Orientation.signs box16955_5_gram1_run0 0 0 0 4 (44092329629869) false = box16955_5_gram1_left := by decide +kernel

private def box16955_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram1_run0 0 0 0 4 (44092329629869) true).map Grid.toRows)
private def box16955_5_gram1_right : Option (Grid 12) := box16955_5_gram1_rightRows.map Grid.ofRows
private theorem box16955_5_gram1_right_eq : splitChild? row16955Orientation.signs box16955_5_gram1_run0 0 0 0 4 (44092329629869) true = box16955_5_gram1_right := by decide +kernel

private def box16955_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram1_left.bind (run row16955Orientation.signs 7 0xa186a086617261426042a0412140))).map Grid.toRows)
private def box16955_5_gram2_run0 : Option (Grid 12) := box16955_5_gram2_run0Rows.map Grid.ofRows
private theorem box16955_5_gram2_run0_eq : (box16955_5_gram1_left.bind (run row16955Orientation.signs 7 0xa186a086617261426042a0412140)) = box16955_5_gram2_run0 := by decide +kernel

private theorem box16955_5_gram2_run : box16955_5_gram1_left.bind (run row16955Orientation.signs 7 0xa186a086617261426042a0412140) = box16955_5_gram2_run0 :=
  box16955_5_gram2_run0_eq

private def box16955_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram2_run0 0 0 0 4 (32078218857923) false).map Grid.toRows)
private def box16955_5_gram2_left : Option (Grid 12) := box16955_5_gram2_leftRows.map Grid.ofRows
private theorem box16955_5_gram2_left_eq : splitChild? row16955Orientation.signs box16955_5_gram2_run0 0 0 0 4 (32078218857923) false = box16955_5_gram2_left := by decide +kernel

private def box16955_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram2_run0 0 0 0 4 (32078218857923) true).map Grid.toRows)
private def box16955_5_gram2_right : Option (Grid 12) := box16955_5_gram2_rightRows.map Grid.ofRows
private theorem box16955_5_gram2_right_eq : splitChild? row16955Orientation.signs box16955_5_gram2_run0 0 0 0 4 (32078218857923) true = box16955_5_gram2_right := by decide +kernel

private def box16955_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram2_left.bind (run row16955Orientation.signs 21 0xa05454a350a2a352a342a042a2405420a08650a4a2536042504254328032a341a041a340a24032404310))).map Grid.toRows)
private def box16955_5_gram3_run0 : Option (Grid 12) := box16955_5_gram3_run0Rows.map Grid.ofRows
private theorem box16955_5_gram3_run0_eq : (box16955_5_gram2_left.bind (run row16955Orientation.signs 21 0xa05454a350a2a352a342a042a2405420a08650a4a2536042504254328032a341a041a340a24032404310)) = box16955_5_gram3_run0 := by decide +kernel

private theorem box16955_5_gram3_run : box16955_5_gram2_left.bind (run row16955Orientation.signs 21 0xa05454a350a2a352a342a042a2405420a08650a4a2536042504254328032a341a041a340a24032404310) = box16955_5_gram3_run0 :=
  box16955_5_gram3_run0_eq

def box16955_5_gram3 : Tree 12 := .close 21 0xa05454a350a2a352a342a042a2405420a08650a4a2536042504254328032a341a041a340a24032404310
private theorem box16955_5_gram3_checked : box16955_5_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_5_gram3_run (by decide +kernel)

private def box16955_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram2_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310))).map Grid.toRows)
private def box16955_5_gram4_run0 : Option (Grid 12) := box16955_5_gram4_run0Rows.map Grid.ofRows
private theorem box16955_5_gram4_run0_eq : (box16955_5_gram2_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310)) = box16955_5_gram4_run0 := by decide +kernel

private theorem box16955_5_gram4_run : box16955_5_gram2_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310) = box16955_5_gram4_run0 :=
  box16955_5_gram4_run0_eq

def box16955_5_gram4 : Tree 12 := .close 6 0x42a55432a241324021404310
private theorem box16955_5_gram4_checked : box16955_5_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_5_gram4_run (by decide +kernel)

def box16955_5_gram2 : Tree 12 := .split 7 0xa186a086617261426042a0412140 0 4 (32078218857923) box16955_5_gram3 box16955_5_gram4
private theorem box16955_5_gram2_checked : box16955_5_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_5_gram2_run box16955_5_gram2_left_eq box16955_5_gram2_right_eq box16955_5_gram3_checked box16955_5_gram4_checked

private def box16955_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram1_right.bind (run row16955Orientation.signs 8 0x42a5a286827171425432324021404310))).map Grid.toRows)
private def box16955_5_gram5_run0 : Option (Grid 12) := box16955_5_gram5_run0Rows.map Grid.ofRows
private theorem box16955_5_gram5_run0_eq : (box16955_5_gram1_right.bind (run row16955Orientation.signs 8 0x42a5a286827171425432324021404310)) = box16955_5_gram5_run0 := by decide +kernel

private theorem box16955_5_gram5_run : box16955_5_gram1_right.bind (run row16955Orientation.signs 8 0x42a5a286827171425432324021404310) = box16955_5_gram5_run0 :=
  box16955_5_gram5_run0_eq

def box16955_5_gram5 : Tree 12 := .close 8 0x42a5a286827171425432324021404310
private theorem box16955_5_gram5_checked : box16955_5_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_5_gram5_run (by decide +kernel)

def box16955_5_gram1 : Tree 12 := .split 1 0xa186 0 4 (44092329629869) box16955_5_gram2 box16955_5_gram5
private theorem box16955_5_gram1_checked : box16955_5_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_5_gram1_run box16955_5_gram1_left_eq box16955_5_gram1_right_eq box16955_5_gram2_checked box16955_5_gram5_checked

private def box16955_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram0_right.bind (run row16955Orientation.signs 32 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b0868072607270428271402121407310431080b6b0a6716461427042a0414021976094602140a186607261427042402165902140b09670649143617260425042402121404310))).map Grid.toRows)
private def box16955_5_gram6_run0 : Option (Grid 12) := box16955_5_gram6_run0Rows.map Grid.ofRows
private theorem box16955_5_gram6_run0_eq : (box16955_5_gram0_right.bind (run row16955Orientation.signs 32 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b0868072607270428271402121407310431080b6b0a6716461427042a0414021976094602140a186607261427042402165902140b09670649143617260425042402121404310)) = box16955_5_gram6_run0 := by decide +kernel

private def box16955_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram6_run0.bind (run row16955Orientation.signs 15 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b08680726072))).map Grid.toRows)
private def box16955_5_gram6_run32 : Option (Grid 12) := box16955_5_gram6_run32Rows.map Grid.ofRows
private theorem box16955_5_gram6_run32_eq : (box16955_5_gram6_run0.bind (run row16955Orientation.signs 15 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b08680726072)) = box16955_5_gram6_run32 := by decide +kernel

private theorem box16955_5_gram6_run : box16955_5_gram0_right.bind (run row16955Orientation.signs 47 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b0868072607270428271402121407310431080b6b0a6716461427042a0414021976094602140a186607261427042402165902140b09670649143617260425042402121404310) = box16955_5_gram6_run32 :=
  run_from_eq row16955Orientation.signs 32 15 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b0868072607270428271402121407310431080b6b0a6716461427042a0414021976094602140a186607261427042402165902140b09670649143617260425042402121404310 box16955_5_gram6_run0_eq (box16955_5_gram6_run32_eq)

private def box16955_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram6_run32 0 0 0 4 (86313433340016) false).map Grid.toRows)
private def box16955_5_gram6_left : Option (Grid 12) := box16955_5_gram6_leftRows.map Grid.ofRows
private theorem box16955_5_gram6_left_eq : splitChild? row16955Orientation.signs box16955_5_gram6_run32 0 0 0 4 (86313433340016) false = box16955_5_gram6_left := by decide +kernel

private def box16955_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_5_gram6_run32 0 0 0 4 (86313433340016) true).map Grid.toRows)
private def box16955_5_gram6_right : Option (Grid 12) := box16955_5_gram6_rightRows.map Grid.ofRows
private theorem box16955_5_gram6_right_eq : splitChild? row16955Orientation.signs box16955_5_gram6_run32 0 0 0 4 (86313433340016) true = box16955_5_gram6_right := by decide +kernel

private def box16955_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram6_left.bind (run row16955Orientation.signs 15 0x21b8b186b2a5a254b193b342b142543281328271b4603240914021404310))).map Grid.toRows)
private def box16955_5_gram7_run0 : Option (Grid 12) := box16955_5_gram7_run0Rows.map Grid.ofRows
private theorem box16955_5_gram7_run0_eq : (box16955_5_gram6_left.bind (run row16955Orientation.signs 15 0x21b8b186b2a5a254b193b342b142543281328271b4603240914021404310)) = box16955_5_gram7_run0 := by decide +kernel

private theorem box16955_5_gram7_run : box16955_5_gram6_left.bind (run row16955Orientation.signs 15 0x21b8b186b2a5a254b193b342b142543281328271b4603240914021404310) = box16955_5_gram7_run0 :=
  box16955_5_gram7_run0_eq

def box16955_5_gram7 : Tree 12 := .close 15 0x21b8b186b2a5a254b193b342b142543281328271b4603240914021404310
private theorem box16955_5_gram7_checked : box16955_5_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box16955_5_gram7_run (by decide +kernel)

private def box16955_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_5_gram6_right.bind (run row16955Orientation.signs 9 0x32b882b6b396b386b283b360634032404310))).map Grid.toRows)
private def box16955_5_gram8_run0 : Option (Grid 12) := box16955_5_gram8_run0Rows.map Grid.ofRows
private theorem box16955_5_gram8_run0_eq : (box16955_5_gram6_right.bind (run row16955Orientation.signs 9 0x32b882b6b396b386b283b360634032404310)) = box16955_5_gram8_run0 := by decide +kernel

private theorem box16955_5_gram8_run : box16955_5_gram6_right.bind (run row16955Orientation.signs 9 0x32b882b6b396b386b283b360634032404310) = box16955_5_gram8_run0 :=
  box16955_5_gram8_run0_eq

def box16955_5_gram8 : Tree 12 := .close 9 0x32b882b6b396b386b283b360634032404310
private theorem box16955_5_gram8_checked : box16955_5_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box16955_5_gram8_run (by decide +kernel)

def box16955_5_gram6 : Tree 12 := .split 47 0xb2a5b1a4a254b493b560b4605497b397b2a6b0a65096a286b0868072607270428271402121407310431080b6b0a6716461427042a0414021976094602140a186607261427042402165902140b09670649143617260425042402121404310 0 4 (86313433340016) box16955_5_gram7 box16955_5_gram8
private theorem box16955_5_gram6_checked : box16955_5_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_5_gram6_run box16955_5_gram6_left_eq box16955_5_gram6_right_eq box16955_5_gram7_checked box16955_5_gram8_checked

def box16955_5_gram0 : Tree 12 := .split 4 0x40212140a8b66542 0 4 (68120551173760) box16955_5_gram1 box16955_5_gram6
private theorem box16955_5_gram0_checked : box16955_5_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_5_start = true :=
  Tree.checkToFrom_split_eq box16955_5_gram0_run box16955_5_gram0_left_eq box16955_5_gram0_right_eq box16955_5_gram1_checked box16955_5_gram6_checked

def box16955_5 : CoherenceTree 12 := .box box16955_5_gram0

theorem box16955_5_checked : box16955_5.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box16955_5_gram0)
    box16955_5_start_eq box16955_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
