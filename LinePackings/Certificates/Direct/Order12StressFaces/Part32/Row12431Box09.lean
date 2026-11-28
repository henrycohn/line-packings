module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12431_9_start : Option (Grid 12) := box12431_9_startRows.map Grid.ofRows
private theorem box12431_9_start_eq : (some (angleStart row12431Pattern row12431Cuts (208959985835573, 209329421742506))) = box12431_9_start := by decide +kernel

private def box12431_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564))).map Grid.toRows)
private def box12431_9_gram0_run0 : Option (Grid 12) := box12431_9_gram0_run0Rows.map Grid.ofRows
private theorem box12431_9_gram0_run0_eq : (box12431_9_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564)) = box12431_9_gram0_run0 := by decide +kernel

private theorem box12431_9_gram0_run : box12431_9_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564) = box12431_9_gram0_run0 :=
  box12431_9_gram0_run0_eq

private def box12431_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram0_run0 0 0 5 10 (112216021543030) false).map Grid.toRows)
private def box12431_9_gram0_left : Option (Grid 12) := box12431_9_gram0_leftRows.map Grid.ofRows
private theorem box12431_9_gram0_left_eq : splitChild? row12431Orientation.signs box12431_9_gram0_run0 0 0 5 10 (112216021543030) false = box12431_9_gram0_left := by decide +kernel

private def box12431_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram0_run0 0 0 5 10 (112216021543030) true).map Grid.toRows)
private def box12431_9_gram0_right : Option (Grid 12) := box12431_9_gram0_rightRows.map Grid.ofRows
private theorem box12431_9_gram0_right_eq : splitChild? row12431Orientation.signs box12431_9_gram0_run0 0 0 5 10 (112216021543030) true = box12431_9_gram0_right := by decide +kernel

private def box12431_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_gram0_left.bind (run row12431Orientation.signs 11 0xb398b3a593a5b975a37595a4a354a57153a751a4a354))).map Grid.toRows)
private def box12431_9_gram1_run0 : Option (Grid 12) := box12431_9_gram1_run0Rows.map Grid.ofRows
private theorem box12431_9_gram1_run0_eq : (box12431_9_gram0_left.bind (run row12431Orientation.signs 11 0xb398b3a593a5b975a37595a4a354a57153a751a4a354)) = box12431_9_gram1_run0 := by decide +kernel

private theorem box12431_9_gram1_run : box12431_9_gram0_left.bind (run row12431Orientation.signs 11 0xb398b3a593a5b975a37595a4a354a57153a751a4a354) = box12431_9_gram1_run0 :=
  box12431_9_gram1_run0_eq

def box12431_9_gram1 : Tree 12 := .close 11 0xb398b3a593a5b975a37595a4a354a57153a751a4a354
private theorem box12431_9_gram1_checked : box12431_9_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_9_gram1_run (by decide +kernel)

private theorem box12431_9_gram2_run : box12431_9_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_9_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_9_gram0_right

private def box12431_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram0_right 0 0 5 10 (139786699120541) false).map Grid.toRows)
private def box12431_9_gram2_left : Option (Grid 12) := box12431_9_gram2_leftRows.map Grid.ofRows
private theorem box12431_9_gram2_left_eq : splitChild? row12431Orientation.signs box12431_9_gram0_right 0 0 5 10 (139786699120541) false = box12431_9_gram2_left := by decide +kernel

private def box12431_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram0_right 0 0 5 10 (139786699120541) true).map Grid.toRows)
private def box12431_9_gram2_right : Option (Grid 12) := box12431_9_gram2_rightRows.map Grid.ofRows
private theorem box12431_9_gram2_right_eq : splitChild? row12431Orientation.signs box12431_9_gram0_right 0 0 5 10 (139786699120541) true = box12431_9_gram2_right := by decide +kernel

private def box12431_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_gram2_left.bind (run row12431Orientation.signs 32 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895869582959385a19491649154b18351835083615282712130321085ba21a887b5a2b581a5a8958795b2958295b98585ba85b951a7ba75b975926595a465a451a4))).map Grid.toRows)
private def box12431_9_gram3_run0 : Option (Grid 12) := box12431_9_gram3_run0Rows.map Grid.ofRows
private theorem box12431_9_gram3_run0_eq : (box12431_9_gram2_left.bind (run row12431Orientation.signs 32 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895869582959385a19491649154b18351835083615282712130321085ba21a887b5a2b581a5a8958795b2958295b98585ba85b951a7ba75b975926595a465a451a4)) = box12431_9_gram3_run0 := by decide +kernel

private def box12431_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_gram3_run0.bind (run row12431Orientation.signs 16 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895))).map Grid.toRows)
private def box12431_9_gram3_run32 : Option (Grid 12) := box12431_9_gram3_run32Rows.map Grid.ofRows
private theorem box12431_9_gram3_run32_eq : (box12431_9_gram3_run0.bind (run row12431Orientation.signs 16 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895)) = box12431_9_gram3_run32 := by decide +kernel

private theorem box12431_9_gram3_run : box12431_9_gram2_left.bind (run row12431Orientation.signs 48 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895869582959385a19491649154b18351835083615282712130321085ba21a887b5a2b581a5a8958795b2958295b98585ba85b951a7ba75b975926595a465a451a4) = box12431_9_gram3_run32 :=
  run_from_eq row12431Orientation.signs 32 16 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895869582959385a19491649154b18351835083615282712130321085ba21a887b5a2b581a5a8958795b2958295b98585ba85b951a7ba75b975926595a465a451a4 box12431_9_gram3_run0_eq (box12431_9_gram3_run32_eq)

def box12431_9_gram3 : Tree 12 := .close 48 0x9210908591645082615282a190312130321085ba51bab1a821a8a286b1a5a895869582959385a19491649154b18351835083615282712130321085ba21a887b5a2b581a5a8958795b2958295b98585ba85b951a7ba75b975926595a465a451a4
private theorem box12431_9_gram3_checked : box12431_9_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_9_gram3_run (by decide +kernel)

private theorem box12431_9_gram4_run : box12431_9_gram2_right.bind (run row12431Orientation.signs 0 0x0) = box12431_9_gram2_right :=
  run_from_zero row12431Orientation.signs 0 box12431_9_gram2_right

private def box12431_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram2_right 0 0 5 10 (153572037909297) false).map Grid.toRows)
private def box12431_9_gram4_left : Option (Grid 12) := box12431_9_gram4_leftRows.map Grid.ofRows
private theorem box12431_9_gram4_left_eq : splitChild? row12431Orientation.signs box12431_9_gram2_right 0 0 5 10 (153572037909297) false = box12431_9_gram4_left := by decide +kernel

private def box12431_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_9_gram2_right 0 0 5 10 (153572037909297) true).map Grid.toRows)
private def box12431_9_gram4_right : Option (Grid 12) := box12431_9_gram4_rightRows.map Grid.ofRows
private theorem box12431_9_gram4_right_eq : splitChild? row12431Orientation.signs box12431_9_gram2_right 0 0 5 10 (153572037909297) true = box12431_9_gram4_right := by decide +kernel

private def box12431_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_gram4_left.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4))).map Grid.toRows)
private def box12431_9_gram5_run0 : Option (Grid 12) := box12431_9_gram5_run0Rows.map Grid.ofRows
private theorem box12431_9_gram5_run0_eq : (box12431_9_gram4_left.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4)) = box12431_9_gram5_run0 := by decide +kernel

private theorem box12431_9_gram5_run : box12431_9_gram4_left.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4) = box12431_9_gram5_run0 :=
  box12431_9_gram5_run0_eq

def box12431_9_gram5 : Tree 12 := .close 4 0x95b8b97597a595a4
private theorem box12431_9_gram5_checked : box12431_9_gram5.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12431_9_gram5_run (by decide +kernel)

private def box12431_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_9_gram4_right.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4))).map Grid.toRows)
private def box12431_9_gram6_run0 : Option (Grid 12) := box12431_9_gram6_run0Rows.map Grid.ofRows
private theorem box12431_9_gram6_run0_eq : (box12431_9_gram4_right.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4)) = box12431_9_gram6_run0 := by decide +kernel

private theorem box12431_9_gram6_run : box12431_9_gram4_right.bind (run row12431Orientation.signs 4 0x95b8b97597a595a4) = box12431_9_gram6_run0 :=
  box12431_9_gram6_run0_eq

def box12431_9_gram6 : Tree 12 := .close 4 0x95b8b97597a595a4
private theorem box12431_9_gram6_checked : box12431_9_gram6.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12431_9_gram6_run (by decide +kernel)

def box12431_9_gram4 : Tree 12 := .split 0 0x0 5 10 (153572037909297) box12431_9_gram5 box12431_9_gram6
private theorem box12431_9_gram4_checked : box12431_9_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12431_9_gram4_run box12431_9_gram4_left_eq box12431_9_gram4_right_eq box12431_9_gram5_checked box12431_9_gram6_checked

def box12431_9_gram2 : Tree 12 := .split 0 0x0 5 10 (139786699120541) box12431_9_gram3 box12431_9_gram4
private theorem box12431_9_gram2_checked : box12431_9_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_9_gram2_run box12431_9_gram2_left_eq box12431_9_gram2_right_eq box12431_9_gram3_checked box12431_9_gram4_checked

def box12431_9_gram0 : Tree 12 := .split 4 0x2130327061a4a564 5 10 (112216021543030) box12431_9_gram1 box12431_9_gram2
private theorem box12431_9_gram0_checked : box12431_9_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_9_start = true :=
  Tree.checkToFrom_split_eq box12431_9_gram0_run box12431_9_gram0_left_eq box12431_9_gram0_right_eq box12431_9_gram1_checked box12431_9_gram2_checked

def box12431_9 : CoherenceTree 12 := .box box12431_9_gram0

theorem box12431_9_checked : box12431_9.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12431_9_gram0)
    box12431_9_start_eq box12431_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
