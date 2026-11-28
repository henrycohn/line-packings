module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13172_0_start : Option (Grid 12) := box13172_0_startRows.map Grid.ofRows
private theorem box13172_0_start_eq : (some (angleStart row13172Pattern row13172Cuts (203787883138514, 204157319045446))) = box13172_0_start := by decide +kernel

private def box13172_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_start.bind (run row13172Orientation.signs 12 0x42b5b2969286b086213086b964b942a7a9b6a276b0853270))).map Grid.toRows)
private def box13172_0_gram0_run0 : Option (Grid 12) := box13172_0_gram0_run0Rows.map Grid.ofRows
private theorem box13172_0_gram0_run0_eq : (box13172_0_start.bind (run row13172Orientation.signs 12 0x42b5b2969286b086213086b964b942a7a9b6a276b0853270)) = box13172_0_gram0_run0 := by decide +kernel

private theorem box13172_0_gram0_run : box13172_0_start.bind (run row13172Orientation.signs 12 0x42b5b2969286b086213086b964b942a7a9b6a276b0853270) = box13172_0_gram0_run0 :=
  box13172_0_gram0_run0_eq

private def box13172_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram0_run0 0 0 3 4 (108883598559678) false).map Grid.toRows)
private def box13172_0_gram0_left : Option (Grid 12) := box13172_0_gram0_leftRows.map Grid.ofRows
private theorem box13172_0_gram0_left_eq : splitChild? row13172Orientation.signs box13172_0_gram0_run0 0 0 3 4 (108883598559678) false = box13172_0_gram0_left := by decide +kernel

private def box13172_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram0_run0 0 0 3 4 (108883598559678) true).map Grid.toRows)
private def box13172_0_gram0_right : Option (Grid 12) := box13172_0_gram0_rightRows.map Grid.ofRows
private theorem box13172_0_gram0_right_eq : splitChild? row13172Orientation.signs box13172_0_gram0_run0 0 0 3 4 (108883598559678) true = box13172_0_gram0_right := by decide +kernel

private def box13172_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram0_left.bind (run row13172Orientation.signs 1 0xa574))).map Grid.toRows)
private def box13172_0_gram1_run0 : Option (Grid 12) := box13172_0_gram1_run0Rows.map Grid.ofRows
private theorem box13172_0_gram1_run0_eq : (box13172_0_gram0_left.bind (run row13172Orientation.signs 1 0xa574)) = box13172_0_gram1_run0 := by decide +kernel

private theorem box13172_0_gram1_run : box13172_0_gram0_left.bind (run row13172Orientation.signs 1 0xa574) = box13172_0_gram1_run0 :=
  box13172_0_gram1_run0_eq

private def box13172_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram1_run0 0 0 3 10 (-110931420592447) false).map Grid.toRows)
private def box13172_0_gram1_left : Option (Grid 12) := box13172_0_gram1_leftRows.map Grid.ofRows
private theorem box13172_0_gram1_left_eq : splitChild? row13172Orientation.signs box13172_0_gram1_run0 0 0 3 10 (-110931420592447) false = box13172_0_gram1_left := by decide +kernel

private def box13172_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram1_run0 0 0 3 10 (-110931420592447) true).map Grid.toRows)
private def box13172_0_gram1_right : Option (Grid 12) := box13172_0_gram1_rightRows.map Grid.ofRows
private theorem box13172_0_gram1_right_eq : splitChild? row13172Orientation.signs box13172_0_gram1_run0 0 0 3 10 (-110931420592447) true = box13172_0_gram1_right := by decide +kernel

private def box13172_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7))).map Grid.toRows)
private def box13172_0_gram2_run0 : Option (Grid 12) := box13172_0_gram2_run0Rows.map Grid.ofRows
private theorem box13172_0_gram2_run0_eq : (box13172_0_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7)) = box13172_0_gram2_run0 := by decide +kernel

private theorem box13172_0_gram2_run : box13172_0_gram1_left.bind (run row13172Orientation.signs 3 0x875363a753a7) = box13172_0_gram2_run0 :=
  box13172_0_gram2_run0_eq

private def box13172_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram2_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box13172_0_gram2_left : Option (Grid 12) := box13172_0_gram2_leftRows.map Grid.ofRows
private theorem box13172_0_gram2_left_eq : splitChild? row13172Orientation.signs box13172_0_gram2_run0 0 0 3 4 (61246738316794) false = box13172_0_gram2_left := by decide +kernel

private def box13172_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram2_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box13172_0_gram2_right : Option (Grid 12) := box13172_0_gram2_rightRows.map Grid.ofRows
private theorem box13172_0_gram2_right_eq : splitChild? row13172Orientation.signs box13172_0_gram2_run0 0 0 3 4 (61246738316794) true = box13172_0_gram2_right := by decide +kernel

private def box13172_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram2_left.bind (run row13172Orientation.signs 24 0xb7a2b752a2717241217042a6b296a2969286b25482545483847387537043a27142717021213053743274548384734031))).map Grid.toRows)
private def box13172_0_gram3_run0 : Option (Grid 12) := box13172_0_gram3_run0Rows.map Grid.ofRows
private theorem box13172_0_gram3_run0_eq : (box13172_0_gram2_left.bind (run row13172Orientation.signs 24 0xb7a2b752a2717241217042a6b296a2969286b25482545483847387537043a27142717021213053743274548384734031)) = box13172_0_gram3_run0 := by decide +kernel

private theorem box13172_0_gram3_run : box13172_0_gram2_left.bind (run row13172Orientation.signs 24 0xb7a2b752a2717241217042a6b296a2969286b25482545483847387537043a27142717021213053743274548384734031) = box13172_0_gram3_run0 :=
  box13172_0_gram3_run0_eq

def box13172_0_gram3 : Tree 12 := .close 24 0xb7a2b752a2717241217042a6b296a2969286b25482545483847387537043a27142717021213053743274548384734031
private theorem box13172_0_gram3_checked : box13172_0_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_0_gram3_run (by decide +kernel)

private def box13172_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram2_right.bind (run row13172Orientation.signs 18 0x312032a6a3942174a273324063b993b842a6a2714271b34164802170b340b14070434031))).map Grid.toRows)
private def box13172_0_gram4_run0 : Option (Grid 12) := box13172_0_gram4_run0Rows.map Grid.ofRows
private theorem box13172_0_gram4_run0_eq : (box13172_0_gram2_right.bind (run row13172Orientation.signs 18 0x312032a6a3942174a273324063b993b842a6a2714271b34164802170b340b14070434031)) = box13172_0_gram4_run0 := by decide +kernel

private theorem box13172_0_gram4_run : box13172_0_gram2_right.bind (run row13172Orientation.signs 18 0x312032a6a3942174a273324063b993b842a6a2714271b34164802170b340b14070434031) = box13172_0_gram4_run0 :=
  box13172_0_gram4_run0_eq

def box13172_0_gram4 : Tree 12 := .close 18 0x312032a6a3942174a273324063b993b842a6a2714271b34164802170b340b14070434031
private theorem box13172_0_gram4_checked : box13172_0_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box13172_0_gram4_run (by decide +kernel)

def box13172_0_gram2 : Tree 12 := .split 3 0x875363a753a7 3 4 (61246738316794) box13172_0_gram3 box13172_0_gram4
private theorem box13172_0_gram2_checked : box13172_0_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_0_gram2_run box13172_0_gram2_left_eq box13172_0_gram2_right_eq box13172_0_gram3_checked box13172_0_gram4_checked

private theorem box13172_0_gram5_run : box13172_0_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_0_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_0_gram1_right

private def box13172_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram1_right 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box13172_0_gram5_left : Option (Grid 12) := box13172_0_gram5_leftRows.map Grid.ofRows
private theorem box13172_0_gram5_left_eq : splitChild? row13172Orientation.signs box13172_0_gram1_right 0 0 3 4 (61246738316794) false = box13172_0_gram5_left := by decide +kernel

private def box13172_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_0_gram1_right 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box13172_0_gram5_right : Option (Grid 12) := box13172_0_gram5_rightRows.map Grid.ofRows
private theorem box13172_0_gram5_right_eq : splitChild? row13172Orientation.signs box13172_0_gram1_right 0 0 3 4 (61246738316794) true = box13172_0_gram5_right := by decide +kernel

private def box13172_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram5_left.bind (run row13172Orientation.signs 9 0x74212130321042a632a4a271427121303274))).map Grid.toRows)
private def box13172_0_gram6_run0 : Option (Grid 12) := box13172_0_gram6_run0Rows.map Grid.ofRows
private theorem box13172_0_gram6_run0_eq : (box13172_0_gram5_left.bind (run row13172Orientation.signs 9 0x74212130321042a632a4a271427121303274)) = box13172_0_gram6_run0 := by decide +kernel

private theorem box13172_0_gram6_run : box13172_0_gram5_left.bind (run row13172Orientation.signs 9 0x74212130321042a632a4a271427121303274) = box13172_0_gram6_run0 :=
  box13172_0_gram6_run0_eq

def box13172_0_gram6 : Tree 12 := .close 9 0x74212130321042a632a4a271427121303274
private theorem box13172_0_gram6_checked : box13172_0_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box13172_0_gram6_run (by decide +kernel)

private def box13172_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram5_right.bind (run row13172Orientation.signs 19 0x32a663a0324063b993b8a372a2714271b341a0312170b340b140632060b8a0b47043b0414031))).map Grid.toRows)
private def box13172_0_gram7_run0 : Option (Grid 12) := box13172_0_gram7_run0Rows.map Grid.ofRows
private theorem box13172_0_gram7_run0_eq : (box13172_0_gram5_right.bind (run row13172Orientation.signs 19 0x32a663a0324063b993b8a372a2714271b341a0312170b340b140632060b8a0b47043b0414031)) = box13172_0_gram7_run0 := by decide +kernel

private theorem box13172_0_gram7_run : box13172_0_gram5_right.bind (run row13172Orientation.signs 19 0x32a663a0324063b993b8a372a2714271b341a0312170b340b140632060b8a0b47043b0414031) = box13172_0_gram7_run0 :=
  box13172_0_gram7_run0_eq

def box13172_0_gram7 : Tree 12 := .close 19 0x32a663a0324063b993b8a372a2714271b341a0312170b340b140632060b8a0b47043b0414031
private theorem box13172_0_gram7_checked : box13172_0_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box13172_0_gram7_run (by decide +kernel)

def box13172_0_gram5 : Tree 12 := .split 0 0x0 3 4 (61246738316794) box13172_0_gram6 box13172_0_gram7
private theorem box13172_0_gram5_checked : box13172_0_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_0_gram5_run box13172_0_gram5_left_eq box13172_0_gram5_right_eq box13172_0_gram6_checked box13172_0_gram7_checked

def box13172_0_gram1 : Tree 12 := .split 1 0xa574 3 10 (-110931420592447) box13172_0_gram2 box13172_0_gram5
private theorem box13172_0_gram1_checked : box13172_0_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_0_gram1_run box13172_0_gram1_left_eq box13172_0_gram1_right_eq box13172_0_gram2_checked box13172_0_gram5_checked

private def box13172_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_0_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_0_gram8_run0 : Option (Grid 12) := box13172_0_gram8_run0Rows.map Grid.ofRows
private theorem box13172_0_gram8_run0_eq : (box13172_0_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_0_gram8_run0 := by decide +kernel

private theorem box13172_0_gram8_run : box13172_0_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_0_gram8_run0 :=
  box13172_0_gram8_run0_eq

def box13172_0_gram8 : Tree 12 := .close 1 0x3041
private theorem box13172_0_gram8_checked : box13172_0_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_0_gram8_run (by decide +kernel)

def box13172_0_gram0 : Tree 12 := .split 12 0x42b5b2969286b086213086b964b942a7a9b6a276b0853270 3 4 (108883598559678) box13172_0_gram1 box13172_0_gram8
private theorem box13172_0_gram0_checked : box13172_0_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_0_start = true :=
  Tree.checkToFrom_split_eq box13172_0_gram0_run box13172_0_gram0_left_eq box13172_0_gram0_right_eq box13172_0_gram1_checked box13172_0_gram8_checked

def box13172_0 : CoherenceTree 12 := .box box13172_0_gram0

theorem box13172_0_checked : box13172_0.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13172_0_gram0)
    box13172_0_start_eq box13172_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
