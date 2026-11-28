module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23881_10_start : Option (Grid 12) := box23881_10_startRows.map Grid.ofRows
private theorem box23881_10_start_eq : (some (angleStart row23881Pattern row23881Cuts (207482242207841, 207851678114774))) = box23881_10_start := by decide +kernel

private def box23881_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_start.bind (run row23881Orientation.signs 3 0x213032102160))).map Grid.toRows)
private def box23881_10_gram0_run0 : Option (Grid 12) := box23881_10_gram0_run0Rows.map Grid.ofRows
private theorem box23881_10_gram0_run0_eq : (box23881_10_start.bind (run row23881Orientation.signs 3 0x213032102160)) = box23881_10_gram0_run0 := by decide +kernel

private theorem box23881_10_gram0_run : box23881_10_start.bind (run row23881Orientation.signs 3 0x213032102160) = box23881_10_gram0_run0 :=
  box23881_10_gram0_run0_eq

private def box23881_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram0_run0 0 0 1 11 (131138649542079) false).map Grid.toRows)
private def box23881_10_gram0_left : Option (Grid 12) := box23881_10_gram0_leftRows.map Grid.ofRows
private theorem box23881_10_gram0_left_eq : splitChild? row23881Orientation.signs box23881_10_gram0_run0 0 0 1 11 (131138649542079) false = box23881_10_gram0_left := by decide +kernel

private def box23881_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram0_run0 0 0 1 11 (131138649542079) true).map Grid.toRows)
private def box23881_10_gram0_right : Option (Grid 12) := box23881_10_gram0_rightRows.map Grid.ofRows
private theorem box23881_10_gram0_right_eq : splitChild? row23881Orientation.signs box23881_10_gram0_run0 0 0 1 11 (131138649542079) true = box23881_10_gram0_right := by decide +kernel

private def box23881_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram0_left.bind (run row23881Orientation.signs 19 0x205150312130321053962153635232105396635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_10_gram1_run0 : Option (Grid 12) := box23881_10_gram1_run0Rows.map Grid.ofRows
private theorem box23881_10_gram1_run0_eq : (box23881_10_gram0_left.bind (run row23881Orientation.signs 19 0x205150312130321053962153635232105396635221303210539663522130321021b521303210)) = box23881_10_gram1_run0 := by decide +kernel

private theorem box23881_10_gram1_run : box23881_10_gram0_left.bind (run row23881Orientation.signs 19 0x205150312130321053962153635232105396635221303210539663522130321021b521303210) = box23881_10_gram1_run0 :=
  box23881_10_gram1_run0_eq

def box23881_10_gram1 : Tree 12 := .close 19 0x205150312130321053962153635232105396635221303210539663522130321021b521303210
private theorem box23881_10_gram1_checked : box23881_10_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_10_gram1_run (by decide +kernel)

private def box23881_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210))).map Grid.toRows)
private def box23881_10_gram2_run0 : Option (Grid 12) := box23881_10_gram2_run0Rows.map Grid.ofRows
private theorem box23881_10_gram2_run0_eq : (box23881_10_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210)) = box23881_10_gram2_run0 := by decide +kernel

private theorem box23881_10_gram2_run : box23881_10_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210) = box23881_10_gram2_run0 :=
  box23881_10_gram2_run0_eq

private def box23881_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram2_run0 0 0 0 5 (168347139250246) false).map Grid.toRows)
private def box23881_10_gram2_left : Option (Grid 12) := box23881_10_gram2_leftRows.map Grid.ofRows
private theorem box23881_10_gram2_left_eq : splitChild? row23881Orientation.signs box23881_10_gram2_run0 0 0 0 5 (168347139250246) false = box23881_10_gram2_left := by decide +kernel

private def box23881_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram2_run0 0 0 0 5 (168347139250246) true).map Grid.toRows)
private def box23881_10_gram2_right : Option (Grid 12) := box23881_10_gram2_rightRows.map Grid.ofRows
private theorem box23881_10_gram2_right_eq : splitChild? row23881Orientation.signs box23881_10_gram2_run0 0 0 0 5 (168347139250246) true = box23881_10_gram2_right := by decide +kernel

private def box23881_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150))).map Grid.toRows)
private def box23881_10_gram3_run0 : Option (Grid 12) := box23881_10_gram3_run0Rows.map Grid.ofRows
private theorem box23881_10_gram3_run0_eq : (box23881_10_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150)) = box23881_10_gram3_run0 := by decide +kernel

private theorem box23881_10_gram3_run : box23881_10_gram2_left.bind (run row23881Orientation.signs 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150) = box23881_10_gram3_run0 :=
  box23881_10_gram3_run0_eq

def box23881_10_gram3 : Tree 12 := .close 27 0x639595626352923153219160216021303210539692659562615260529231502192609160216021306120631032106152605250212150
private theorem box23881_10_gram3_checked : box23881_10_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_10_gram3_run (by decide +kernel)

private def box23881_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram2_right.bind (run row23881Orientation.signs 5 0x21303210216063106052))).map Grid.toRows)
private def box23881_10_gram4_run0 : Option (Grid 12) := box23881_10_gram4_run0Rows.map Grid.ofRows
private theorem box23881_10_gram4_run0_eq : (box23881_10_gram2_right.bind (run row23881Orientation.signs 5 0x21303210216063106052)) = box23881_10_gram4_run0 := by decide +kernel

private theorem box23881_10_gram4_run : box23881_10_gram2_right.bind (run row23881Orientation.signs 5 0x21303210216063106052) = box23881_10_gram4_run0 :=
  box23881_10_gram4_run0_eq

private def box23881_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram4_run0 0 0 1 11 (169314380083174) false).map Grid.toRows)
private def box23881_10_gram4_left : Option (Grid 12) := box23881_10_gram4_leftRows.map Grid.ofRows
private theorem box23881_10_gram4_left_eq : splitChild? row23881Orientation.signs box23881_10_gram4_run0 0 0 1 11 (169314380083174) false = box23881_10_gram4_left := by decide +kernel

private def box23881_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram4_run0 0 0 1 11 (169314380083174) true).map Grid.toRows)
private def box23881_10_gram4_right : Option (Grid 12) := box23881_10_gram4_rightRows.map Grid.ofRows
private theorem box23881_10_gram4_right_eq : splitChild? row23881Orientation.signs box23881_10_gram4_run0 0 0 1 11 (169314380083174) true = box23881_10_gram4_right := by decide +kernel

private def box23881_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram4_left.bind (run row23881Orientation.signs 9 0x503153966310605250315396631061b5b621))).map Grid.toRows)
private def box23881_10_gram5_run0 : Option (Grid 12) := box23881_10_gram5_run0Rows.map Grid.ofRows
private theorem box23881_10_gram5_run0_eq : (box23881_10_gram4_left.bind (run row23881Orientation.signs 9 0x503153966310605250315396631061b5b621)) = box23881_10_gram5_run0 := by decide +kernel

private theorem box23881_10_gram5_run : box23881_10_gram4_left.bind (run row23881Orientation.signs 9 0x503153966310605250315396631061b5b621) = box23881_10_gram5_run0 :=
  box23881_10_gram5_run0_eq

def box23881_10_gram5 : Tree 12 := .close 9 0x503153966310605250315396631061b5b621
private theorem box23881_10_gram5_checked : box23881_10_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_10_gram5_run (by decide +kernel)

private def box23881_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram4_right.bind (run row23881Orientation.signs 10 0x6431b03164b064b5b96554b143b1b351b051b631))).map Grid.toRows)
private def box23881_10_gram6_run0 : Option (Grid 12) := box23881_10_gram6_run0Rows.map Grid.ofRows
private theorem box23881_10_gram6_run0_eq : (box23881_10_gram4_right.bind (run row23881Orientation.signs 10 0x6431b03164b064b5b96554b143b1b351b051b631)) = box23881_10_gram6_run0 := by decide +kernel

private theorem box23881_10_gram6_run : box23881_10_gram4_right.bind (run row23881Orientation.signs 10 0x6431b03164b064b5b96554b143b1b351b051b631) = box23881_10_gram6_run0 :=
  box23881_10_gram6_run0_eq

private def box23881_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram6_run0 0 0 0 5 (188099408682510) false).map Grid.toRows)
private def box23881_10_gram6_left : Option (Grid 12) := box23881_10_gram6_leftRows.map Grid.ofRows
private theorem box23881_10_gram6_left_eq : splitChild? row23881Orientation.signs box23881_10_gram6_run0 0 0 0 5 (188099408682510) false = box23881_10_gram6_left := by decide +kernel

private def box23881_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_10_gram6_run0 0 0 0 5 (188099408682510) true).map Grid.toRows)
private def box23881_10_gram6_right : Option (Grid 12) := box23881_10_gram6_rightRows.map Grid.ofRows
private theorem box23881_10_gram6_right_eq : splitChild? row23881Orientation.signs box23881_10_gram6_run0 0 0 0 5 (188099408682510) true = box23881_10_gram6_right := by decide +kernel

private def box23881_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram6_left.bind (run row23881Orientation.signs 15 0x529692b3b25332b0b960b940b253b0536052b35140515431946064505310))).map Grid.toRows)
private def box23881_10_gram7_run0 : Option (Grid 12) := box23881_10_gram7_run0Rows.map Grid.ofRows
private theorem box23881_10_gram7_run0_eq : (box23881_10_gram6_left.bind (run row23881Orientation.signs 15 0x529692b3b25332b0b960b940b253b0536052b35140515431946064505310)) = box23881_10_gram7_run0 := by decide +kernel

private theorem box23881_10_gram7_run : box23881_10_gram6_left.bind (run row23881Orientation.signs 15 0x529692b3b25332b0b960b940b253b0536052b35140515431946064505310) = box23881_10_gram7_run0 :=
  box23881_10_gram7_run0_eq

def box23881_10_gram7 : Tree 12 := .close 15 0x529692b3b25332b0b960b940b253b0536052b35140515431946064505310
private theorem box23881_10_gram7_checked : box23881_10_gram7.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box23881_10_gram7_run (by decide +kernel)

private def box23881_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_10_gram6_right.bind (run row23881Orientation.signs 7 0xb5315396631061b5b15360525310))).map Grid.toRows)
private def box23881_10_gram8_run0 : Option (Grid 12) := box23881_10_gram8_run0Rows.map Grid.ofRows
private theorem box23881_10_gram8_run0_eq : (box23881_10_gram6_right.bind (run row23881Orientation.signs 7 0xb5315396631061b5b15360525310)) = box23881_10_gram8_run0 := by decide +kernel

private theorem box23881_10_gram8_run : box23881_10_gram6_right.bind (run row23881Orientation.signs 7 0xb5315396631061b5b15360525310) = box23881_10_gram8_run0 :=
  box23881_10_gram8_run0_eq

def box23881_10_gram8 : Tree 12 := .close 7 0xb5315396631061b5b15360525310
private theorem box23881_10_gram8_checked : box23881_10_gram8.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box23881_10_gram8_run (by decide +kernel)

def box23881_10_gram6 : Tree 12 := .split 10 0x6431b03164b064b5b96554b143b1b351b051b631 0 5 (188099408682510) box23881_10_gram7 box23881_10_gram8
private theorem box23881_10_gram6_checked : box23881_10_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box23881_10_gram6_run box23881_10_gram6_left_eq box23881_10_gram6_right_eq box23881_10_gram7_checked box23881_10_gram8_checked

def box23881_10_gram4 : Tree 12 := .split 5 0x21303210216063106052 1 11 (169314380083174) box23881_10_gram5 box23881_10_gram6
private theorem box23881_10_gram4_checked : box23881_10_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_10_gram4_run box23881_10_gram4_left_eq box23881_10_gram4_right_eq box23881_10_gram5_checked box23881_10_gram6_checked

def box23881_10_gram2 : Tree 12 := .split 5 0x50212130321021303210 0 5 (168347139250246) box23881_10_gram3 box23881_10_gram4
private theorem box23881_10_gram2_checked : box23881_10_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_10_gram2_run box23881_10_gram2_left_eq box23881_10_gram2_right_eq box23881_10_gram3_checked box23881_10_gram4_checked

def box23881_10_gram0 : Tree 12 := .split 3 0x213032102160 1 11 (131138649542079) box23881_10_gram1 box23881_10_gram2
private theorem box23881_10_gram0_checked : box23881_10_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_10_start = true :=
  Tree.checkToFrom_split_eq box23881_10_gram0_run box23881_10_gram0_left_eq box23881_10_gram0_right_eq box23881_10_gram1_checked box23881_10_gram2_checked

def box23881_10 : CoherenceTree 12 := .box box23881_10_gram0

theorem box23881_10_checked : box23881_10.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23881_10_gram0)
    box23881_10_start_eq box23881_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
