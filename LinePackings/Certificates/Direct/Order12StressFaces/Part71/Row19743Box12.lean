module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box19743_12_start : Option (Grid 12) := box19743_12_startRows.map Grid.ofRows
private theorem box19743_12_start_eq : (some (angleStart row19743Pattern row19743Cuts (208221114021707, 209698857649439))) = box19743_12_start := by decide +kernel

private def box19743_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_start.bind (run row19743Orientation.signs 32 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130321042a5a26595a4a984b38493849184b493849381932153a9435431213032104398a38663752175b384938491849084b4938493908398434381814021303210))).map Grid.toRows)
private def box19743_12_gram0_run0 : Option (Grid 12) := box19743_12_gram0_run0Rows.map Grid.ofRows
private theorem box19743_12_gram0_run0_eq : (box19743_12_start.bind (run row19743Orientation.signs 32 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130321042a5a26595a4a984b38493849184b493849381932153a9435431213032104398a38663752175b384938491849084b4938493908398434381814021303210)) = box19743_12_gram0_run0 := by decide +kernel

private def box19743_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram0_run0.bind (run row19743Orientation.signs 18 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130))).map Grid.toRows)
private def box19743_12_gram0_run32 : Option (Grid 12) := box19743_12_gram0_run32Rows.map Grid.ofRows
private theorem box19743_12_gram0_run32_eq : (box19743_12_gram0_run0.bind (run row19743Orientation.signs 18 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130)) = box19743_12_gram0_run32 := by decide +kernel

private theorem box19743_12_gram0_run : box19743_12_start.bind (run row19743Orientation.signs 50 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130321042a5a26595a4a984b38493849184b493849381932153a9435431213032104398a38663752175b384938491849084b4938493908398434381814021303210) = box19743_12_gram0_run32 :=
  run_from_eq row19743Orientation.signs 32 18 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130321042a5a26595a4a984b38493849184b493849381932153a9435431213032104398a38663752175b384938491849084b4938493908398434381814021303210 box19743_12_gram0_run0_eq (box19743_12_gram0_run32_eq)

private def box19743_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_12_gram0_run32 0 0 1 10 (106308536945665) false).map Grid.toRows)
private def box19743_12_gram0_left : Option (Grid 12) := box19743_12_gram0_leftRows.map Grid.ofRows
private theorem box19743_12_gram0_left_eq : splitChild? row19743Orientation.signs box19743_12_gram0_run32 0 0 1 10 (106308536945665) false = box19743_12_gram0_left := by decide +kernel

private def box19743_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_12_gram0_run32 0 0 1 10 (106308536945665) true).map Grid.toRows)
private def box19743_12_gram0_right : Option (Grid 12) := box19743_12_gram0_rightRows.map Grid.ofRows
private theorem box19743_12_gram0_right_eq : splitChild? row19743Orientation.signs box19743_12_gram0_run32 0 0 1 10 (106308536945665) true = box19743_12_gram0_right := by decide +kernel

private def box19743_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram0_left.bind (run row19743Orientation.signs 9 0x3240213042533240425332404253954354a1))).map Grid.toRows)
private def box19743_12_gram1_run0 : Option (Grid 12) := box19743_12_gram1_run0Rows.map Grid.ofRows
private theorem box19743_12_gram1_run0_eq : (box19743_12_gram0_left.bind (run row19743Orientation.signs 9 0x3240213042533240425332404253954354a1)) = box19743_12_gram1_run0 := by decide +kernel

private theorem box19743_12_gram1_run : box19743_12_gram0_left.bind (run row19743Orientation.signs 9 0x3240213042533240425332404253954354a1) = box19743_12_gram1_run0 :=
  box19743_12_gram1_run0_eq

private def box19743_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_12_gram1_run0 0 0 3 10 (-125027888529303) false).map Grid.toRows)
private def box19743_12_gram1_left : Option (Grid 12) := box19743_12_gram1_leftRows.map Grid.ofRows
private theorem box19743_12_gram1_left_eq : splitChild? row19743Orientation.signs box19743_12_gram1_run0 0 0 3 10 (-125027888529303) false = box19743_12_gram1_left := by decide +kernel

private def box19743_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_12_gram1_run0 0 0 3 10 (-125027888529303) true).map Grid.toRows)
private def box19743_12_gram1_right : Option (Grid 12) := box19743_12_gram1_rightRows.map Grid.ofRows
private theorem box19743_12_gram1_right_eq : splitChild? row19743Orientation.signs box19743_12_gram1_run0 0 0 3 10 (-125027888529303) true = box19743_12_gram1_right := by decide +kernel

private def box19743_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram1_left.bind (run row19743Orientation.signs 32 0x605260426032324064b9659742939653925342535362634295325021324064b992b692b396534253b24353626342324064b9425332406384425396ba64baba9895a454a3a943))).map Grid.toRows)
private def box19743_12_gram2_run0 : Option (Grid 12) := box19743_12_gram2_run0Rows.map Grid.ofRows
private theorem box19743_12_gram2_run0_eq : (box19743_12_gram1_left.bind (run row19743Orientation.signs 32 0x605260426032324064b9659742939653925342535362634295325021324064b992b692b396534253b24353626342324064b9425332406384425396ba64baba9895a454a3a943)) = box19743_12_gram2_run0 := by decide +kernel

private def box19743_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram2_run0.bind (run row19743Orientation.signs 3 0x605260426032))).map Grid.toRows)
private def box19743_12_gram2_run32 : Option (Grid 12) := box19743_12_gram2_run32Rows.map Grid.ofRows
private theorem box19743_12_gram2_run32_eq : (box19743_12_gram2_run0.bind (run row19743Orientation.signs 3 0x605260426032)) = box19743_12_gram2_run32 := by decide +kernel

private theorem box19743_12_gram2_run : box19743_12_gram1_left.bind (run row19743Orientation.signs 35 0x605260426032324064b9659742939653925342535362634295325021324064b992b692b396534253b24353626342324064b9425332406384425396ba64baba9895a454a3a943) = box19743_12_gram2_run32 :=
  run_from_eq row19743Orientation.signs 32 3 0x605260426032324064b9659742939653925342535362634295325021324064b992b692b396534253b24353626342324064b9425332406384425396ba64baba9895a454a3a943 box19743_12_gram2_run0_eq (box19743_12_gram2_run32_eq)

def box19743_12_gram2 : Tree 12 := .close 35 0x605260426032324064b9659742939653925342535362634295325021324064b992b692b396534253b24353626342324064b9425332406384425396ba64baba9895a454a3a943
private theorem box19743_12_gram2_checked : box19743_12_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box19743_12_gram2_run (by decide +kernel)

private def box19743_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram1_right.bind (run row19743Orientation.signs 7 0x2153536263a863a76597968787a3))).map Grid.toRows)
private def box19743_12_gram3_run0 : Option (Grid 12) := box19743_12_gram3_run0Rows.map Grid.ofRows
private theorem box19743_12_gram3_run0_eq : (box19743_12_gram1_right.bind (run row19743Orientation.signs 7 0x2153536263a863a76597968787a3)) = box19743_12_gram3_run0 := by decide +kernel

private theorem box19743_12_gram3_run : box19743_12_gram1_right.bind (run row19743Orientation.signs 7 0x2153536263a863a76597968787a3) = box19743_12_gram3_run0 :=
  box19743_12_gram3_run0_eq

def box19743_12_gram3 : Tree 12 := .close 7 0x2153536263a863a76597968787a3
private theorem box19743_12_gram3_checked : box19743_12_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_12_gram3_run (by decide +kernel)

def box19743_12_gram1 : Tree 12 := .split 9 0x3240213042533240425332404253954354a1 3 10 (-125027888529303) box19743_12_gram2 box19743_12_gram3
private theorem box19743_12_gram1_checked : box19743_12_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_12_gram1_run box19743_12_gram1_left_eq box19743_12_gram1_right_eq box19743_12_gram2_checked box19743_12_gram3_checked

private def box19743_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_12_gram0_right.bind (run row19743Orientation.signs 25 0xa1646152653264302130321064b963a8609863a761a7a697869765979687a1946084a9838673215387a1a971a34121303210))).map Grid.toRows)
private def box19743_12_gram4_run0 : Option (Grid 12) := box19743_12_gram4_run0Rows.map Grid.ofRows
private theorem box19743_12_gram4_run0_eq : (box19743_12_gram0_right.bind (run row19743Orientation.signs 25 0xa1646152653264302130321064b963a8609863a761a7a697869765979687a1946084a9838673215387a1a971a34121303210)) = box19743_12_gram4_run0 := by decide +kernel

private theorem box19743_12_gram4_run : box19743_12_gram0_right.bind (run row19743Orientation.signs 25 0xa1646152653264302130321064b963a8609863a761a7a697869765979687a1946084a9838673215387a1a971a34121303210) = box19743_12_gram4_run0 :=
  box19743_12_gram4_run0_eq

def box19743_12_gram4 : Tree 12 := .close 25 0xa1646152653264302130321064b963a8609863a761a7a697869765979687a1946084a9838673215387a1a971a34121303210
private theorem box19743_12_gram4_checked : box19743_12_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_12_gram4_run (by decide +kernel)

def box19743_12_gram0 : Tree 12 := .split 50 0x95712130321064ba64b9b498b398439891848793b4938193215398439543904365a22130321042a5a26595a4a984b38493849184b493849381932153a9435431213032104398a38663752175b384938491849084b4938493908398434381814021303210 1 10 (106308536945665) box19743_12_gram1 box19743_12_gram4
private theorem box19743_12_gram0_checked : box19743_12_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_12_start = true :=
  Tree.checkToFrom_split_eq box19743_12_gram0_run box19743_12_gram0_left_eq box19743_12_gram0_right_eq box19743_12_gram1_checked box19743_12_gram4_checked

def box19743_12 : CoherenceTree 12 := .box box19743_12_gram0

theorem box19743_12_checked : box19743_12.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box19743_12_gram0)
    box19743_12_start_eq box19743_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
