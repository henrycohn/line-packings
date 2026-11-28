module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22837_9_start : Option (Grid 12) := box22837_9_startRows.map Grid.ofRows
private theorem box22837_9_start_eq : (some (angleStart row22837Pattern row22837Cuts (209329421742506, 209698857649439))) = box22837_9_start := by decide +kernel

private def box22837_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_start.bind (run row22837Orientation.signs 16 0xb4a15371b17571a4a1845031502121303210a587a18721538571537185312130))).map Grid.toRows)
private def box22837_9_gram0_run0 : Option (Grid 12) := box22837_9_gram0_run0Rows.map Grid.ofRows
private theorem box22837_9_gram0_run0_eq : (box22837_9_start.bind (run row22837Orientation.signs 16 0xb4a15371b17571a4a1845031502121303210a587a18721538571537185312130)) = box22837_9_gram0_run0 := by decide +kernel

private theorem box22837_9_gram0_run : box22837_9_start.bind (run row22837Orientation.signs 16 0xb4a15371b17571a4a1845031502121303210a587a18721538571537185312130) = box22837_9_gram0_run0 :=
  box22837_9_gram0_run0_eq

private def box22837_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram0_run0 0 0 3 4 (117654378005927) false).map Grid.toRows)
private def box22837_9_gram0_left : Option (Grid 12) := box22837_9_gram0_leftRows.map Grid.ofRows
private theorem box22837_9_gram0_left_eq : splitChild? row22837Orientation.signs box22837_9_gram0_run0 0 0 3 4 (117654378005927) false = box22837_9_gram0_left := by decide +kernel

private def box22837_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram0_run0 0 0 3 4 (117654378005927) true).map Grid.toRows)
private def box22837_9_gram0_right : Option (Grid 12) := box22837_9_gram0_rightRows.map Grid.ofRows
private theorem box22837_9_gram0_right_eq : splitChild? row22837Orientation.signs box22837_9_gram0_run0 0 0 3 4 (117654378005927) true = box22837_9_gram0_right := by decide +kernel

private def box22837_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram0_left.bind (run row22837Orientation.signs 19 0xa05164903210215340312130321085742153435180512130321054872153a541854154313210))).map Grid.toRows)
private def box22837_9_gram1_run0 : Option (Grid 12) := box22837_9_gram1_run0Rows.map Grid.ofRows
private theorem box22837_9_gram1_run0_eq : (box22837_9_gram0_left.bind (run row22837Orientation.signs 19 0xa05164903210215340312130321085742153435180512130321054872153a541854154313210)) = box22837_9_gram1_run0 := by decide +kernel

private theorem box22837_9_gram1_run : box22837_9_gram0_left.bind (run row22837Orientation.signs 19 0xa05164903210215340312130321085742153435180512130321054872153a541854154313210) = box22837_9_gram1_run0 :=
  box22837_9_gram1_run0_eq

private def box22837_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram1_run0 0 0 3 4 (96631277045953) false).map Grid.toRows)
private def box22837_9_gram1_left : Option (Grid 12) := box22837_9_gram1_leftRows.map Grid.ofRows
private theorem box22837_9_gram1_left_eq : splitChild? row22837Orientation.signs box22837_9_gram1_run0 0 0 3 4 (96631277045953) false = box22837_9_gram1_left := by decide +kernel

private def box22837_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram1_run0 0 0 3 4 (96631277045953) true).map Grid.toRows)
private def box22837_9_gram1_right : Option (Grid 12) := box22837_9_gram1_rightRows.map Grid.ofRows
private theorem box22837_9_gram1_right_eq : splitChild? row22837Orientation.signs box22837_9_gram1_run0 0 0 3 4 (96631277045953) true = box22837_9_gram1_right := by decide +kernel

private def box22837_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram1_left.bind (run row22837Orientation.signs 1 0x8543))).map Grid.toRows)
private def box22837_9_gram2_run0 : Option (Grid 12) := box22837_9_gram2_run0Rows.map Grid.ofRows
private theorem box22837_9_gram2_run0_eq : (box22837_9_gram1_left.bind (run row22837Orientation.signs 1 0x8543)) = box22837_9_gram2_run0 := by decide +kernel

private theorem box22837_9_gram2_run : box22837_9_gram1_left.bind (run row22837Orientation.signs 1 0x8543) = box22837_9_gram2_run0 :=
  box22837_9_gram2_run0_eq

def box22837_9_gram2 : Tree 12 := .close 1 0x8543
private theorem box22837_9_gram2_checked : box22837_9_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box22837_9_gram2_run (by decide +kernel)

private def box22837_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram1_right.bind (run row22837Orientation.signs 32 0xb4a5b465a58465848674857454838543a562a652765286ba65ba5487a6b57584857465a2a53254815371a5418541a3416490a64071a4a184a084814390434031))).map Grid.toRows)
private def box22837_9_gram3_run0 : Option (Grid 12) := box22837_9_gram3_run0Rows.map Grid.ofRows
private theorem box22837_9_gram3_run0_eq : (box22837_9_gram1_right.bind (run row22837Orientation.signs 32 0xb4a5b465a58465848674857454838543a562a652765286ba65ba5487a6b57584857465a2a53254815371a5418541a3416490a64071a4a184a084814390434031)) = box22837_9_gram3_run0 := by decide +kernel

private theorem box22837_9_gram3_run : box22837_9_gram1_right.bind (run row22837Orientation.signs 32 0xb4a5b465a58465848674857454838543a562a652765286ba65ba5487a6b57584857465a2a53254815371a5418541a3416490a64071a4a184a084814390434031) = box22837_9_gram3_run0 :=
  box22837_9_gram3_run0_eq

def box22837_9_gram3 : Tree 12 := .close 32 0xb4a5b465a58465848674857454838543a562a652765286ba65ba5487a6b57584857465a2a53254815371a5418541a3416490a64071a4a184a084814390434031
private theorem box22837_9_gram3_checked : box22837_9_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box22837_9_gram3_run (by decide +kernel)

def box22837_9_gram1 : Tree 12 := .split 19 0xa05164903210215340312130321085742153435180512130321054872153a541854154313210 3 4 (96631277045953) box22837_9_gram2 box22837_9_gram3
private theorem box22837_9_gram1_checked : box22837_9_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22837_9_gram1_run box22837_9_gram1_left_eq box22837_9_gram1_right_eq box22837_9_gram2_checked box22837_9_gram3_checked

private def box22837_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram0_right.bind (run row22837Orientation.signs 9 0x32102153213032102153213032102153a051))).map Grid.toRows)
private def box22837_9_gram4_run0 : Option (Grid 12) := box22837_9_gram4_run0Rows.map Grid.ofRows
private theorem box22837_9_gram4_run0_eq : (box22837_9_gram0_right.bind (run row22837Orientation.signs 9 0x32102153213032102153213032102153a051)) = box22837_9_gram4_run0 := by decide +kernel

private theorem box22837_9_gram4_run : box22837_9_gram0_right.bind (run row22837Orientation.signs 9 0x32102153213032102153213032102153a051) = box22837_9_gram4_run0 :=
  box22837_9_gram4_run0_eq

private def box22837_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram4_run0 0 0 3 4 (139489378011393) false).map Grid.toRows)
private def box22837_9_gram4_left : Option (Grid 12) := box22837_9_gram4_leftRows.map Grid.ofRows
private theorem box22837_9_gram4_left_eq : splitChild? row22837Orientation.signs box22837_9_gram4_run0 0 0 3 4 (139489378011393) false = box22837_9_gram4_left := by decide +kernel

private def box22837_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram4_run0 0 0 3 4 (139489378011393) true).map Grid.toRows)
private def box22837_9_gram4_right : Option (Grid 12) := box22837_9_gram4_rightRows.map Grid.ofRows
private theorem box22837_9_gram4_right_eq : splitChild? row22837Orientation.signs box22837_9_gram4_run0 0 0 3 4 (139489378011393) true = box22837_9_gram4_right := by decide +kernel

private def box22837_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram4_left.bind (run row22837Orientation.signs 25 0xb054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b9a6b051a640b175a674753264907384a0849043804354314031))).map Grid.toRows)
private def box22837_9_gram5_run0 : Option (Grid 12) := box22837_9_gram5_run0Rows.map Grid.ofRows
private theorem box22837_9_gram5_run0_eq : (box22837_9_gram4_left.bind (run row22837Orientation.signs 25 0xb054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b9a6b051a640b175a674753264907384a0849043804354314031)) = box22837_9_gram5_run0 := by decide +kernel

private theorem box22837_9_gram5_run : box22837_9_gram4_left.bind (run row22837Orientation.signs 25 0xb054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b9a6b051a640b175a674753264907384a0849043804354314031) = box22837_9_gram5_run0 :=
  box22837_9_gram5_run0_eq

private def box22837_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram5_run0 0 0 3 4 (128571878008660) false).map Grid.toRows)
private def box22837_9_gram5_left : Option (Grid 12) := box22837_9_gram5_leftRows.map Grid.ofRows
private theorem box22837_9_gram5_left_eq : splitChild? row22837Orientation.signs box22837_9_gram5_run0 0 0 3 4 (128571878008660) false = box22837_9_gram5_left := by decide +kernel

private def box22837_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_9_gram5_run0 0 0 3 4 (128571878008660) true).map Grid.toRows)
private def box22837_9_gram5_right : Option (Grid 12) := box22837_9_gram5_rightRows.map Grid.ofRows
private theorem box22837_9_gram5_right_eq : splitChild? row22837Orientation.signs box22837_9_gram5_run0 0 0 3 4 (128571878008660) true = box22837_9_gram5_right := by decide +kernel

private def box22837_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram5_left.bind (run row22837Orientation.signs 32 0xa0b6b064b0a3b043a0626052b4a0a64065bab3a9a9b6b9a6b096a6b5b375b05465a26052b341b9a0b4a0a6906490a940654065baa084b05490438043a532a541a34154314031b4a0))).map Grid.toRows)
private def box22837_9_gram6_run0 : Option (Grid 12) := box22837_9_gram6_run0Rows.map Grid.ofRows
private theorem box22837_9_gram6_run0_eq : (box22837_9_gram5_left.bind (run row22837Orientation.signs 32 0xa0b6b064b0a3b043a0626052b4a0a64065bab3a9a9b6b9a6b096a6b5b375b05465a26052b341b9a0b4a0a6906490a940654065baa084b05490438043a532a541a34154314031b4a0)) = box22837_9_gram6_run0 := by decide +kernel

private def box22837_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram6_run0.bind (run row22837Orientation.signs 4 0xa0b6b064b0a3b043))).map Grid.toRows)
private def box22837_9_gram6_run32 : Option (Grid 12) := box22837_9_gram6_run32Rows.map Grid.ofRows
private theorem box22837_9_gram6_run32_eq : (box22837_9_gram6_run0.bind (run row22837Orientation.signs 4 0xa0b6b064b0a3b043)) = box22837_9_gram6_run32 := by decide +kernel

private theorem box22837_9_gram6_run : box22837_9_gram5_left.bind (run row22837Orientation.signs 36 0xa0b6b064b0a3b043a0626052b4a0a64065bab3a9a9b6b9a6b096a6b5b375b05465a26052b341b9a0b4a0a6906490a940654065baa084b05490438043a532a541a34154314031b4a0) = box22837_9_gram6_run32 :=
  run_from_eq row22837Orientation.signs 32 4 0xa0b6b064b0a3b043a0626052b4a0a64065bab3a9a9b6b9a6b096a6b5b375b05465a26052b341b9a0b4a0a6906490a940654065baa084b05490438043a532a541a34154314031b4a0 box22837_9_gram6_run0_eq (box22837_9_gram6_run32_eq)

def box22837_9_gram6 : Tree 12 := .close 36 0xa0b6b064b0a3b043a0626052b4a0a64065bab3a9a9b6b9a6b096a6b5b375b05465a26052b341b9a0b4a0a6906490a940654065baa084b05490438043a532a541a34154314031b4a0
private theorem box22837_9_gram6_checked : box22837_9_gram6.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box22837_9_gram6_run (by decide +kernel)

private def box22837_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram5_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_9_gram7_run0 : Option (Grid 12) := box22837_9_gram7_run0Rows.map Grid.ofRows
private theorem box22837_9_gram7_run0_eq : (box22837_9_gram5_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_9_gram7_run0 := by decide +kernel

private theorem box22837_9_gram7_run : box22837_9_gram5_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_9_gram7_run0 :=
  box22837_9_gram7_run0_eq

def box22837_9_gram7 : Tree 12 := .close 1 0x8043
private theorem box22837_9_gram7_checked : box22837_9_gram7.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box22837_9_gram7_run (by decide +kernel)

def box22837_9_gram5 : Tree 12 := .split 25 0xb054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b054b4a0b9a6b051a640b175a674753264907384a0849043804354314031 3 4 (128571878008660) box22837_9_gram6 box22837_9_gram7
private theorem box22837_9_gram5_checked : box22837_9_gram5.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box22837_9_gram5_run box22837_9_gram5_left_eq box22837_9_gram5_right_eq box22837_9_gram6_checked box22837_9_gram7_checked

private def box22837_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_9_gram4_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_9_gram8_run0 : Option (Grid 12) := box22837_9_gram8_run0Rows.map Grid.ofRows
private theorem box22837_9_gram8_run0_eq : (box22837_9_gram4_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_9_gram8_run0 := by decide +kernel

private theorem box22837_9_gram8_run : box22837_9_gram4_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_9_gram8_run0 :=
  box22837_9_gram8_run0_eq

def box22837_9_gram8 : Tree 12 := .close 1 0x8043
private theorem box22837_9_gram8_checked : box22837_9_gram8.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box22837_9_gram8_run (by decide +kernel)

def box22837_9_gram4 : Tree 12 := .split 9 0x32102153213032102153213032102153a051 3 4 (139489378011393) box22837_9_gram5 box22837_9_gram8
private theorem box22837_9_gram4_checked : box22837_9_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_9_gram4_run box22837_9_gram4_left_eq box22837_9_gram4_right_eq box22837_9_gram5_checked box22837_9_gram8_checked

def box22837_9_gram0 : Tree 12 := .split 16 0xb4a15371b17571a4a1845031502121303210a587a18721538571537185312130 3 4 (117654378005927) box22837_9_gram1 box22837_9_gram4
private theorem box22837_9_gram0_checked : box22837_9_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_9_start = true :=
  Tree.checkToFrom_split_eq box22837_9_gram0_run box22837_9_gram0_left_eq box22837_9_gram0_right_eq box22837_9_gram1_checked box22837_9_gram4_checked

def box22837_9 : CoherenceTree 12 := .box box22837_9_gram0

theorem box22837_9_checked : box22837_9.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22837_9_gram0)
    box22837_9_start_eq box22837_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
