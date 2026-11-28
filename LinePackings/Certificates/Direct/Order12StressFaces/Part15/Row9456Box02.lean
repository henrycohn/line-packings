module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box9456_2_start : Option (Grid 12) := box9456_2_startRows.map Grid.ofRows
private theorem box9456_2_start_eq : (some (angleStart row9456Pattern row9456Cuts (204896190859312, 205265626766245))) = box9456_2_start := by decide +kernel

private def box9456_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_start.bind (run row9456Orientation.signs 7 0x3210729496748793908390422140))).map Grid.toRows)
private def box9456_2_gram0_run0 : Option (Grid 12) := box9456_2_gram0_run0Rows.map Grid.ofRows
private theorem box9456_2_gram0_run0_eq : (box9456_2_start.bind (run row9456Orientation.signs 7 0x3210729496748793908390422140)) = box9456_2_gram0_run0 := by decide +kernel

private theorem box9456_2_gram0_run : box9456_2_start.bind (run row9456Orientation.signs 7 0x3210729496748793908390422140) = box9456_2_gram0_run0 :=
  box9456_2_gram0_run0_eq

private def box9456_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram0_run0 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box9456_2_gram0_left : Option (Grid 12) := box9456_2_gram0_leftRows.map Grid.ofRows
private theorem box9456_2_gram0_left_eq : splitChild? row9456Orientation.signs box9456_2_gram0_run0 0 0 5 6 (111046945961443) false = box9456_2_gram0_left := by decide +kernel

private def box9456_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram0_run0 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box9456_2_gram0_right : Option (Grid 12) := box9456_2_gram0_rightRows.map Grid.ofRows
private theorem box9456_2_gram0_right_eq : splitChild? row9456Orientation.signs box9456_2_gram0_run0 0 0 5 6 (111046945961443) true = box9456_2_gram0_right := by decide +kernel

private def box9456_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram0_left.bind (run row9456Orientation.signs 32 0x8143824121304310814340313240431076b940314380403143804310403143804310403143804310403143804310403143804310217440314380431072b6b2a5a26540314380))).map Grid.toRows)
private def box9456_2_gram1_run0 : Option (Grid 12) := box9456_2_gram1_run0Rows.map Grid.ofRows
private theorem box9456_2_gram1_run0_eq : (box9456_2_gram0_left.bind (run row9456Orientation.signs 32 0x8143824121304310814340313240431076b940314380403143804310403143804310403143804310403143804310403143804310217440314380431072b6b2a5a26540314380)) = box9456_2_gram1_run0 := by decide +kernel

private def box9456_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram1_run0.bind (run row9456Orientation.signs 3 0x814382412130))).map Grid.toRows)
private def box9456_2_gram1_run32 : Option (Grid 12) := box9456_2_gram1_run32Rows.map Grid.ofRows
private theorem box9456_2_gram1_run32_eq : (box9456_2_gram1_run0.bind (run row9456Orientation.signs 3 0x814382412130)) = box9456_2_gram1_run32 := by decide +kernel

private theorem box9456_2_gram1_run : box9456_2_gram0_left.bind (run row9456Orientation.signs 35 0x8143824121304310814340313240431076b940314380403143804310403143804310403143804310403143804310403143804310217440314380431072b6b2a5a26540314380) = box9456_2_gram1_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x8143824121304310814340313240431076b940314380403143804310403143804310403143804310403143804310403143804310217440314380431072b6b2a5a26540314380 box9456_2_gram1_run0_eq (box9456_2_gram1_run32_eq)

private def box9456_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram1_run32 0 0 6 9 (-109722042123727) false).map Grid.toRows)
private def box9456_2_gram1_left : Option (Grid 12) := box9456_2_gram1_leftRows.map Grid.ofRows
private theorem box9456_2_gram1_left_eq : splitChild? row9456Orientation.signs box9456_2_gram1_run32 0 0 6 9 (-109722042123727) false = box9456_2_gram1_left := by decide +kernel

private def box9456_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram1_run32 0 0 6 9 (-109722042123727) true).map Grid.toRows)
private def box9456_2_gram1_right : Option (Grid 12) := box9456_2_gram1_rightRows.map Grid.ofRows
private theorem box9456_2_gram1_right_eq : splitChild? row9456Orientation.signs box9456_2_gram1_run32 0 0 6 9 (-109722042123727) true = box9456_2_gram1_right := by decide +kernel

private def box9456_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_2_gram2_run0 : Option (Grid 12) := box9456_2_gram2_run0Rows.map Grid.ofRows
private theorem box9456_2_gram2_run0_eq : (box9456_2_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_2_gram2_run0 := by decide +kernel

private theorem box9456_2_gram2_run : box9456_2_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_2_gram2_run0 :=
  box9456_2_gram2_run0_eq

def box9456_2_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_2_gram2_checked : box9456_2_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_2_gram2_run (by decide +kernel)

private def box9456_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram1_right.bind (run row9456Orientation.signs 32 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073814370434382703286717261724140314321438082402130321076b9938721849674879381438241403143212130321093872184876476b974b982a6b4968694))).map Grid.toRows)
private def box9456_2_gram3_run0 : Option (Grid 12) := box9456_2_gram3_run0Rows.map Grid.ofRows
private theorem box9456_2_gram3_run0_eq : (box9456_2_gram1_right.bind (run row9456Orientation.signs 32 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073814370434382703286717261724140314321438082402130321076b9938721849674879381438241403143212130321093872184876476b974b982a6b4968694)) = box9456_2_gram3_run0 := by decide +kernel

private def box9456_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram3_run0.bind (run row9456Orientation.signs 27 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073))).map Grid.toRows)
private def box9456_2_gram3_run32 : Option (Grid 12) := box9456_2_gram3_run32Rows.map Grid.ofRows
private theorem box9456_2_gram3_run32_eq : (box9456_2_gram3_run0.bind (run row9456Orientation.signs 27 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073)) = box9456_2_gram3_run32 := by decide +kernel

private theorem box9456_2_gram3_run : box9456_2_gram1_right.bind (run row9456Orientation.signs 59 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073814370434382703286717261724140314321438082402130321076b9938721849674879381438241403143212130321093872184876476b974b982a6b4968694) = box9456_2_gram3_run32 :=
  run_from_eq row9456Orientation.signs 32 27 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073814370434382703286717261724140314321438082402130321076b9938721849674879381438241403143212130321093872184876476b974b982a6b4968694 box9456_2_gram3_run0_eq (box9456_2_gram3_run32_eq)

def box9456_2_gram3 : Tree 12 := .close 59 0x824082baa2b882a6b276b864b8737243408287428642b342b432724143214280824021303210b397938782a6b2762184876487938073814370434382703286717261724140314321438082402130321076b9938721849674879381438241403143212130321093872184876476b974b982a6b4968694
private theorem box9456_2_gram3_checked : box9456_2_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box9456_2_gram3_run (by decide +kernel)

def box9456_2_gram1 : Tree 12 := .split 35 0x8143824121304310814340313240431076b940314380403143804310403143804310403143804310403143804310403143804310217440314380431072b6b2a5a26540314380 6 9 (-109722042123727) box9456_2_gram2 box9456_2_gram3
private theorem box9456_2_gram1_checked : box9456_2_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_2_gram1_run box9456_2_gram1_left_eq box9456_2_gram1_right_eq box9456_2_gram2_checked box9456_2_gram3_checked

private def box9456_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram0_right.bind (run row9456Orientation.signs 32 0x9387213087b9b8648671403132404310879381434031438043109387b09440314380431087b9b8648671403143804310403143804310b89781434031438043108793403143804310938740314380431040314380431076b996b5b46540314380))).map Grid.toRows)
private def box9456_2_gram4_run0 : Option (Grid 12) := box9456_2_gram4_run0Rows.map Grid.ofRows
private theorem box9456_2_gram4_run0_eq : (box9456_2_gram0_right.bind (run row9456Orientation.signs 32 0x9387213087b9b8648671403132404310879381434031438043109387b09440314380431087b9b8648671403143804310403143804310b89781434031438043108793403143804310938740314380431040314380431076b996b5b46540314380)) = box9456_2_gram4_run0 := by decide +kernel

private def box9456_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram4_run0.bind (run row9456Orientation.signs 16 0x9387213087b9b8648671403132404310879381434031438043109387b0944031))).map Grid.toRows)
private def box9456_2_gram4_run32 : Option (Grid 12) := box9456_2_gram4_run32Rows.map Grid.ofRows
private theorem box9456_2_gram4_run32_eq : (box9456_2_gram4_run0.bind (run row9456Orientation.signs 16 0x9387213087b9b8648671403132404310879381434031438043109387b0944031)) = box9456_2_gram4_run32 := by decide +kernel

private theorem box9456_2_gram4_run : box9456_2_gram0_right.bind (run row9456Orientation.signs 48 0x9387213087b9b8648671403132404310879381434031438043109387b09440314380431087b9b8648671403143804310403143804310b89781434031438043108793403143804310938740314380431040314380431076b996b5b46540314380) = box9456_2_gram4_run32 :=
  run_from_eq row9456Orientation.signs 32 16 0x9387213087b9b8648671403132404310879381434031438043109387b09440314380431087b9b8648671403143804310403143804310b89781434031438043108793403143804310938740314380431040314380431076b996b5b46540314380 box9456_2_gram4_run0_eq (box9456_2_gram4_run32_eq)

private def box9456_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram4_run32 0 0 6 9 (-105298283751233) false).map Grid.toRows)
private def box9456_2_gram4_left : Option (Grid 12) := box9456_2_gram4_leftRows.map Grid.ofRows
private theorem box9456_2_gram4_left_eq : splitChild? row9456Orientation.signs box9456_2_gram4_run32 0 0 6 9 (-105298283751233) false = box9456_2_gram4_left := by decide +kernel

private def box9456_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_2_gram4_run32 0 0 6 9 (-105298283751233) true).map Grid.toRows)
private def box9456_2_gram4_right : Option (Grid 12) := box9456_2_gram4_rightRows.map Grid.ofRows
private theorem box9456_2_gram4_right_eq : splitChild? row9456Orientation.signs box9456_2_gram4_run32 0 0 6 9 (-105298283751233) true = box9456_2_gram4_right := by decide +kernel

private def box9456_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram4_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_2_gram5_run0 : Option (Grid 12) := box9456_2_gram5_run0Rows.map Grid.ofRows
private theorem box9456_2_gram5_run0_eq : (box9456_2_gram4_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_2_gram5_run0 := by decide +kernel

private theorem box9456_2_gram5_run : box9456_2_gram4_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_2_gram5_run0 :=
  box9456_2_gram5_run0_eq

def box9456_2_gram5 : Tree 12 := .close 1 0x9065
private theorem box9456_2_gram5_checked : box9456_2_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box9456_2_gram5_run (by decide +kernel)

private def box9456_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram4_right.bind (run row9456Orientation.signs 32 0x86a5657486547541859054805460512085ba60989085b8645164506260526542504290415480b85085bab897b496917660849674b8648764506276b974b9609885a6b49686948793))).map Grid.toRows)
private def box9456_2_gram6_run0 : Option (Grid 12) := box9456_2_gram6_run0Rows.map Grid.ofRows
private theorem box9456_2_gram6_run0_eq : (box9456_2_gram4_right.bind (run row9456Orientation.signs 32 0x86a5657486547541859054805460512085ba60989085b8645164506260526542504290415480b85085bab897b496917660849674b8648764506276b974b9609885a6b49686948793)) = box9456_2_gram6_run0 := by decide +kernel

private def box9456_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_2_gram6_run0.bind (run row9456Orientation.signs 4 0x86a5657486547541))).map Grid.toRows)
private def box9456_2_gram6_run32 : Option (Grid 12) := box9456_2_gram6_run32Rows.map Grid.ofRows
private theorem box9456_2_gram6_run32_eq : (box9456_2_gram6_run0.bind (run row9456Orientation.signs 4 0x86a5657486547541)) = box9456_2_gram6_run32 := by decide +kernel

private theorem box9456_2_gram6_run : box9456_2_gram4_right.bind (run row9456Orientation.signs 36 0x86a5657486547541859054805460512085ba60989085b8645164506260526542504290415480b85085bab897b496917660849674b8648764506276b974b9609885a6b49686948793) = box9456_2_gram6_run32 :=
  run_from_eq row9456Orientation.signs 32 4 0x86a5657486547541859054805460512085ba60989085b8645164506260526542504290415480b85085bab897b496917660849674b8648764506276b974b9609885a6b49686948793 box9456_2_gram6_run0_eq (box9456_2_gram6_run32_eq)

def box9456_2_gram6 : Tree 12 := .close 36 0x86a5657486547541859054805460512085ba60989085b8645164506260526542504290415480b85085bab897b496917660849674b8648764506276b974b9609885a6b49686948793
private theorem box9456_2_gram6_checked : box9456_2_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box9456_2_gram6_run (by decide +kernel)

def box9456_2_gram4 : Tree 12 := .split 48 0x9387213087b9b8648671403132404310879381434031438043109387b09440314380431087b9b8648671403143804310403143804310b89781434031438043108793403143804310938740314380431040314380431076b996b5b46540314380 6 9 (-105298283751233) box9456_2_gram5 box9456_2_gram6
private theorem box9456_2_gram4_checked : box9456_2_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_2_gram4_run box9456_2_gram4_left_eq box9456_2_gram4_right_eq box9456_2_gram5_checked box9456_2_gram6_checked

def box9456_2_gram0 : Tree 12 := .split 7 0x3210729496748793908390422140 5 6 (111046945961443) box9456_2_gram1 box9456_2_gram4
private theorem box9456_2_gram0_checked : box9456_2_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_2_start = true :=
  Tree.checkToFrom_split_eq box9456_2_gram0_run box9456_2_gram0_left_eq box9456_2_gram0_right_eq box9456_2_gram1_checked box9456_2_gram4_checked

def box9456_2 : CoherenceTree 12 := .box box9456_2_gram0

theorem box9456_2_checked : box9456_2.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box9456_2_gram0)
    box9456_2_start_eq box9456_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
