module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box9456_3_start : Option (Grid 12) := box9456_3_startRows.map Grid.ofRows
private theorem box9456_3_start_eq : (some (angleStart row9456Pattern row9456Cuts (205265626766245, 205635062673177))) = box9456_3_start := by decide +kernel

private def box9456_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140))).map Grid.toRows)
private def box9456_3_gram0_run0 : Option (Grid 12) := box9456_3_gram0_run0Rows.map Grid.ofRows
private theorem box9456_3_gram0_run0_eq : (box9456_3_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140)) = box9456_3_gram0_run0 := by decide +kernel

private theorem box9456_3_gram0_run : box9456_3_start.bind (run row9456Orientation.signs 6 0x321072949674908390422140) = box9456_3_gram0_run0 :=
  box9456_3_gram0_run0_eq

private def box9456_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram0_run0 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box9456_3_gram0_left : Option (Grid 12) := box9456_3_gram0_leftRows.map Grid.ofRows
private theorem box9456_3_gram0_left_eq : splitChild? row9456Orientation.signs box9456_3_gram0_run0 0 0 5 6 (111770001300543) false = box9456_3_gram0_left := by decide +kernel

private def box9456_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram0_run0 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box9456_3_gram0_right : Option (Grid 12) := box9456_3_gram0_rightRows.map Grid.ofRows
private theorem box9456_3_gram0_right_eq : splitChild? row9456Orientation.signs box9456_3_gram0_run0 0 0 5 6 (111770001300543) true = box9456_3_gram0_right := by decide +kernel

private def box9456_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram0_left.bind (run row9456Orientation.signs 21 0x76b94031438043104031431040314380403143804310403143804310403143804310b2a5a26540314380))).map Grid.toRows)
private def box9456_3_gram1_run0 : Option (Grid 12) := box9456_3_gram1_run0Rows.map Grid.ofRows
private theorem box9456_3_gram1_run0_eq : (box9456_3_gram0_left.bind (run row9456Orientation.signs 21 0x76b94031438043104031431040314380403143804310403143804310403143804310b2a5a26540314380)) = box9456_3_gram1_run0 := by decide +kernel

private theorem box9456_3_gram1_run : box9456_3_gram0_left.bind (run row9456Orientation.signs 21 0x76b94031438043104031431040314380403143804310403143804310403143804310b2a5a26540314380) = box9456_3_gram1_run0 :=
  box9456_3_gram1_run0_eq

private def box9456_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram1_run0 0 0 6 9 (-110671564710929) false).map Grid.toRows)
private def box9456_3_gram1_left : Option (Grid 12) := box9456_3_gram1_leftRows.map Grid.ofRows
private theorem box9456_3_gram1_left_eq : splitChild? row9456Orientation.signs box9456_3_gram1_run0 0 0 6 9 (-110671564710929) false = box9456_3_gram1_left := by decide +kernel

private def box9456_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram1_run0 0 0 6 9 (-110671564710929) true).map Grid.toRows)
private def box9456_3_gram1_right : Option (Grid 12) := box9456_3_gram1_rightRows.map Grid.ofRows
private theorem box9456_3_gram1_right_eq : splitChild? row9456Orientation.signs box9456_3_gram1_run0 0 0 6 9 (-110671564710929) true = box9456_3_gram1_right := by decide +kernel

private def box9456_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_3_gram2_run0 : Option (Grid 12) := box9456_3_gram2_run0Rows.map Grid.ofRows
private theorem box9456_3_gram2_run0_eq : (box9456_3_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_3_gram2_run0 := by decide +kernel

private theorem box9456_3_gram2_run : box9456_3_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_3_gram2_run0 :=
  box9456_3_gram2_run0_eq

def box9456_3_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_3_gram2_checked : box9456_3_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_3_gram2_run (by decide +kernel)

private def box9456_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram1_right.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b974b99387b496218487938143403143218240213032109387218496748764879382412130321074b99387b496218487648241213076b982a68694814332404310))).map Grid.toRows)
private def box9456_3_gram3_run0 : Option (Grid 12) := box9456_3_gram3_run0Rows.map Grid.ofRows
private theorem box9456_3_gram3_run0_eq : (box9456_3_gram1_right.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b974b99387b496218487938143403143218240213032109387218496748764879382412130321074b99387b496218487648241213076b982a68694814332404310)) = box9456_3_gram3_run0 := by decide +kernel

private def box9456_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram3_run0.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b9))).map Grid.toRows)
private def box9456_3_gram3_run32 : Option (Grid 12) := box9456_3_gram3_run32Rows.map Grid.ofRows
private theorem box9456_3_gram3_run32_eq : (box9456_3_gram3_run0.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b9)) = box9456_3_gram3_run32 := by decide +kernel

private def box9456_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram3_run32.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b3728132867172618741403143808240213032109387))).map Grid.toRows)
private def box9456_3_gram3_run64 : Option (Grid 12) := box9456_3_gram3_run64Rows.map Grid.ofRows
private theorem box9456_3_gram3_run64_eq : (box9456_3_gram3_run32.bind (run row9456Orientation.signs 32 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b3728132867172618741403143808240213032109387)) = box9456_3_gram3_run64 := by decide +kernel

private def box9456_3_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram3_run64.bind (run row9456Orientation.signs 4 0x8074879370837043))).map Grid.toRows)
private def box9456_3_gram3_run96 : Option (Grid 12) := box9456_3_gram3_run96Rows.map Grid.ofRows
private theorem box9456_3_gram3_run96_eq : (box9456_3_gram3_run64.bind (run row9456Orientation.signs 4 0x8074879370837043)) = box9456_3_gram3_run96 := by decide +kernel

private theorem box9456_3_gram3_run : box9456_3_gram1_right.bind (run row9456Orientation.signs 100 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b974b99387b496218487938143403143218240213032109387218496748764879382412130321074b99387b496218487648241213076b982a68694814332404310) = box9456_3_gram3_run96 :=
  run_from_eq row9456Orientation.signs 32 68 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b974b99387b496218487938143403143218240213032109387218496748764879382412130321074b99387b496218487648241213076b982a68694814332404310 box9456_3_gram3_run0_eq (run_from_eq row9456Orientation.signs 32 36 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b9 box9456_3_gram3_run32_eq (run_from_eq row9456Orientation.signs 32 4 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b3728132867172618741403143808240213032109387 box9456_3_gram3_run64_eq (box9456_3_gram3_run96_eq)))

def box9456_3_gram3 : Tree 12 := .close 100 0x8074879370837043408274628742804282417241432142802130321093b7b397938782a62184876487937183807370434382b372813286717261874140314380824021303210938782a6b27621846174876487937183438281327032867172617241403143214380824021303210938782a6218487648793814386714031432143802130321076b974b99387b496218487938143403143218240213032109387218496748764879382412130321074b99387b496218487648241213076b982a68694814332404310
private theorem box9456_3_gram3_checked : box9456_3_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box9456_3_gram3_run (by decide +kernel)

def box9456_3_gram1 : Tree 12 := .split 21 0x76b94031438043104031431040314380403143804310403143804310403143804310b2a5a26540314380 6 9 (-110671564710929) box9456_3_gram2 box9456_3_gram3
private theorem box9456_3_gram1_checked : box9456_3_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_3_gram1_run box9456_3_gram1_left_eq box9456_3_gram1_right_eq box9456_3_gram2_checked box9456_3_gram3_checked

private def box9456_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram0_right.bind (run row9456Orientation.signs 19 0x403143804310b09440314380431040314380431040314380431040314380b465546240314380))).map Grid.toRows)
private def box9456_3_gram4_run0 : Option (Grid 12) := box9456_3_gram4_run0Rows.map Grid.ofRows
private theorem box9456_3_gram4_run0_eq : (box9456_3_gram0_right.bind (run row9456Orientation.signs 19 0x403143804310b09440314380431040314380431040314380431040314380b465546240314380)) = box9456_3_gram4_run0 := by decide +kernel

private theorem box9456_3_gram4_run : box9456_3_gram0_right.bind (run row9456Orientation.signs 19 0x403143804310b09440314380431040314380431040314380431040314380b465546240314380) = box9456_3_gram4_run0 :=
  box9456_3_gram4_run0_eq

private def box9456_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram4_run0 0 0 6 9 (-105409316225285) false).map Grid.toRows)
private def box9456_3_gram4_left : Option (Grid 12) := box9456_3_gram4_leftRows.map Grid.ofRows
private theorem box9456_3_gram4_left_eq : splitChild? row9456Orientation.signs box9456_3_gram4_run0 0 0 6 9 (-105409316225285) false = box9456_3_gram4_left := by decide +kernel

private def box9456_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_3_gram4_run0 0 0 6 9 (-105409316225285) true).map Grid.toRows)
private def box9456_3_gram4_right : Option (Grid 12) := box9456_3_gram4_rightRows.map Grid.ofRows
private theorem box9456_3_gram4_right_eq : splitChild? row9456Orientation.signs box9456_3_gram4_run0 0 0 6 9 (-105409316225285) true = box9456_3_gram4_right := by decide +kernel

private def box9456_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram4_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_3_gram5_run0 : Option (Grid 12) := box9456_3_gram5_run0Rows.map Grid.ofRows
private theorem box9456_3_gram5_run0_eq : (box9456_3_gram4_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_3_gram5_run0 := by decide +kernel

private theorem box9456_3_gram5_run : box9456_3_gram4_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_3_gram5_run0 :=
  box9456_3_gram5_run0_eq

def box9456_3_gram5 : Tree 12 := .close 1 0x9065
private theorem box9456_3_gram5_checked : box9456_3_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box9456_3_gram5_run (by decide +kernel)

private def box9456_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram4_right.bind (run row9456Orientation.signs 32 0x605450625042654154805460512085ba6098809690856084b86451648654506260526542504290415480b85085ba91765062b85085ba76b9b897659760849674b8648764b05487935062213076b974b975986098938785a6b4968694879332404310))).map Grid.toRows)
private def box9456_3_gram6_run0 : Option (Grid 12) := box9456_3_gram6_run0Rows.map Grid.ofRows
private theorem box9456_3_gram6_run0_eq : (box9456_3_gram4_right.bind (run row9456Orientation.signs 32 0x605450625042654154805460512085ba6098809690856084b86451648654506260526542504290415480b85085ba91765062b85085ba76b9b897659760849674b8648764b05487935062213076b974b975986098938785a6b4968694879332404310)) = box9456_3_gram6_run0 := by decide +kernel

private def box9456_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_3_gram6_run0.bind (run row9456Orientation.signs 17 0x605450625042654154805460512085ba6098809690856084b8645164865450626052))).map Grid.toRows)
private def box9456_3_gram6_run32 : Option (Grid 12) := box9456_3_gram6_run32Rows.map Grid.ofRows
private theorem box9456_3_gram6_run32_eq : (box9456_3_gram6_run0.bind (run row9456Orientation.signs 17 0x605450625042654154805460512085ba6098809690856084b8645164865450626052)) = box9456_3_gram6_run32 := by decide +kernel

private theorem box9456_3_gram6_run : box9456_3_gram4_right.bind (run row9456Orientation.signs 49 0x605450625042654154805460512085ba6098809690856084b86451648654506260526542504290415480b85085ba91765062b85085ba76b9b897659760849674b8648764b05487935062213076b974b975986098938785a6b4968694879332404310) = box9456_3_gram6_run32 :=
  run_from_eq row9456Orientation.signs 32 17 0x605450625042654154805460512085ba6098809690856084b86451648654506260526542504290415480b85085ba91765062b85085ba76b9b897659760849674b8648764b05487935062213076b974b975986098938785a6b4968694879332404310 box9456_3_gram6_run0_eq (box9456_3_gram6_run32_eq)

def box9456_3_gram6 : Tree 12 := .close 49 0x605450625042654154805460512085ba6098809690856084b86451648654506260526542504290415480b85085ba91765062b85085ba76b9b897659760849674b8648764b05487935062213076b974b975986098938785a6b4968694879332404310
private theorem box9456_3_gram6_checked : box9456_3_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box9456_3_gram6_run (by decide +kernel)

def box9456_3_gram4 : Tree 12 := .split 19 0x403143804310b09440314380431040314380431040314380431040314380b465546240314380 6 9 (-105409316225285) box9456_3_gram5 box9456_3_gram6
private theorem box9456_3_gram4_checked : box9456_3_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_3_gram4_run box9456_3_gram4_left_eq box9456_3_gram4_right_eq box9456_3_gram5_checked box9456_3_gram6_checked

def box9456_3_gram0 : Tree 12 := .split 6 0x321072949674908390422140 5 6 (111770001300543) box9456_3_gram1 box9456_3_gram4
private theorem box9456_3_gram0_checked : box9456_3_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_3_start = true :=
  Tree.checkToFrom_split_eq box9456_3_gram0_run box9456_3_gram0_left_eq box9456_3_gram0_right_eq box9456_3_gram1_checked box9456_3_gram4_checked

def box9456_3 : CoherenceTree 12 := .box box9456_3_gram0

theorem box9456_3_checked : box9456_3.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box9456_3_gram0)
    box9456_3_start_eq box9456_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
