module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9445_5_start : Option (Grid 12) := box9445_5_startRows.map Grid.ofRows
private theorem box9445_5_start_eq : (some (angleStart row9445Pattern row9445Cuts (208590549928640, 208959985835573))) = box9445_5_start := by decide +kernel

private def box9445_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_start.bind (run row9445Orientation.signs 11 0x403143104031326085ba85b972948293726343616031))).map Grid.toRows)
private def box9445_5_gram0_run0 : Option (Grid 12) := box9445_5_gram0_run0Rows.map Grid.ofRows
private theorem box9445_5_gram0_run0_eq : (box9445_5_start.bind (run row9445Orientation.signs 11 0x403143104031326085ba85b972948293726343616031)) = box9445_5_gram0_run0 := by decide +kernel

private theorem box9445_5_gram0_run : box9445_5_start.bind (run row9445Orientation.signs 11 0x403143104031326085ba85b972948293726343616031) = box9445_5_gram0_run0 :=
  box9445_5_gram0_run0_eq

private def box9445_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_5_gram0_run0 0 0 6 9 (-115913236273793) false).map Grid.toRows)
private def box9445_5_gram0_left : Option (Grid 12) := box9445_5_gram0_leftRows.map Grid.ofRows
private theorem box9445_5_gram0_left_eq : splitChild? row9445Orientation.signs box9445_5_gram0_run0 0 0 6 9 (-115913236273793) false = box9445_5_gram0_left := by decide +kernel

private def box9445_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_5_gram0_run0 0 0 6 9 (-115913236273793) true).map Grid.toRows)
private def box9445_5_gram0_right : Option (Grid 12) := box9445_5_gram0_rightRows.map Grid.ofRows
private theorem box9445_5_gram0_right_eq : splitChild? row9445Orientation.signs box9445_5_gram0_run0 0 0 6 9 (-115913236273793) true = box9445_5_gram0_right := by decide +kernel

private def box9445_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310))).map Grid.toRows)
private def box9445_5_gram1_run0 : Option (Grid 12) := box9445_5_gram1_run0Rows.map Grid.ofRows
private theorem box9445_5_gram1_run0_eq : (box9445_5_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310)) = box9445_5_gram1_run0 := by decide +kernel

private theorem box9445_5_gram1_run : box9445_5_gram0_left.bind (run row9445Orientation.signs 7 0x97b676b996b776b9963232404310) = box9445_5_gram1_run0 :=
  box9445_5_gram1_run0_eq

def box9445_5_gram1 : Tree 12 := .close 7 0x97b676b996b776b9963232404310
private theorem box9445_5_gram1_checked : box9445_5_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_5_gram1_run (by decide +kernel)

private def box9445_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram0_right.bind (run row9445Orientation.signs 16 0x7598b3989864926387b996742140431074b9b496967440318240431040314310))).map Grid.toRows)
private def box9445_5_gram2_run0 : Option (Grid 12) := box9445_5_gram2_run0Rows.map Grid.ofRows
private theorem box9445_5_gram2_run0_eq : (box9445_5_gram0_right.bind (run row9445Orientation.signs 16 0x7598b3989864926387b996742140431074b9b496967440318240431040314310)) = box9445_5_gram2_run0 := by decide +kernel

private theorem box9445_5_gram2_run : box9445_5_gram0_right.bind (run row9445Orientation.signs 16 0x7598b3989864926387b996742140431074b9b496967440318240431040314310) = box9445_5_gram2_run0 :=
  box9445_5_gram2_run0_eq

private def box9445_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_5_gram2_run0 0 0 6 9 (-86357474305287) false).map Grid.toRows)
private def box9445_5_gram2_left : Option (Grid 12) := box9445_5_gram2_leftRows.map Grid.ofRows
private theorem box9445_5_gram2_left_eq : splitChild? row9445Orientation.signs box9445_5_gram2_run0 0 0 6 9 (-86357474305287) false = box9445_5_gram2_left := by decide +kernel

private def box9445_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_5_gram2_run0 0 0 6 9 (-86357474305287) true).map Grid.toRows)
private def box9445_5_gram2_right : Option (Grid 12) := box9445_5_gram2_rightRows.map Grid.ofRows
private theorem box9445_5_gram2_right_eq : splitChild? row9445Orientation.signs box9445_5_gram2_run0 0 0 6 9 (-86357474305287) true = box9445_5_gram2_right := by decide +kernel

private def box9445_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram2_left.bind (run row9445Orientation.signs 32 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263726371632163613221303210b398639893b7b37661747163216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864))).map Grid.toRows)
private def box9445_5_gram3_run0 : Option (Grid 12) := box9445_5_gram3_run0Rows.map Grid.ofRows
private theorem box9445_5_gram3_run0_eq : (box9445_5_gram2_left.bind (run row9445Orientation.signs 32 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263726371632163613221303210b398639893b7b37661747163216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864)) = box9445_5_gram3_run0 := by decide +kernel

private def box9445_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram3_run0.bind (run row9445Orientation.signs 32 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263))).map Grid.toRows)
private def box9445_5_gram3_run32 : Option (Grid 12) := box9445_5_gram3_run32Rows.map Grid.ofRows
private theorem box9445_5_gram3_run32_eq : (box9445_5_gram3_run0.bind (run row9445Orientation.signs 32 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263)) = box9445_5_gram3_run32 := by decide +kernel

private def box9445_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram3_run32.bind (run row9445Orientation.signs 6 0x9852853232612130321082a7))).map Grid.toRows)
private def box9445_5_gram3_run64 : Option (Grid 12) := box9445_5_gram3_run64Rows.map Grid.ofRows
private theorem box9445_5_gram3_run64_eq : (box9445_5_gram3_run32.bind (run row9445Orientation.signs 6 0x9852853232612130321082a7)) = box9445_5_gram3_run64 := by decide +kernel

private theorem box9445_5_gram3_run : box9445_5_gram2_left.bind (run row9445Orientation.signs 70 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263726371632163613221303210b398639893b7b37661747163216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864) = box9445_5_gram3_run64 :=
  run_from_eq row9445Orientation.signs 32 38 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263726371632163613221303210b398639893b7b37661747163216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864 box9445_5_gram3_run0_eq (run_from_eq row9445Orientation.signs 32 6 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263 box9445_5_gram3_run32_eq (box9445_5_gram3_run64_eq))

def box9445_5_gram3 : Tree 12 := .close 70 0x9852853232612130321082a772b653968296b2a592a5a29561748293a983a27374639263716321639253a3426532613272616321432121303210b598539893b7b3764276a295a27461749263726371632163613221303210b398639893b7b37661747163216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864
private theorem box9445_5_gram3_checked : box9445_5_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_5_gram3_run (by decide +kernel)

private def box9445_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram2_right.bind (run row9445Orientation.signs 32 0x82959285986492638240321085bab598639893b7b8968296b3764276928596749864726321634031824021304310321074b9b398639893b7b4968296b37643764276928596747263216340312130321074b9b398639893b7b496b3764376217676949864))).map Grid.toRows)
private def box9445_5_gram4_run0 : Option (Grid 12) := box9445_5_gram4_run0Rows.map Grid.ofRows
private theorem box9445_5_gram4_run0_eq : (box9445_5_gram2_right.bind (run row9445Orientation.signs 32 0x82959285986492638240321085bab598639893b7b8968296b3764276928596749864726321634031824021304310321074b9b398639893b7b4968296b37643764276928596747263216340312130321074b9b398639893b7b496b3764376217676949864)) = box9445_5_gram4_run0 := by decide +kernel

private def box9445_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_5_gram4_run0.bind (run row9445Orientation.signs 18 0x82959285986492638240321085bab598639893b7b8968296b37642769285967498647263))).map Grid.toRows)
private def box9445_5_gram4_run32 : Option (Grid 12) := box9445_5_gram4_run32Rows.map Grid.ofRows
private theorem box9445_5_gram4_run32_eq : (box9445_5_gram4_run0.bind (run row9445Orientation.signs 18 0x82959285986492638240321085bab598639893b7b8968296b37642769285967498647263)) = box9445_5_gram4_run32 := by decide +kernel

private theorem box9445_5_gram4_run : box9445_5_gram2_right.bind (run row9445Orientation.signs 50 0x82959285986492638240321085bab598639893b7b8968296b3764276928596749864726321634031824021304310321074b9b398639893b7b4968296b37643764276928596747263216340312130321074b9b398639893b7b496b3764376217676949864) = box9445_5_gram4_run32 :=
  run_from_eq row9445Orientation.signs 32 18 0x82959285986492638240321085bab598639893b7b8968296b3764276928596749864726321634031824021304310321074b9b398639893b7b4968296b37643764276928596747263216340312130321074b9b398639893b7b496b3764376217676949864 box9445_5_gram4_run0_eq (box9445_5_gram4_run32_eq)

def box9445_5_gram4 : Tree 12 := .close 50 0x82959285986492638240321085bab598639893b7b8968296b3764276928596749864726321634031824021304310321074b9b398639893b7b4968296b37643764276928596747263216340312130321074b9b398639893b7b496b3764376217676949864
private theorem box9445_5_gram4_checked : box9445_5_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_5_gram4_run (by decide +kernel)

def box9445_5_gram2 : Tree 12 := .split 16 0x7598b3989864926387b996742140431074b9b496967440318240431040314310 6 9 (-86357474305287) box9445_5_gram3 box9445_5_gram4
private theorem box9445_5_gram2_checked : box9445_5_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_5_gram2_run box9445_5_gram2_left_eq box9445_5_gram2_right_eq box9445_5_gram3_checked box9445_5_gram4_checked

def box9445_5_gram0 : Tree 12 := .split 11 0x403143104031326085ba85b972948293726343616031 6 9 (-115913236273793) box9445_5_gram1 box9445_5_gram2
private theorem box9445_5_gram0_checked : box9445_5_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_5_start = true :=
  Tree.checkToFrom_split_eq box9445_5_gram0_run box9445_5_gram0_left_eq box9445_5_gram0_right_eq box9445_5_gram1_checked box9445_5_gram2_checked

def box9445_5 : CoherenceTree 12 := .box box9445_5_gram0

theorem box9445_5_checked : box9445_5.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9445_5_gram0)
    box9445_5_start_eq box9445_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
