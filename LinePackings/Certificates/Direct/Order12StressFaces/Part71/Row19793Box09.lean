module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19793_9_start : Option (Grid 12) := box19793_9_startRows.map Grid.ofRows
private theorem box19793_9_start_eq : (some (angleStart row19793Pattern row19793Cuts (207112806300908, 207482242207841))) = box19793_9_start := by decide +kernel

private def box19793_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_start.bind (run row19793Orientation.signs 18 0x21536052603250212130321021532130321072a321532130321021533210637521303210))).map Grid.toRows)
private def box19793_9_gram0_run0 : Option (Grid 12) := box19793_9_gram0_run0Rows.map Grid.ofRows
private theorem box19793_9_gram0_run0_eq : (box19793_9_start.bind (run row19793Orientation.signs 18 0x21536052603250212130321021532130321072a321532130321021533210637521303210)) = box19793_9_gram0_run0 := by decide +kernel

private theorem box19793_9_gram0_run : box19793_9_start.bind (run row19793Orientation.signs 18 0x21536052603250212130321021532130321072a321532130321021533210637521303210) = box19793_9_gram0_run0 :=
  box19793_9_gram0_run0_eq

private def box19793_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram0_run0 0 0 3 6 (115171092190444) false).map Grid.toRows)
private def box19793_9_gram0_left : Option (Grid 12) := box19793_9_gram0_leftRows.map Grid.ofRows
private theorem box19793_9_gram0_left_eq : splitChild? row19793Orientation.signs box19793_9_gram0_run0 0 0 3 6 (115171092190444) false = box19793_9_gram0_left := by decide +kernel

private def box19793_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram0_run0 0 0 3 6 (115171092190444) true).map Grid.toRows)
private def box19793_9_gram0_right : Option (Grid 12) := box19793_9_gram0_rightRows.map Grid.ofRows
private theorem box19793_9_gram0_right_eq : splitChild? row19793Orientation.signs box19793_9_gram0_run0 0 0 3 6 (115171092190444) true = box19793_9_gram0_right := by decide +kernel

private def box19793_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram0_left.bind (run row19793Orientation.signs 18 0x6032321081658561b2512130321021532130321021536152653232108273615321303210))).map Grid.toRows)
private def box19793_9_gram1_run0 : Option (Grid 12) := box19793_9_gram1_run0Rows.map Grid.ofRows
private theorem box19793_9_gram1_run0_eq : (box19793_9_gram0_left.bind (run row19793Orientation.signs 18 0x6032321081658561b2512130321021532130321021536152653232108273615321303210)) = box19793_9_gram1_run0 := by decide +kernel

private theorem box19793_9_gram1_run : box19793_9_gram0_left.bind (run row19793Orientation.signs 18 0x6032321081658561b2512130321021532130321021536152653232108273615321303210) = box19793_9_gram1_run0 :=
  box19793_9_gram1_run0_eq

private def box19793_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram1_run0 0 0 0 6 (120665022048005) false).map Grid.toRows)
private def box19793_9_gram1_left : Option (Grid 12) := box19793_9_gram1_leftRows.map Grid.ofRows
private theorem box19793_9_gram1_left_eq : splitChild? row19793Orientation.signs box19793_9_gram1_run0 0 0 0 6 (120665022048005) false = box19793_9_gram1_left := by decide +kernel

private def box19793_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram1_run0 0 0 0 6 (120665022048005) true).map Grid.toRows)
private def box19793_9_gram1_right : Option (Grid 12) := box19793_9_gram1_rightRows.map Grid.ofRows
private theorem box19793_9_gram1_right_eq : splitChild? row19793Orientation.signs box19793_9_gram1_run0 0 0 0 6 (120665022048005) true = box19793_9_gram1_right := by decide +kernel

private def box19793_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram1_left.bind (run row19793Orientation.signs 32 0x821082b5816585638063215353626532b281856153616351536061308210321082b563756175b26581658563215365326032756153616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130))).map Grid.toRows)
private def box19793_9_gram2_run0 : Option (Grid 12) := box19793_9_gram2_run0Rows.map Grid.ofRows
private theorem box19793_9_gram2_run0_eq : (box19793_9_gram1_left.bind (run row19793Orientation.signs 32 0x821082b5816585638063215353626532b281856153616351536061308210321082b563756175b26581658563215365326032756153616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130)) = box19793_9_gram2_run0 := by decide +kernel

private def box19793_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram2_run0.bind (run row19793Orientation.signs 17 0x821082b5816585638063215353626532b281856153616351536061308210321082b5))).map Grid.toRows)
private def box19793_9_gram2_run32 : Option (Grid 12) := box19793_9_gram2_run32Rows.map Grid.ofRows
private theorem box19793_9_gram2_run32_eq : (box19793_9_gram2_run0.bind (run row19793Orientation.signs 17 0x821082b5816585638063215353626532b281856153616351536061308210321082b5)) = box19793_9_gram2_run32 := by decide +kernel

private theorem box19793_9_gram2_run : box19793_9_gram1_left.bind (run row19793Orientation.signs 49 0x821082b5816585638063215353626532b281856153616351536061308210321082b563756175b26581658563215365326032756153616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130) = box19793_9_gram2_run32 :=
  run_from_eq row19793Orientation.signs 32 17 0x821082b5816585638063215353626532b281856153616351536061308210321082b563756175b26581658563215365326032756153616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130 box19793_9_gram2_run0_eq (box19793_9_gram2_run32_eq)

def box19793_9_gram2 : Tree 12 := .close 49 0x821082b5816585638063215353626532b281856153616351536061308210321082b563756175b26581658563215365326032756153616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130
private theorem box19793_9_gram2_checked : box19793_9_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_9_gram2_run (by decide +kernel)

private def box19793_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_9_gram3_run0 : Option (Grid 12) := box19793_9_gram3_run0Rows.map Grid.ofRows
private theorem box19793_9_gram3_run0_eq : (box19793_9_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_9_gram3_run0 := by decide +kernel

private theorem box19793_9_gram3_run : box19793_9_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_9_gram3_run0 :=
  box19793_9_gram3_run0_eq

private def box19793_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram3_run0 0 0 3 6 (75104510297958) false).map Grid.toRows)
private def box19793_9_gram3_left : Option (Grid 12) := box19793_9_gram3_leftRows.map Grid.ofRows
private theorem box19793_9_gram3_left_eq : splitChild? row19793Orientation.signs box19793_9_gram3_run0 0 0 3 6 (75104510297958) false = box19793_9_gram3_left := by decide +kernel

private def box19793_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_9_gram3_run0 0 0 3 6 (75104510297958) true).map Grid.toRows)
private def box19793_9_gram3_right : Option (Grid 12) := box19793_9_gram3_rightRows.map Grid.ofRows
private theorem box19793_9_gram3_right_eq : splitChild? row19793Orientation.signs box19793_9_gram3_run0 0 0 3 6 (75104510297958) true = box19793_9_gram3_right := by decide +kernel

private def box19793_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram3_left.bind (run row19793Orientation.signs 30 0x812082b585632153536285613251532121808120531082b585636152b28185615021218086a782b5b265a673a86385638263816361536152a6326532))).map Grid.toRows)
private def box19793_9_gram4_run0 : Option (Grid 12) := box19793_9_gram4_run0Rows.map Grid.ofRows
private theorem box19793_9_gram4_run0_eq : (box19793_9_gram3_left.bind (run row19793Orientation.signs 30 0x812082b585632153536285613251532121808120531082b585636152b28185615021218086a782b5b265a673a86385638263816361536152a6326532)) = box19793_9_gram4_run0 := by decide +kernel

private theorem box19793_9_gram4_run : box19793_9_gram3_left.bind (run row19793Orientation.signs 30 0x812082b585632153536285613251532121808120531082b585636152b28185615021218086a782b5b265a673a86385638263816361536152a6326532) = box19793_9_gram4_run0 :=
  box19793_9_gram4_run0_eq

def box19793_9_gram4 : Tree 12 := .close 30 0x812082b585632153536285613251532121808120531082b585636152b28185615021218086a782b5b265a673a86385638263816361536152a6326532
private theorem box19793_9_gram4_checked : box19793_9_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_9_gram4_run (by decide +kernel)

private def box19793_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b251213081208210321082b585638163615321535362))).map Grid.toRows)
private def box19793_9_gram5_run0 : Option (Grid 12) := box19793_9_gram5_run0Rows.map Grid.ofRows
private theorem box19793_9_gram5_run0_eq : (box19793_9_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b251213081208210321082b585638163615321535362)) = box19793_9_gram5_run0 := by decide +kernel

private theorem box19793_9_gram5_run : box19793_9_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b251213081208210321082b585638163615321535362) = box19793_9_gram5_run0 :=
  box19793_9_gram5_run0_eq

def box19793_9_gram5 : Tree 12 := .close 13 0x82b1b281b251213081208210321082b585638163615321535362
private theorem box19793_9_gram5_checked : box19793_9_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_9_gram5_run (by decide +kernel)

def box19793_9_gram3 : Tree 12 := .split 1 0x5062 3 6 (75104510297958) box19793_9_gram4 box19793_9_gram5
private theorem box19793_9_gram3_checked : box19793_9_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_9_gram3_run box19793_9_gram3_left_eq box19793_9_gram3_right_eq box19793_9_gram4_checked box19793_9_gram5_checked

def box19793_9_gram1 : Tree 12 := .split 18 0x6032321081658561b2512130321021532130321021536152653232108273615321303210 0 6 (120665022048005) box19793_9_gram2 box19793_9_gram3
private theorem box19793_9_gram1_checked : box19793_9_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_9_gram1_run box19793_9_gram1_left_eq box19793_9_gram1_right_eq box19793_9_gram2_checked box19793_9_gram3_checked

private def box19793_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_9_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361605165315031502121306120321061532153536260526032653150212130632061203210))).map Grid.toRows)
private def box19793_9_gram6_run0 : Option (Grid 12) := box19793_9_gram6_run0Rows.map Grid.ofRows
private theorem box19793_9_gram6_run0_eq : (box19793_9_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361605165315031502121306120321061532153536260526032653150212130632061203210)) = box19793_9_gram6_run0 := by decide +kernel

private theorem box19793_9_gram6_run : box19793_9_gram0_right.bind (run row19793Orientation.signs 21 0x605265325361605165315031502121306120321061532153536260526032653150212130632061203210) = box19793_9_gram6_run0 :=
  box19793_9_gram6_run0_eq

def box19793_9_gram6 : Tree 12 := .close 21 0x605265325361605165315031502121306120321061532153536260526032653150212130632061203210
private theorem box19793_9_gram6_checked : box19793_9_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_9_gram6_run (by decide +kernel)

def box19793_9_gram0 : Tree 12 := .split 18 0x21536052603250212130321021532130321072a321532130321021533210637521303210 3 6 (115171092190444) box19793_9_gram1 box19793_9_gram6
private theorem box19793_9_gram0_checked : box19793_9_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_9_start = true :=
  Tree.checkToFrom_split_eq box19793_9_gram0_run box19793_9_gram0_left_eq box19793_9_gram0_right_eq box19793_9_gram1_checked box19793_9_gram6_checked

def box19793_9 : CoherenceTree 12 := .box box19793_9_gram0

theorem box19793_9_checked : box19793_9.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19793_9_gram0)
    box19793_9_start_eq box19793_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
