module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19793_8_start : Option (Grid 12) := box19793_8_startRows.map Grid.ofRows
private theorem box19793_8_start_eq : (some (angleStart row19793Pattern row19793Cuts (206743370393976, 207112806300908))) = box19793_8_start := by decide +kernel

private def box19793_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210))).map Grid.toRows)
private def box19793_8_gram0_run0 : Option (Grid 12) := box19793_8_gram0_run0Rows.map Grid.ofRows
private theorem box19793_8_gram0_run0_eq : (box19793_8_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210)) = box19793_8_gram0_run0 := by decide +kernel

private theorem box19793_8_gram0_run : box19793_8_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210) = box19793_8_gram0_run0 :=
  box19793_8_gram0_run0_eq

private def box19793_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram0_run0 0 0 3 6 (113515983608703) false).map Grid.toRows)
private def box19793_8_gram0_left : Option (Grid 12) := box19793_8_gram0_leftRows.map Grid.ofRows
private theorem box19793_8_gram0_left_eq : splitChild? row19793Orientation.signs box19793_8_gram0_run0 0 0 3 6 (113515983608703) false = box19793_8_gram0_left := by decide +kernel

private def box19793_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram0_run0 0 0 3 6 (113515983608703) true).map Grid.toRows)
private def box19793_8_gram0_right : Option (Grid 12) := box19793_8_gram0_rightRows.map Grid.ofRows
private theorem box19793_8_gram0_right_eq : splitChild? row19793Orientation.signs box19793_8_gram0_run0 0 0 3 6 (113515983608703) true = box19793_8_gram0_right := by decide +kernel

private def box19793_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram0_left.bind (run row19793Orientation.signs 21 0xb671603232108165215321303210215361526532b2512130321021532130321082736153215321303210))).map Grid.toRows)
private def box19793_8_gram1_run0 : Option (Grid 12) := box19793_8_gram1_run0Rows.map Grid.ofRows
private theorem box19793_8_gram1_run0_eq : (box19793_8_gram0_left.bind (run row19793Orientation.signs 21 0xb671603232108165215321303210215361526532b2512130321021532130321082736153215321303210)) = box19793_8_gram1_run0 := by decide +kernel

private theorem box19793_8_gram1_run : box19793_8_gram0_left.bind (run row19793Orientation.signs 21 0xb671603232108165215321303210215361526532b2512130321021532130321082736153215321303210) = box19793_8_gram1_run0 :=
  box19793_8_gram1_run0_eq

private def box19793_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram1_run0 0 0 0 6 (119710590060872) false).map Grid.toRows)
private def box19793_8_gram1_left : Option (Grid 12) := box19793_8_gram1_leftRows.map Grid.ofRows
private theorem box19793_8_gram1_left_eq : splitChild? row19793Orientation.signs box19793_8_gram1_run0 0 0 0 6 (119710590060872) false = box19793_8_gram1_left := by decide +kernel

private def box19793_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram1_run0 0 0 0 6 (119710590060872) true).map Grid.toRows)
private def box19793_8_gram1_right : Option (Grid 12) := box19793_8_gram1_rightRows.map Grid.ofRows
private theorem box19793_8_gram1_right_eq : splitChild? row19793Orientation.signs box19793_8_gram1_run0 0 0 0 6 (119710590060872) true = box19793_8_gram1_right := by decide +kernel

private def box19793_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram1_left.bind (run row19793Orientation.signs 32 0x821082b58563816380636153215353626532b281856153616351218053606130321082b563756175b26581652153653260328561756153616351218053606130321082b563756175b26581658563826321536532856175615361635161306175756163516130))).map Grid.toRows)
private def box19793_8_gram2_run0 : Option (Grid 12) := box19793_8_gram2_run0Rows.map Grid.ofRows
private theorem box19793_8_gram2_run0_eq : (box19793_8_gram1_left.bind (run row19793Orientation.signs 32 0x821082b58563816380636153215353626532b281856153616351218053606130321082b563756175b26581652153653260328561756153616351218053606130321082b563756175b26581658563826321536532856175615361635161306175756163516130)) = box19793_8_gram2_run0 := by decide +kernel

private def box19793_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram2_run0.bind (run row19793Orientation.signs 19 0x821082b58563816380636153215353626532b281856153616351218053606130321082b56375))).map Grid.toRows)
private def box19793_8_gram2_run32 : Option (Grid 12) := box19793_8_gram2_run32Rows.map Grid.ofRows
private theorem box19793_8_gram2_run32_eq : (box19793_8_gram2_run0.bind (run row19793Orientation.signs 19 0x821082b58563816380636153215353626532b281856153616351218053606130321082b56375)) = box19793_8_gram2_run32 := by decide +kernel

private theorem box19793_8_gram2_run : box19793_8_gram1_left.bind (run row19793Orientation.signs 51 0x821082b58563816380636153215353626532b281856153616351218053606130321082b563756175b26581652153653260328561756153616351218053606130321082b563756175b26581658563826321536532856175615361635161306175756163516130) = box19793_8_gram2_run32 :=
  run_from_eq row19793Orientation.signs 32 19 0x821082b58563816380636153215353626532b281856153616351218053606130321082b563756175b26581652153653260328561756153616351218053606130321082b563756175b26581658563826321536532856175615361635161306175756163516130 box19793_8_gram2_run0_eq (box19793_8_gram2_run32_eq)

def box19793_8_gram2 : Tree 12 := .close 51 0x821082b58563816380636153215353626532b281856153616351218053606130321082b563756175b26581652153653260328561756153616351218053606130321082b563756175b26581658563826321536532856175615361635161306175756163516130
private theorem box19793_8_gram2_checked : box19793_8_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_8_gram2_run (by decide +kernel)

private def box19793_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_8_gram3_run0 : Option (Grid 12) := box19793_8_gram3_run0Rows.map Grid.ofRows
private theorem box19793_8_gram3_run0_eq : (box19793_8_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_8_gram3_run0 := by decide +kernel

private theorem box19793_8_gram3_run : box19793_8_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_8_gram3_run0 :=
  box19793_8_gram3_run0_eq

private def box19793_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram3_run0 0 0 3 6 (73189028759509) false).map Grid.toRows)
private def box19793_8_gram3_left : Option (Grid 12) := box19793_8_gram3_leftRows.map Grid.ofRows
private theorem box19793_8_gram3_left_eq : splitChild? row19793Orientation.signs box19793_8_gram3_run0 0 0 3 6 (73189028759509) false = box19793_8_gram3_left := by decide +kernel

private def box19793_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_8_gram3_run0 0 0 3 6 (73189028759509) true).map Grid.toRows)
private def box19793_8_gram3_right : Option (Grid 12) := box19793_8_gram3_rightRows.map Grid.ofRows
private theorem box19793_8_gram3_right_eq : splitChild? row19793Orientation.signs box19793_8_gram3_run0 0 0 3 6 (73189028759509) true = box19793_8_gram3_right := by decide +kernel

private def box19793_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram3_left.bind (run row19793Orientation.signs 32 0x21b882b5b285b183856382638163615321535362b35232515321218021508120531082b5b28185615021218086a782b5b265a86385638263816361536152a6326532))).map Grid.toRows)
private def box19793_8_gram4_run0 : Option (Grid 12) := box19793_8_gram4_run0Rows.map Grid.ofRows
private theorem box19793_8_gram4_run0_eq : (box19793_8_gram3_left.bind (run row19793Orientation.signs 32 0x21b882b5b285b183856382638163615321535362b35232515321218021508120531082b5b28185615021218086a782b5b265a86385638263816361536152a6326532)) = box19793_8_gram4_run0 := by decide +kernel

private def box19793_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram4_run0.bind (run row19793Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box19793_8_gram4_run32 : Option (Grid 12) := box19793_8_gram4_run32Rows.map Grid.ofRows
private theorem box19793_8_gram4_run32_eq : (box19793_8_gram4_run0.bind (run row19793Orientation.signs 1 0x21b8)) = box19793_8_gram4_run32 := by decide +kernel

private theorem box19793_8_gram4_run : box19793_8_gram3_left.bind (run row19793Orientation.signs 33 0x21b882b5b285b183856382638163615321535362b35232515321218021508120531082b5b28185615021218086a782b5b265a86385638263816361536152a6326532) = box19793_8_gram4_run32 :=
  run_from_eq row19793Orientation.signs 32 1 0x21b882b5b285b183856382638163615321535362b35232515321218021508120531082b5b28185615021218086a782b5b265a86385638263816361536152a6326532 box19793_8_gram4_run0_eq (box19793_8_gram4_run32_eq)

def box19793_8_gram4 : Tree 12 := .close 33 0x21b882b5b285b183856382638163615321535362b35232515321218021508120531082b5b28185615021218086a782b5b265a86385638263816361536152a6326532
private theorem box19793_8_gram4_checked : box19793_8_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_8_gram4_run (by decide +kernel)

private def box19793_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362))).map Grid.toRows)
private def box19793_8_gram5_run0 : Option (Grid 12) := box19793_8_gram5_run0Rows.map Grid.ofRows
private theorem box19793_8_gram5_run0_eq : (box19793_8_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362)) = box19793_8_gram5_run0 := by decide +kernel

private theorem box19793_8_gram5_run : box19793_8_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362) = box19793_8_gram5_run0 :=
  box19793_8_gram5_run0_eq

def box19793_8_gram5 : Tree 12 := .close 13 0x82b1b281b261b25121308210321082b585638163615321535362
private theorem box19793_8_gram5_checked : box19793_8_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_8_gram5_run (by decide +kernel)

def box19793_8_gram3 : Tree 12 := .split 1 0x5062 3 6 (73189028759509) box19793_8_gram4 box19793_8_gram5
private theorem box19793_8_gram3_checked : box19793_8_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_8_gram3_run box19793_8_gram3_left_eq box19793_8_gram3_right_eq box19793_8_gram4_checked box19793_8_gram5_checked

def box19793_8_gram1 : Tree 12 := .split 21 0xb671603232108165215321303210215361526532b2512130321021532130321082736153215321303210 0 6 (119710590060872) box19793_8_gram2 box19793_8_gram3
private theorem box19793_8_gram1_checked : box19793_8_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_8_gram1_run box19793_8_gram1_left_eq box19793_8_gram1_right_eq box19793_8_gram2_checked box19793_8_gram3_checked

private def box19793_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_8_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210))).map Grid.toRows)
private def box19793_8_gram6_run0 : Option (Grid 12) := box19793_8_gram6_run0Rows.map Grid.ofRows
private theorem box19793_8_gram6_run0_eq : (box19793_8_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210)) = box19793_8_gram6_run0 := by decide +kernel

private theorem box19793_8_gram6_run : box19793_8_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210) = box19793_8_gram6_run0 :=
  box19793_8_gram6_run0_eq

def box19793_8_gram6 : Tree 12 := .close 17 0x60526532536160516531503150212130612032106153215353626032653161203210
private theorem box19793_8_gram6_checked : box19793_8_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_8_gram6_run (by decide +kernel)

def box19793_8_gram0 : Tree 12 := .split 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210 3 6 (113515983608703) box19793_8_gram1 box19793_8_gram6
private theorem box19793_8_gram0_checked : box19793_8_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_8_start = true :=
  Tree.checkToFrom_split_eq box19793_8_gram0_run box19793_8_gram0_left_eq box19793_8_gram0_right_eq box19793_8_gram1_checked box19793_8_gram6_checked

def box19793_8 : CoherenceTree 12 := .box box19793_8_gram0

theorem box19793_8_checked : box19793_8.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19793_8_gram0)
    box19793_8_start_eq box19793_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
