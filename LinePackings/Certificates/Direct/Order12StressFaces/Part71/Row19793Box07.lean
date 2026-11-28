module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19793_7_start : Option (Grid 12) := box19793_7_startRows.map Grid.ofRows
private theorem box19793_7_start_eq : (some (angleStart row19793Pattern row19793Cuts (206373934487043, 206743370393976))) = box19793_7_start := by decide +kernel

private def box19793_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210))).map Grid.toRows)
private def box19793_7_gram0_run0 : Option (Grid 12) := box19793_7_gram0_run0Rows.map Grid.ofRows
private theorem box19793_7_gram0_run0_eq : (box19793_7_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210)) = box19793_7_gram0_run0 := by decide +kernel

private theorem box19793_7_gram0_run : box19793_7_start.bind (run row19793Orientation.signs 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210) = box19793_7_gram0_run0 :=
  box19793_7_gram0_run0_eq

private def box19793_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram0_run0 0 0 3 6 (111898787775564) false).map Grid.toRows)
private def box19793_7_gram0_left : Option (Grid 12) := box19793_7_gram0_leftRows.map Grid.ofRows
private theorem box19793_7_gram0_left_eq : splitChild? row19793Orientation.signs box19793_7_gram0_run0 0 0 3 6 (111898787775564) false = box19793_7_gram0_left := by decide +kernel

private def box19793_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram0_run0 0 0 3 6 (111898787775564) true).map Grid.toRows)
private def box19793_7_gram0_right : Option (Grid 12) := box19793_7_gram0_rightRows.map Grid.ofRows
private theorem box19793_7_gram0_right_eq : splitChild? row19793Orientation.signs box19793_7_gram0_run0 0 0 3 6 (111898787775564) true = box19793_7_gram0_right := by decide +kernel

private def box19793_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram0_left.bind (run row19793Orientation.signs 18 0x6032b67132108165215361526532b2512130321021532130321082736153215321303210))).map Grid.toRows)
private def box19793_7_gram1_run0 : Option (Grid 12) := box19793_7_gram1_run0Rows.map Grid.ofRows
private theorem box19793_7_gram1_run0_eq : (box19793_7_gram0_left.bind (run row19793Orientation.signs 18 0x6032b67132108165215361526532b2512130321021532130321082736153215321303210)) = box19793_7_gram1_run0 := by decide +kernel

private theorem box19793_7_gram1_run : box19793_7_gram0_left.bind (run row19793Orientation.signs 18 0x6032b67132108165215361526532b2512130321021532130321082736153215321303210) = box19793_7_gram1_run0 :=
  box19793_7_gram1_run0_eq

private def box19793_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram1_run0 0 0 0 6 (118777114614737) false).map Grid.toRows)
private def box19793_7_gram1_left : Option (Grid 12) := box19793_7_gram1_leftRows.map Grid.ofRows
private theorem box19793_7_gram1_left_eq : splitChild? row19793Orientation.signs box19793_7_gram1_run0 0 0 0 6 (118777114614737) false = box19793_7_gram1_left := by decide +kernel

private def box19793_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram1_run0 0 0 0 6 (118777114614737) true).map Grid.toRows)
private def box19793_7_gram1_right : Option (Grid 12) := box19793_7_gram1_rightRows.map Grid.ofRows
private theorem box19793_7_gram1_right_eq : splitChild? row19793Orientation.signs box19793_7_gram1_run0 0 0 0 6 (118777114614737) true = box19793_7_gram1_right := by decide +kernel

private def box19793_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram1_left.bind (run row19793Orientation.signs 32 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210321082b5637581658563615321536532603253616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130))).map Grid.toRows)
private def box19793_7_gram2_run0 : Option (Grid 12) := box19793_7_gram2_run0Rows.map Grid.ofRows
private theorem box19793_7_gram2_run0_eq : (box19793_7_gram1_left.bind (run row19793Orientation.signs 32 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210321082b5637581658563615321536532603253616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130)) = box19793_7_gram2_run0 := by decide +kernel

private def box19793_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram2_run0.bind (run row19793Orientation.signs 20 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210))).map Grid.toRows)
private def box19793_7_gram2_run32 : Option (Grid 12) := box19793_7_gram2_run32Rows.map Grid.ofRows
private theorem box19793_7_gram2_run32_eq : (box19793_7_gram2_run0.bind (run row19793Orientation.signs 20 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210)) = box19793_7_gram2_run32 := by decide +kernel

private theorem box19793_7_gram2_run : box19793_7_gram1_left.bind (run row19793Orientation.signs 52 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210321082b5637581658563615321536532603253616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130) = box19793_7_gram2_run32 :=
  run_from_eq row19793Orientation.signs 32 20 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210321082b5637581658563615321536532603253616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130 box19793_7_gram2_run0_eq (box19793_7_gram2_run32_eq)

def box19793_7_gram2 : Tree 12 := .close 52 0x8160812086a782b5856380636153215360535362a832a6326532b281856153616351536061308210321082b5637581658563615321536532603253616351218053606130321082b563756175b2658165856321536532856175615361635161306175756163516130
private theorem box19793_7_gram2_checked : box19793_7_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_7_gram2_run (by decide +kernel)

private def box19793_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram1_right.bind (run row19793Orientation.signs 1 0x5062))).map Grid.toRows)
private def box19793_7_gram3_run0 : Option (Grid 12) := box19793_7_gram3_run0Rows.map Grid.ofRows
private theorem box19793_7_gram3_run0_eq : (box19793_7_gram1_right.bind (run row19793Orientation.signs 1 0x5062)) = box19793_7_gram3_run0 := by decide +kernel

private theorem box19793_7_gram3_run : box19793_7_gram1_right.bind (run row19793Orientation.signs 1 0x5062) = box19793_7_gram3_run0 :=
  box19793_7_gram3_run0_eq

private def box19793_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram3_run0 0 0 3 6 (71322135543646) false).map Grid.toRows)
private def box19793_7_gram3_left : Option (Grid 12) := box19793_7_gram3_leftRows.map Grid.ofRows
private theorem box19793_7_gram3_left_eq : splitChild? row19793Orientation.signs box19793_7_gram3_run0 0 0 3 6 (71322135543646) false = box19793_7_gram3_left := by decide +kernel

private def box19793_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_7_gram3_run0 0 0 3 6 (71322135543646) true).map Grid.toRows)
private def box19793_7_gram3_right : Option (Grid 12) := box19793_7_gram3_rightRows.map Grid.ofRows
private theorem box19793_7_gram3_right_eq : splitChild? row19793Orientation.signs box19793_7_gram3_run0 0 0 3 6 (71322135543646) true = box19793_7_gram3_right := by decide +kernel

private def box19793_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram3_left.bind (run row19793Orientation.signs 20 0x105353623251502121808120531082b5b28185615021218082b5b265856382638163615361526532))).map Grid.toRows)
private def box19793_7_gram4_run0 : Option (Grid 12) := box19793_7_gram4_run0Rows.map Grid.ofRows
private theorem box19793_7_gram4_run0_eq : (box19793_7_gram3_left.bind (run row19793Orientation.signs 20 0x105353623251502121808120531082b5b28185615021218082b5b265856382638163615361526532)) = box19793_7_gram4_run0 := by decide +kernel

private theorem box19793_7_gram4_run : box19793_7_gram3_left.bind (run row19793Orientation.signs 20 0x105353623251502121808120531082b5b28185615021218082b5b265856382638163615361526532) = box19793_7_gram4_run0 :=
  box19793_7_gram4_run0_eq

def box19793_7_gram4 : Tree 12 := .close 20 0x105353623251502121808120531082b5b28185615021218082b5b265856382638163615361526532
private theorem box19793_7_gram4_checked : box19793_7_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_7_gram4_run (by decide +kernel)

private def box19793_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362))).map Grid.toRows)
private def box19793_7_gram5_run0 : Option (Grid 12) := box19793_7_gram5_run0Rows.map Grid.ofRows
private theorem box19793_7_gram5_run0_eq : (box19793_7_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362)) = box19793_7_gram5_run0 := by decide +kernel

private theorem box19793_7_gram5_run : box19793_7_gram3_right.bind (run row19793Orientation.signs 13 0x82b1b281b261b25121308210321082b585638163615321535362) = box19793_7_gram5_run0 :=
  box19793_7_gram5_run0_eq

def box19793_7_gram5 : Tree 12 := .close 13 0x82b1b281b261b25121308210321082b585638163615321535362
private theorem box19793_7_gram5_checked : box19793_7_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_7_gram5_run (by decide +kernel)

def box19793_7_gram3 : Tree 12 := .split 1 0x5062 3 6 (71322135543646) box19793_7_gram4 box19793_7_gram5
private theorem box19793_7_gram3_checked : box19793_7_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_7_gram3_run box19793_7_gram3_left_eq box19793_7_gram3_right_eq box19793_7_gram4_checked box19793_7_gram5_checked

def box19793_7_gram1 : Tree 12 := .split 18 0x6032b67132108165215361526532b2512130321021532130321082736153215321303210 0 6 (118777114614737) box19793_7_gram2 box19793_7_gram3
private theorem box19793_7_gram1_checked : box19793_7_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_7_gram1_run box19793_7_gram1_left_eq box19793_7_gram1_right_eq box19793_7_gram2_checked box19793_7_gram3_checked

private def box19793_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_7_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210))).map Grid.toRows)
private def box19793_7_gram6_run0 : Option (Grid 12) := box19793_7_gram6_run0Rows.map Grid.ofRows
private theorem box19793_7_gram6_run0_eq : (box19793_7_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210)) = box19793_7_gram6_run0 := by decide +kernel

private theorem box19793_7_gram6_run : box19793_7_gram0_right.bind (run row19793Orientation.signs 17 0x60526532536160516531503150212130612032106153215353626032653161203210) = box19793_7_gram6_run0 :=
  box19793_7_gram6_run0_eq

def box19793_7_gram6 : Tree 12 := .close 17 0x60526532536160516531503150212130612032106153215353626032653161203210
private theorem box19793_7_gram6_checked : box19793_7_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_7_gram6_run (by decide +kernel)

def box19793_7_gram0 : Tree 12 := .split 19 0x2153605260325021213032102153213032107253215321303210213032106375215321303210 3 6 (111898787775564) box19793_7_gram1 box19793_7_gram6
private theorem box19793_7_gram0_checked : box19793_7_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_7_start = true :=
  Tree.checkToFrom_split_eq box19793_7_gram0_run box19793_7_gram0_left_eq box19793_7_gram0_right_eq box19793_7_gram1_checked box19793_7_gram6_checked

def box19793_7 : CoherenceTree 12 := .box box19793_7_gram0

theorem box19793_7_checked : box19793_7.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19793_7_gram0)
    box19793_7_start_eq box19793_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
