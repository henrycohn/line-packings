module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26394_5_start : Option (Grid 12) := box26394_5_startRows.map Grid.ofRows
private theorem box26394_5_start_eq : (some (angleStart row26394Pattern row26394Cuts (208221114021707, 208590549928640))) = box26394_5_start := by decide +kernel

private def box26394_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043))).map Grid.toRows)
private def box26394_5_gram0_run0 : Option (Grid 12) := box26394_5_gram0_run0Rows.map Grid.ofRows
private theorem box26394_5_gram0_run0_eq : (box26394_5_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043)) = box26394_5_gram0_run0 := by decide +kernel

private theorem box26394_5_gram0_run : box26394_5_start.bind (run row26394Orientation.signs 9 0x92a38273807332107398216073a9a3989043) = box26394_5_gram0_run0 :=
  box26394_5_gram0_run0_eq

private def box26394_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_5_gram0_run0 0 0 4 8 (99830564380057) false).map Grid.toRows)
private def box26394_5_gram0_left : Option (Grid 12) := box26394_5_gram0_leftRows.map Grid.ofRows
private theorem box26394_5_gram0_left_eq : splitChild? row26394Orientation.signs box26394_5_gram0_run0 0 0 4 8 (99830564380057) false = box26394_5_gram0_left := by decide +kernel

private def box26394_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_5_gram0_run0 0 0 4 8 (99830564380057) true).map Grid.toRows)
private def box26394_5_gram0_right : Option (Grid 12) := box26394_5_gram0_rightRows.map Grid.ofRows
private theorem box26394_5_gram0_right_eq : splitChild? row26394Orientation.signs box26394_5_gram0_run0 0 0 4 8 (99830564380057) true = box26394_5_gram0_right := by decide +kernel

private def box26394_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram0_left.bind (run row26394Orientation.signs 32 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072928190418490934021303210219882979184907292819041849082979187907292812130719821988297918492a332a091407130a098a0879084908370838043))).map Grid.toRows)
private def box26394_5_gram1_run0 : Option (Grid 12) := box26394_5_gram1_run0Rows.map Grid.ofRows
private theorem box26394_5_gram1_run0_eq : (box26394_5_gram0_left.bind (run row26394Orientation.signs 32 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072928190418490934021303210219882979184907292819041849082979187907292812130719821988297918492a332a091407130a098a0879084908370838043)) = box26394_5_gram1_run0 := by decide +kernel

private def box26394_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram1_run0.bind (run row26394Orientation.signs 26 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072))).map Grid.toRows)
private def box26394_5_gram1_run32 : Option (Grid 12) := box26394_5_gram1_run32Rows.map Grid.ofRows
private theorem box26394_5_gram1_run32_eq : (box26394_5_gram1_run0.bind (run row26394Orientation.signs 26 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072)) = box26394_5_gram1_run32 := by decide +kernel

private theorem box26394_5_gram1_run : box26394_5_gram0_left.bind (run row26394Orientation.signs 58 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072928190418490934021303210219882979184907292819041849082979187907292812130719821988297918492a332a091407130a098a0879084908370838043) = box26394_5_gram1_run32 :=
  run_from_eq row26394Orientation.signs 32 26 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072928190418490934021303210219882979184907292819041849082979187907292812130719821988297918492a332a091407130a098a0879084908370838043 box26394_5_gram1_run0_eq (box26394_5_gram1_run32_eq)

def box26394_5_gram1 : Tree 12 := .close 58 0x80949072928121808130809480739072928190418490213032107398829780739072928193402130321073982198829791849072928190418490934021303210219882979184907292819041849082979187907292812130719821988297918492a332a091407130a098a0879084908370838043
private theorem box26394_5_gram1_checked : box26394_5_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box26394_5_gram1_run (by decide +kernel)

private def box26394_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram0_right.bind (run row26394Orientation.signs 14 0x829790829280829792809082829792808297804384a7748390838043))).map Grid.toRows)
private def box26394_5_gram2_run0 : Option (Grid 12) := box26394_5_gram2_run0Rows.map Grid.ofRows
private theorem box26394_5_gram2_run0_eq : (box26394_5_gram0_right.bind (run row26394Orientation.signs 14 0x829790829280829792809082829792808297804384a7748390838043)) = box26394_5_gram2_run0 := by decide +kernel

private theorem box26394_5_gram2_run : box26394_5_gram0_right.bind (run row26394Orientation.signs 14 0x829790829280829792809082829792808297804384a7748390838043) = box26394_5_gram2_run0 :=
  box26394_5_gram2_run0_eq

private def box26394_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_5_gram2_run0 0 0 4 8 (133723500441058) false).map Grid.toRows)
private def box26394_5_gram2_left : Option (Grid 12) := box26394_5_gram2_leftRows.map Grid.ofRows
private theorem box26394_5_gram2_left_eq : splitChild? row26394Orientation.signs box26394_5_gram2_run0 0 0 4 8 (133723500441058) false = box26394_5_gram2_left := by decide +kernel

private def box26394_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_5_gram2_run0 0 0 4 8 (133723500441058) true).map Grid.toRows)
private def box26394_5_gram2_right : Option (Grid 12) := box26394_5_gram2_rightRows.map Grid.ofRows
private theorem box26394_5_gram2_right_eq : splitChild? row26394Orientation.signs box26394_5_gram2_run0 0 0 4 8 (133723500441058) true = box26394_5_gram2_right := by decide +kernel

private def box26394_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram2_left.bind (run row26394Orientation.signs 32 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182918286b1ba818271862192807198b1a56184a1829182908286b1ba81827190418621218071988297a1829182928021808297b175718471838143804390829280))).map Grid.toRows)
private def box26394_5_gram3_run0 : Option (Grid 12) := box26394_5_gram3_run0Rows.map Grid.ofRows
private theorem box26394_5_gram3_run0_eq : (box26394_5_gram2_left.bind (run row26394Orientation.signs 32 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182918286b1ba818271862192807198b1a56184a1829182908286b1ba81827190418621218071988297a1829182928021808297b175718471838143804390829280)) = box26394_5_gram3_run0 := by decide +kernel

private def box26394_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram3_run0.bind (run row26394Orientation.signs 26 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182))).map Grid.toRows)
private def box26394_5_gram3_run32 : Option (Grid 12) := box26394_5_gram3_run32Rows.map Grid.ofRows
private theorem box26394_5_gram3_run32_eq : (box26394_5_gram3_run0.bind (run row26394Orientation.signs 26 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182)) = box26394_5_gram3_run32 := by decide +kernel

private theorem box26394_5_gram3_run : box26394_5_gram2_left.bind (run row26394Orientation.signs 58 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182918286b1ba818271862192807198b1a56184a1829182908286b1ba81827190418621218071988297a1829182928021808297b175718471838143804390829280) = box26394_5_gram3_run32 :=
  run_from_eq row26394Orientation.signs 32 26 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182918286b1ba818271862192807198b1a56184a1829182908286b1ba81827190418621218071988297a1829182928021808297b175718471838143804390829280 box26394_5_gram3_run0_eq (box26394_5_gram3_run32_eq)

def box26394_5_gram3 : Tree 12 := .close 58 0x8062604286b18271428021808297928742b671b6b17561846084718286b182b1b481b2818271b261862176217198b1a56184a182918286b1ba818271862192807198b1a56184a1829182908286b1ba81827190418621218071988297a1829182928021808297b175718471838143804390829280
private theorem box26394_5_gram3_checked : box26394_5_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26394_5_gram3_run (by decide +kernel)

private def box26394_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_5_gram2_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_5_gram4_run0 : Option (Grid 12) := box26394_5_gram4_run0Rows.map Grid.ofRows
private theorem box26394_5_gram4_run0_eq : (box26394_5_gram2_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_5_gram4_run0 := by decide +kernel

private theorem box26394_5_gram4_run : box26394_5_gram2_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_5_gram4_run0 :=
  box26394_5_gram4_run0_eq

def box26394_5_gram4 : Tree 12 := .close 1 0x9084
private theorem box26394_5_gram4_checked : box26394_5_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box26394_5_gram4_run (by decide +kernel)

def box26394_5_gram2 : Tree 12 := .split 14 0x829790829280829792809082829792808297804384a7748390838043 4 8 (133723500441058) box26394_5_gram3 box26394_5_gram4
private theorem box26394_5_gram2_checked : box26394_5_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_5_gram2_run box26394_5_gram2_left_eq box26394_5_gram2_right_eq box26394_5_gram3_checked box26394_5_gram4_checked

def box26394_5_gram0 : Tree 12 := .split 9 0x92a38273807332107398216073a9a3989043 4 8 (99830564380057) box26394_5_gram1 box26394_5_gram2
private theorem box26394_5_gram0_checked : box26394_5_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_5_start = true :=
  Tree.checkToFrom_split_eq box26394_5_gram0_run box26394_5_gram0_left_eq box26394_5_gram0_right_eq box26394_5_gram1_checked box26394_5_gram2_checked

def box26394_5 : CoherenceTree 12 := .box box26394_5_gram0

theorem box26394_5_checked : box26394_5.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26394_5_gram0)
    box26394_5_start_eq box26394_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
