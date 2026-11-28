module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1352_left.bind (run row27686Orientation.signs 7 0x9173917497839830807387a17031))).map Grid.toRows)
private def box27686_31_gram1353_run0 : Option (Grid 12) := box27686_31_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1353_run0_eq : (box27686_31_gram1352_left.bind (run row27686Orientation.signs 7 0x9173917497839830807387a17031)) = box27686_31_gram1353_run0 := by decide +kernel

private theorem box27686_31_gram1353_run : box27686_31_gram1352_left.bind (run row27686Orientation.signs 7 0x9173917497839830807387a17031) = box27686_31_gram1353_run0 :=
  box27686_31_gram1353_run0_eq

private def box27686_31_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1353_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram1353_left : Option (Grid 12) := box27686_31_gram1353_leftRows.map Grid.ofRows
private theorem box27686_31_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1353_run0 0 0 3 7 (57385793225457) false = box27686_31_gram1353_left := by decide +kernel

private def box27686_31_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1353_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram1353_right : Option (Grid 12) := box27686_31_gram1353_rightRows.map Grid.ofRows
private theorem box27686_31_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1353_run0 0 0 3 7 (57385793225457) true = box27686_31_gram1353_right := by decide +kernel

private def box27686_31_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1353_left.bind (run row27686Orientation.signs 28 0x91749173978198719731819098107194917497838173807387a180919031719481939173981091749783807387a198109174978381737031))).map Grid.toRows)
private def box27686_31_gram1354_run0 : Option (Grid 12) := box27686_31_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1354_run0_eq : (box27686_31_gram1353_left.bind (run row27686Orientation.signs 28 0x91749173978198719731819098107194917497838173807387a180919031719481939173981091749783807387a198109174978381737031)) = box27686_31_gram1354_run0 := by decide +kernel

private theorem box27686_31_gram1354_run : box27686_31_gram1353_left.bind (run row27686Orientation.signs 28 0x91749173978198719731819098107194917497838173807387a180919031719481939173981091749783807387a198109174978381737031) = box27686_31_gram1354_run0 :=
  box27686_31_gram1354_run0_eq

def box27686_31_gram1354 : Tree 12 := .close 28 0x91749173978198719731819098107194917497838173807387a180919031719481939173981091749783807387a198109174978381737031
private theorem box27686_31_gram1354_checked : box27686_31_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1353_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1354_run (by decide +kernel)

private def box27686_31_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1353_right.bind (run row27686Orientation.signs 21 0x87a1879197317194917481939783917387a1981091748193978391739810917497838073987197317031))).map Grid.toRows)
private def box27686_31_gram1355_run0 : Option (Grid 12) := box27686_31_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1355_run0_eq : (box27686_31_gram1353_right.bind (run row27686Orientation.signs 21 0x87a1879197317194917481939783917387a1981091748193978391739810917497838073987197317031)) = box27686_31_gram1355_run0 := by decide +kernel

private theorem box27686_31_gram1355_run : box27686_31_gram1353_right.bind (run row27686Orientation.signs 21 0x87a1879197317194917481939783917387a1981091748193978391739810917497838073987197317031) = box27686_31_gram1355_run0 :=
  box27686_31_gram1355_run0_eq

def box27686_31_gram1355 : Tree 12 := .close 21 0x87a1879197317194917481939783917387a1981091748193978391739810917497838073987197317031
private theorem box27686_31_gram1355_checked : box27686_31_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1353_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1355_run (by decide +kernel)

def box27686_31_gram1353 : Tree 12 := .split 7 0x9173917497839830807387a17031 3 7 (57385793225457) box27686_31_gram1354 box27686_31_gram1355
theorem box27686_31_gram1353_checked : box27686_31_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1352_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1353_run box27686_31_gram1353_left_eq box27686_31_gram1353_right_eq box27686_31_gram1354_checked box27686_31_gram1355_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
