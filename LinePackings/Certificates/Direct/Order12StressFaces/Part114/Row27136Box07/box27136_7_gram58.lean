module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07.Bounds

/-! # Gram checks for row 27136 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram28_right.bind (run row27136Orientation.signs 8 0x82738073607273407130213032877043))).map Grid.toRows)
private def box27136_7_gram58_run0 : Option (Grid 12) := box27136_7_gram58_run0Rows.map Grid.ofRows
private theorem box27136_7_gram58_run0_eq : (box27136_7_gram28_right.bind (run row27136Orientation.signs 8 0x82738073607273407130213032877043)) = box27136_7_gram58_run0 := by decide +kernel

private theorem box27136_7_gram58_run : box27136_7_gram28_right.bind (run row27136Orientation.signs 8 0x82738073607273407130213032877043) = box27136_7_gram58_run0 :=
  box27136_7_gram58_run0_eq

private def box27136_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram58_run0 0 0 4 7 (-43996070599841) false).map Grid.toRows)
private def box27136_7_gram58_left : Option (Grid 12) := box27136_7_gram58_leftRows.map Grid.ofRows
private theorem box27136_7_gram58_left_eq : splitChild? row27136Orientation.signs box27136_7_gram58_run0 0 0 4 7 (-43996070599841) false = box27136_7_gram58_left := by decide +kernel

private def box27136_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram58_run0 0 0 4 7 (-43996070599841) true).map Grid.toRows)
private def box27136_7_gram58_right : Option (Grid 12) := box27136_7_gram58_rightRows.map Grid.ofRows
private theorem box27136_7_gram58_right_eq : splitChild? row27136Orientation.signs box27136_7_gram58_run0 0 0 4 7 (-43996070599841) true = box27136_7_gram58_right := by decide +kernel

private def box27136_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram58_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_7_gram59_run0 : Option (Grid 12) := box27136_7_gram59_run0Rows.map Grid.ofRows
private theorem box27136_7_gram59_run0_eq : (box27136_7_gram58_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_7_gram59_run0 := by decide +kernel

private theorem box27136_7_gram59_run : box27136_7_gram58_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_7_gram59_run0 :=
  box27136_7_gram59_run0_eq

def box27136_7_gram59 : Tree 12 := .close 1 0x7043
private theorem box27136_7_gram59_checked : box27136_7_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram59_run (by decide +kernel)

private def box27136_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram58_right.bind (run row27136Orientation.signs 3 0x218082717140))).map Grid.toRows)
private def box27136_7_gram60_run0 : Option (Grid 12) := box27136_7_gram60_run0Rows.map Grid.ofRows
private theorem box27136_7_gram60_run0_eq : (box27136_7_gram58_right.bind (run row27136Orientation.signs 3 0x218082717140)) = box27136_7_gram60_run0 := by decide +kernel

private theorem box27136_7_gram60_run : box27136_7_gram58_right.bind (run row27136Orientation.signs 3 0x218082717140) = box27136_7_gram60_run0 :=
  box27136_7_gram60_run0_eq

private def box27136_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram60_run0 0 0 3 7 (182222114261243) false).map Grid.toRows)
private def box27136_7_gram60_left : Option (Grid 12) := box27136_7_gram60_leftRows.map Grid.ofRows
private theorem box27136_7_gram60_left_eq : splitChild? row27136Orientation.signs box27136_7_gram60_run0 0 0 3 7 (182222114261243) false = box27136_7_gram60_left := by decide +kernel

private def box27136_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram60_run0 0 0 3 7 (182222114261243) true).map Grid.toRows)
private def box27136_7_gram60_right : Option (Grid 12) := box27136_7_gram60_rightRows.map Grid.ofRows
private theorem box27136_7_gram60_right_eq : splitChild? row27136Orientation.signs box27136_7_gram60_run0 0 0 3 7 (182222114261243) true = box27136_7_gram60_right := by decide +kernel

private def box27136_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram60_left.bind (run row27136Orientation.signs 32 0x74624281827184906490423081307130213032876074708380439062829184906490218076409140321064979276607490627640649792766074769282919271218064979276804376929781927182712180927684738073714376929781927182717130))).map Grid.toRows)
private def box27136_7_gram61_run0 : Option (Grid 12) := box27136_7_gram61_run0Rows.map Grid.ofRows
private theorem box27136_7_gram61_run0_eq : (box27136_7_gram60_left.bind (run row27136Orientation.signs 32 0x74624281827184906490423081307130213032876074708380439062829184906490218076409140321064979276607490627640649792766074769282919271218064979276804376929781927182712180927684738073714376929781927182717130)) = box27136_7_gram61_run0 := by decide +kernel

private def box27136_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram61_run0.bind (run row27136Orientation.signs 18 0x746242818271849064904230813071302130328760747083804390628291849064902180))).map Grid.toRows)
private def box27136_7_gram61_run32 : Option (Grid 12) := box27136_7_gram61_run32Rows.map Grid.ofRows
private theorem box27136_7_gram61_run32_eq : (box27136_7_gram61_run0.bind (run row27136Orientation.signs 18 0x746242818271849064904230813071302130328760747083804390628291849064902180)) = box27136_7_gram61_run32 := by decide +kernel

private theorem box27136_7_gram61_run : box27136_7_gram60_left.bind (run row27136Orientation.signs 50 0x74624281827184906490423081307130213032876074708380439062829184906490218076409140321064979276607490627640649792766074769282919271218064979276804376929781927182712180927684738073714376929781927182717130) = box27136_7_gram61_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x74624281827184906490423081307130213032876074708380439062829184906490218076409140321064979276607490627640649792766074769282919271218064979276804376929781927182712180927684738073714376929781927182717130 box27136_7_gram61_run0_eq (box27136_7_gram61_run32_eq)

def box27136_7_gram61 : Tree 12 := .close 50 0x74624281827184906490423081307130213032876074708380439062829184906490218076409140321064979276607490627640649792766074769282919271218064979276804376929781927182712180927684738073714376929781927182717130
private theorem box27136_7_gram61_checked : box27136_7_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box27136_7_gram61_run (by decide +kernel)

private def box27136_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram60_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_7_gram62_run0 : Option (Grid 12) := box27136_7_gram62_run0Rows.map Grid.ofRows
private theorem box27136_7_gram62_run0_eq : (box27136_7_gram60_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_7_gram62_run0 := by decide +kernel

private theorem box27136_7_gram62_run : box27136_7_gram60_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_7_gram62_run0 :=
  box27136_7_gram62_run0_eq

def box27136_7_gram62 : Tree 12 := .close 1 0x7043
private theorem box27136_7_gram62_checked : box27136_7_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box27136_7_gram62_run (by decide +kernel)

def box27136_7_gram60 : Tree 12 := .split 3 0x218082717140 3 7 (182222114261243) box27136_7_gram61 box27136_7_gram62
private theorem box27136_7_gram60_checked : box27136_7_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram60_run box27136_7_gram60_left_eq box27136_7_gram60_right_eq box27136_7_gram61_checked box27136_7_gram62_checked

def box27136_7_gram58 : Tree 12 := .split 8 0x82738073607273407130213032877043 4 7 (-43996070599841) box27136_7_gram59 box27136_7_gram60
theorem box27136_7_gram58_checked : box27136_7_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_7_gram58_run box27136_7_gram58_left_eq box27136_7_gram58_right_eq box27136_7_gram59_checked box27136_7_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
