module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

/-! # Gram checks for row 27136 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram22_right.bind (run row27136Orientation.signs 13 0x2180804382717140743071302130847382738073734032877043))).map Grid.toRows)
private def box27136_9_gram72_run0 : Option (Grid 12) := box27136_9_gram72_run0Rows.map Grid.ofRows
private theorem box27136_9_gram72_run0_eq : (box27136_9_gram22_right.bind (run row27136Orientation.signs 13 0x2180804382717140743071302130847382738073734032877043)) = box27136_9_gram72_run0 := by decide +kernel

private theorem box27136_9_gram72_run : box27136_9_gram22_right.bind (run row27136Orientation.signs 13 0x2180804382717140743071302130847382738073734032877043) = box27136_9_gram72_run0 :=
  box27136_9_gram72_run0_eq

private def box27136_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram72_run0 0 0 4 7 (-45932222504440) false).map Grid.toRows)
private def box27136_9_gram72_left : Option (Grid 12) := box27136_9_gram72_leftRows.map Grid.ofRows
private theorem box27136_9_gram72_left_eq : splitChild? row27136Orientation.signs box27136_9_gram72_run0 0 0 4 7 (-45932222504440) false = box27136_9_gram72_left := by decide +kernel

private def box27136_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram72_run0 0 0 4 7 (-45932222504440) true).map Grid.toRows)
private def box27136_9_gram72_right : Option (Grid 12) := box27136_9_gram72_rightRows.map Grid.ofRows
private theorem box27136_9_gram72_right_eq : splitChild? row27136Orientation.signs box27136_9_gram72_run0 0 0 4 7 (-45932222504440) true = box27136_9_gram72_right := by decide +kernel

private def box27136_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram72_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_9_gram73_run0 : Option (Grid 12) := box27136_9_gram73_run0Rows.map Grid.ofRows
private theorem box27136_9_gram73_run0_eq : (box27136_9_gram72_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_9_gram73_run0 := by decide +kernel

private theorem box27136_9_gram73_run : box27136_9_gram72_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_9_gram73_run0 :=
  box27136_9_gram73_run0_eq

def box27136_9_gram73 : Tree 12 := .close 1 0x7043
private theorem box27136_9_gram73_checked : box27136_9_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram73_run (by decide +kernel)

private def box27136_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram72_right.bind (run row27136Orientation.signs 12 0x649792769043769260729271927693747692978192717140))).map Grid.toRows)
private def box27136_9_gram74_run0 : Option (Grid 12) := box27136_9_gram74_run0Rows.map Grid.ofRows
private theorem box27136_9_gram74_run0_eq : (box27136_9_gram72_right.bind (run row27136Orientation.signs 12 0x649792769043769260729271927693747692978192717140)) = box27136_9_gram74_run0 := by decide +kernel

private theorem box27136_9_gram74_run : box27136_9_gram72_right.bind (run row27136Orientation.signs 12 0x649792769043769260729271927693747692978192717140) = box27136_9_gram74_run0 :=
  box27136_9_gram74_run0_eq

private def box27136_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram74_run0 0 0 3 7 (179715302064228) false).map Grid.toRows)
private def box27136_9_gram74_left : Option (Grid 12) := box27136_9_gram74_leftRows.map Grid.ofRows
private theorem box27136_9_gram74_left_eq : splitChild? row27136Orientation.signs box27136_9_gram74_run0 0 0 3 7 (179715302064228) false = box27136_9_gram74_left := by decide +kernel

private def box27136_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram74_run0 0 0 3 7 (179715302064228) true).map Grid.toRows)
private def box27136_9_gram74_right : Option (Grid 12) := box27136_9_gram74_rightRows.map Grid.ofRows
private theorem box27136_9_gram74_right_eq : splitChild? row27136Orientation.signs box27136_9_gram74_run0 0 0 3 7 (179715302064228) true = box27136_9_gram74_right := by decide +kernel

private def box27136_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram74_left.bind (run row27136Orientation.signs 32 0x704374627062428182718490649081907130213032876074708380436072906282919281827184906490218076409140321064974297927660748143804360729062927184902180764084306497927660748043769260729062978192712180649792769174607484738073714376929781927182717130))).map Grid.toRows)
private def box27136_9_gram75_run0 : Option (Grid 12) := box27136_9_gram75_run0Rows.map Grid.ofRows
private theorem box27136_9_gram75_run0_eq : (box27136_9_gram74_left.bind (run row27136Orientation.signs 32 0x704374627062428182718490649081907130213032876074708380436072906282919281827184906490218076409140321064974297927660748143804360729062927184902180764084306497927660748043769260729062978192712180649792769174607484738073714376929781927182717130)) = box27136_9_gram75_run0 := by decide +kernel

private def box27136_9_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram75_run0.bind (run row27136Orientation.signs 28 0x7043746270624281827184906490819071302130328760747083804360729062829192818271849064902180764091403210649742979276))).map Grid.toRows)
private def box27136_9_gram75_run32 : Option (Grid 12) := box27136_9_gram75_run32Rows.map Grid.ofRows
private theorem box27136_9_gram75_run32_eq : (box27136_9_gram75_run0.bind (run row27136Orientation.signs 28 0x7043746270624281827184906490819071302130328760747083804360729062829192818271849064902180764091403210649742979276)) = box27136_9_gram75_run32 := by decide +kernel

private theorem box27136_9_gram75_run : box27136_9_gram74_left.bind (run row27136Orientation.signs 60 0x704374627062428182718490649081907130213032876074708380436072906282919281827184906490218076409140321064974297927660748143804360729062927184902180764084306497927660748043769260729062978192712180649792769174607484738073714376929781927182717130) = box27136_9_gram75_run32 :=
  run_from_eq row27136Orientation.signs 32 28 0x704374627062428182718490649081907130213032876074708380436072906282919281827184906490218076409140321064974297927660748143804360729062927184902180764084306497927660748043769260729062978192712180649792769174607484738073714376929781927182717130 box27136_9_gram75_run0_eq (box27136_9_gram75_run32_eq)

def box27136_9_gram75 : Tree 12 := .close 60 0x704374627062428182718490649081907130213032876074708380436072906282919281827184906490218076409140321064974297927660748143804360729062927184902180764084306497927660748043769260729062978192712180649792769174607484738073714376929781927182717130
private theorem box27136_9_gram75_checked : box27136_9_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram75_run (by decide +kernel)

private def box27136_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram74_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_9_gram76_run0 : Option (Grid 12) := box27136_9_gram76_run0Rows.map Grid.ofRows
private theorem box27136_9_gram76_run0_eq : (box27136_9_gram74_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_9_gram76_run0 := by decide +kernel

private theorem box27136_9_gram76_run : box27136_9_gram74_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_9_gram76_run0 :=
  box27136_9_gram76_run0_eq

def box27136_9_gram76 : Tree 12 := .close 1 0x7043
private theorem box27136_9_gram76_checked : box27136_9_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram76_run (by decide +kernel)

def box27136_9_gram74 : Tree 12 := .split 12 0x649792769043769260729271927693747692978192717140 3 7 (179715302064228) box27136_9_gram75 box27136_9_gram76
private theorem box27136_9_gram74_checked : box27136_9_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram74_run box27136_9_gram74_left_eq box27136_9_gram74_right_eq box27136_9_gram75_checked box27136_9_gram76_checked

def box27136_9_gram72 : Tree 12 := .split 13 0x2180804382717140743071302130847382738073734032877043 4 7 (-45932222504440) box27136_9_gram73 box27136_9_gram74
theorem box27136_9_gram72_checked : box27136_9_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram72_run box27136_9_gram72_left_eq box27136_9_gram72_right_eq box27136_9_gram73_checked box27136_9_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
