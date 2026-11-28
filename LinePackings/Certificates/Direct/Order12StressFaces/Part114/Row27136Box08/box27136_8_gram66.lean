module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram28_right.bind (run row27136Orientation.signs 12 0x713021308273807390438043327073403287937484737043))).map Grid.toRows)
private def box27136_8_gram66_run0 : Option (Grid 12) := box27136_8_gram66_run0Rows.map Grid.ofRows
private theorem box27136_8_gram66_run0_eq : (box27136_8_gram28_right.bind (run row27136Orientation.signs 12 0x713021308273807390438043327073403287937484737043)) = box27136_8_gram66_run0 := by decide +kernel

private theorem box27136_8_gram66_run : box27136_8_gram28_right.bind (run row27136Orientation.signs 12 0x713021308273807390438043327073403287937484737043) = box27136_8_gram66_run0 :=
  box27136_8_gram66_run0_eq

private def box27136_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram66_run0 0 0 4 7 (-44897307582731) false).map Grid.toRows)
private def box27136_8_gram66_left : Option (Grid 12) := box27136_8_gram66_leftRows.map Grid.ofRows
private theorem box27136_8_gram66_left_eq : splitChild? row27136Orientation.signs box27136_8_gram66_run0 0 0 4 7 (-44897307582731) false = box27136_8_gram66_left := by decide +kernel

private def box27136_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram66_run0 0 0 4 7 (-44897307582731) true).map Grid.toRows)
private def box27136_8_gram66_right : Option (Grid 12) := box27136_8_gram66_rightRows.map Grid.ofRows
private theorem box27136_8_gram66_right_eq : splitChild? row27136Orientation.signs box27136_8_gram66_run0 0 0 4 7 (-44897307582731) true = box27136_8_gram66_right := by decide +kernel

private def box27136_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram66_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_8_gram67_run0 : Option (Grid 12) := box27136_8_gram67_run0Rows.map Grid.ofRows
private theorem box27136_8_gram67_run0_eq : (box27136_8_gram66_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_8_gram67_run0 := by decide +kernel

private theorem box27136_8_gram67_run : box27136_8_gram66_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_8_gram67_run0 :=
  box27136_8_gram67_run0_eq

def box27136_8_gram67 : Tree 12 := .close 1 0x7043
private theorem box27136_8_gram67_checked : box27136_8_gram67.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram67_run (by decide +kernel)

private def box27136_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram66_right.bind (run row27136Orientation.signs 7 0x9276769292712180978182717140))).map Grid.toRows)
private def box27136_8_gram68_run0 : Option (Grid 12) := box27136_8_gram68_run0Rows.map Grid.ofRows
private theorem box27136_8_gram68_run0_eq : (box27136_8_gram66_right.bind (run row27136Orientation.signs 7 0x9276769292712180978182717140)) = box27136_8_gram68_run0 := by decide +kernel

private theorem box27136_8_gram68_run : box27136_8_gram66_right.bind (run row27136Orientation.signs 7 0x9276769292712180978182717140) = box27136_8_gram68_run0 :=
  box27136_8_gram68_run0_eq

private def box27136_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram68_run0 0 0 3 7 (181032096953105) false).map Grid.toRows)
private def box27136_8_gram68_left : Option (Grid 12) := box27136_8_gram68_leftRows.map Grid.ofRows
private theorem box27136_8_gram68_left_eq : splitChild? row27136Orientation.signs box27136_8_gram68_run0 0 0 3 7 (181032096953105) false = box27136_8_gram68_left := by decide +kernel

private def box27136_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram68_run0 0 0 3 7 (181032096953105) true).map Grid.toRows)
private def box27136_8_gram68_right : Option (Grid 12) := box27136_8_gram68_rightRows.map Grid.ofRows
private theorem box27136_8_gram68_right_eq : splitChild? row27136Orientation.signs box27136_8_gram68_run0 0 0 3 7 (181032096953105) true = box27136_8_gram68_right := by decide +kernel

private def box27136_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram68_left.bind (run row27136Orientation.signs 32 0x82717140823081307130213073203210328770838043829184902180914092768143804390628291849076406497927660747692607290629271218084306497927660748043769260729781927121806497927684738073714376929781927182717130))).map Grid.toRows)
private def box27136_8_gram69_run0 : Option (Grid 12) := box27136_8_gram69_run0Rows.map Grid.ofRows
private theorem box27136_8_gram69_run0_eq : (box27136_8_gram68_left.bind (run row27136Orientation.signs 32 0x82717140823081307130213073203210328770838043829184902180914092768143804390628291849076406497927660747692607290629271218084306497927660748043769260729781927121806497927684738073714376929781927182717130)) = box27136_8_gram69_run0 := by decide +kernel

private def box27136_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram69_run0.bind (run row27136Orientation.signs 18 0x827171408230813071302130732032103287708380438291849021809140927681438043))).map Grid.toRows)
private def box27136_8_gram69_run32 : Option (Grid 12) := box27136_8_gram69_run32Rows.map Grid.ofRows
private theorem box27136_8_gram69_run32_eq : (box27136_8_gram69_run0.bind (run row27136Orientation.signs 18 0x827171408230813071302130732032103287708380438291849021809140927681438043)) = box27136_8_gram69_run32 := by decide +kernel

private theorem box27136_8_gram69_run : box27136_8_gram68_left.bind (run row27136Orientation.signs 50 0x82717140823081307130213073203210328770838043829184902180914092768143804390628291849076406497927660747692607290629271218084306497927660748043769260729781927121806497927684738073714376929781927182717130) = box27136_8_gram69_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x82717140823081307130213073203210328770838043829184902180914092768143804390628291849076406497927660747692607290629271218084306497927660748043769260729781927121806497927684738073714376929781927182717130 box27136_8_gram69_run0_eq (box27136_8_gram69_run32_eq)

def box27136_8_gram69 : Tree 12 := .close 50 0x82717140823081307130213073203210328770838043829184902180914092768143804390628291849076406497927660747692607290629271218084306497927660748043769260729781927121806497927684738073714376929781927182717130
private theorem box27136_8_gram69_checked : box27136_8_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram69_run (by decide +kernel)

private def box27136_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram68_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_8_gram70_run0 : Option (Grid 12) := box27136_8_gram70_run0Rows.map Grid.ofRows
private theorem box27136_8_gram70_run0_eq : (box27136_8_gram68_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_8_gram70_run0 := by decide +kernel

private theorem box27136_8_gram70_run : box27136_8_gram68_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_8_gram70_run0 :=
  box27136_8_gram70_run0_eq

def box27136_8_gram70 : Tree 12 := .close 1 0x7043
private theorem box27136_8_gram70_checked : box27136_8_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram70_run (by decide +kernel)

def box27136_8_gram68 : Tree 12 := .split 7 0x9276769292712180978182717140 3 7 (181032096953105) box27136_8_gram69 box27136_8_gram70
private theorem box27136_8_gram68_checked : box27136_8_gram68.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram68_run box27136_8_gram68_left_eq box27136_8_gram68_right_eq box27136_8_gram69_checked box27136_8_gram70_checked

def box27136_8_gram66 : Tree 12 := .split 12 0x713021308273807390438043327073403287937484737043 4 7 (-44897307582731) box27136_8_gram67 box27136_8_gram68
theorem box27136_8_gram66_checked : box27136_8_gram66.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram66_run box27136_8_gram66_left_eq box27136_8_gram66_right_eq box27136_8_gram67_checked box27136_8_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
