module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17606_1_start : Option (Grid 12) := box17606_1_startRows.map Grid.ofRows
private theorem box17606_1_start_eq : (some (angleStart row17606Pattern row17606Cuts (204157319045446, 204526754952379))) = box17606_1_start := by decide +kernel

private def box17606_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_start.bind (run row17606Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17606_1_gram0_run0 : Option (Grid 12) := box17606_1_gram0_run0Rows.map Grid.ofRows
private theorem box17606_1_gram0_run0_eq : (box17606_1_start.bind (run row17606Orientation.signs 1 0x4031)) = box17606_1_gram0_run0 := by decide +kernel

private theorem box17606_1_gram0_run : box17606_1_start.bind (run row17606Orientation.signs 1 0x4031) = box17606_1_gram0_run0 :=
  box17606_1_gram0_run0_eq

private def box17606_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_run0 0 0 0 5 (112005162850217) false).map Grid.toRows)
private def box17606_1_gram0_left : Option (Grid 12) := box17606_1_gram0_leftRows.map Grid.ofRows
private theorem box17606_1_gram0_left_eq : splitChild? row17606Orientation.signs box17606_1_gram0_run0 0 0 0 5 (112005162850217) false = box17606_1_gram0_left := by decide +kernel

private def box17606_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_run0 0 0 0 5 (112005162850217) true).map Grid.toRows)
private def box17606_1_gram0_right : Option (Grid 12) := box17606_1_gram0_rightRows.map Grid.ofRows
private theorem box17606_1_gram0_right_eq : splitChild? row17606Orientation.signs box17606_1_gram0_run0 0 0 0 5 (112005162850217) true = box17606_1_gram0_right := by decide +kernel

private theorem box17606_1_gram1_run : box17606_1_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_1_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_1_gram0_left

private def box17606_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_left 0 0 1 5 (112005162850217) false).map Grid.toRows)
private def box17606_1_gram1_left : Option (Grid 12) := box17606_1_gram1_leftRows.map Grid.ofRows
private theorem box17606_1_gram1_left_eq : splitChild? row17606Orientation.signs box17606_1_gram0_left 0 0 1 5 (112005162850217) false = box17606_1_gram1_left := by decide +kernel

private def box17606_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_left 0 0 1 5 (112005162850217) true).map Grid.toRows)
private def box17606_1_gram1_right : Option (Grid 12) := box17606_1_gram1_rightRows.map Grid.ofRows
private theorem box17606_1_gram1_right_eq : splitChild? row17606Orientation.signs box17606_1_gram0_left 0 0 1 5 (112005162850217) true = box17606_1_gram1_right := by decide +kernel

private theorem box17606_1_gram2_run : box17606_1_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_1_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_1_gram1_left

private def box17606_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram1_left 0 0 0 5 (65744366799136) false).map Grid.toRows)
private def box17606_1_gram2_left : Option (Grid 12) := box17606_1_gram2_leftRows.map Grid.ofRows
private theorem box17606_1_gram2_left_eq : splitChild? row17606Orientation.signs box17606_1_gram1_left 0 0 0 5 (65744366799136) false = box17606_1_gram2_left := by decide +kernel

private def box17606_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram1_left 0 0 0 5 (65744366799136) true).map Grid.toRows)
private def box17606_1_gram2_right : Option (Grid 12) := box17606_1_gram2_rightRows.map Grid.ofRows
private theorem box17606_1_gram2_right_eq : splitChild? row17606Orientation.signs box17606_1_gram1_left 0 0 0 5 (65744366799136) true = box17606_1_gram2_right := by decide +kernel

private def box17606_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560))).map Grid.toRows)
private def box17606_1_gram3_run0 : Option (Grid 12) := box17606_1_gram3_run0Rows.map Grid.ofRows
private theorem box17606_1_gram3_run0_eq : (box17606_1_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560)) = box17606_1_gram3_run0 := by decide +kernel

private theorem box17606_1_gram3_run : box17606_1_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560) = box17606_1_gram3_run0 :=
  box17606_1_gram3_run0_eq

def box17606_1_gram3 : Tree 12 := .close 3 0x509797a59560
private theorem box17606_1_gram3_checked : box17606_1_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_1_gram3_run (by decide +kernel)

private def box17606_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram2_right.bind (run row17606Orientation.signs 9 0x8195985385b195608572605282b121505310))).map Grid.toRows)
private def box17606_1_gram4_run0 : Option (Grid 12) := box17606_1_gram4_run0Rows.map Grid.ofRows
private theorem box17606_1_gram4_run0_eq : (box17606_1_gram2_right.bind (run row17606Orientation.signs 9 0x8195985385b195608572605282b121505310)) = box17606_1_gram4_run0 := by decide +kernel

private theorem box17606_1_gram4_run : box17606_1_gram2_right.bind (run row17606Orientation.signs 9 0x8195985385b195608572605282b121505310) = box17606_1_gram4_run0 :=
  box17606_1_gram4_run0_eq

def box17606_1_gram4 : Tree 12 := .close 9 0x8195985385b195608572605282b121505310
private theorem box17606_1_gram4_checked : box17606_1_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_1_gram4_run (by decide +kernel)

def box17606_1_gram2 : Tree 12 := .split 0 0x0 0 5 (65744366799136) box17606_1_gram3 box17606_1_gram4
private theorem box17606_1_gram2_checked : box17606_1_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_1_gram2_run box17606_1_gram2_left_eq box17606_1_gram2_right_eq box17606_1_gram3_checked box17606_1_gram4_checked

private def box17606_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram1_right.bind (run row17606Orientation.signs 30 0x31203287739582b17590956097502150213053103210509797a5956095404051502194602130532051203210b1544051213051203210213032102150))).map Grid.toRows)
private def box17606_1_gram5_run0 : Option (Grid 12) := box17606_1_gram5_run0Rows.map Grid.ofRows
private theorem box17606_1_gram5_run0_eq : (box17606_1_gram1_right.bind (run row17606Orientation.signs 30 0x31203287739582b17590956097502150213053103210509797a5956095404051502194602130532051203210b1544051213051203210213032102150)) = box17606_1_gram5_run0 := by decide +kernel

private theorem box17606_1_gram5_run : box17606_1_gram1_right.bind (run row17606Orientation.signs 30 0x31203287739582b17590956097502150213053103210509797a5956095404051502194602130532051203210b1544051213051203210213032102150) = box17606_1_gram5_run0 :=
  box17606_1_gram5_run0_eq

def box17606_1_gram5 : Tree 12 := .close 30 0x31203287739582b17590956097502150213053103210509797a5956095404051502194602130532051203210b1544051213051203210213032102150
private theorem box17606_1_gram5_checked : box17606_1_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17606_1_gram5_run (by decide +kernel)

def box17606_1_gram1 : Tree 12 := .split 0 0x0 1 5 (112005162850217) box17606_1_gram2 box17606_1_gram5
private theorem box17606_1_gram1_checked : box17606_1_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_1_gram1_run box17606_1_gram1_left_eq box17606_1_gram1_right_eq box17606_1_gram2_checked box17606_1_gram5_checked

private theorem box17606_1_gram6_run : box17606_1_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_1_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_1_gram0_right

private def box17606_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_right 0 0 1 5 (112005162850217) false).map Grid.toRows)
private def box17606_1_gram6_left : Option (Grid 12) := box17606_1_gram6_leftRows.map Grid.ofRows
private theorem box17606_1_gram6_left_eq : splitChild? row17606Orientation.signs box17606_1_gram0_right 0 0 1 5 (112005162850217) false = box17606_1_gram6_left := by decide +kernel

private def box17606_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram0_right 0 0 1 5 (112005162850217) true).map Grid.toRows)
private def box17606_1_gram6_right : Option (Grid 12) := box17606_1_gram6_rightRows.map Grid.ofRows
private theorem box17606_1_gram6_right_eq : splitChild? row17606Orientation.signs box17606_1_gram0_right 0 0 1 5 (112005162850217) true = box17606_1_gram6_right := by decide +kernel

private def box17606_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram6_left.bind (run row17606Orientation.signs 10 0x82b1215050414031431040314310403143104051))).map Grid.toRows)
private def box17606_1_gram7_run0 : Option (Grid 12) := box17606_1_gram7_run0Rows.map Grid.ofRows
private theorem box17606_1_gram7_run0_eq : (box17606_1_gram6_left.bind (run row17606Orientation.signs 10 0x82b1215050414031431040314310403143104051)) = box17606_1_gram7_run0 := by decide +kernel

private theorem box17606_1_gram7_run : box17606_1_gram6_left.bind (run row17606Orientation.signs 10 0x82b1215050414031431040314310403143104051) = box17606_1_gram7_run0 :=
  box17606_1_gram7_run0_eq

private def box17606_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram7_run0 0 0 1 5 (65744366799136) false).map Grid.toRows)
private def box17606_1_gram7_left : Option (Grid 12) := box17606_1_gram7_leftRows.map Grid.ofRows
private theorem box17606_1_gram7_left_eq : splitChild? row17606Orientation.signs box17606_1_gram7_run0 0 0 1 5 (65744366799136) false = box17606_1_gram7_left := by decide +kernel

private def box17606_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram7_run0 0 0 1 5 (65744366799136) true).map Grid.toRows)
private def box17606_1_gram7_right : Option (Grid 12) := box17606_1_gram7_rightRows.map Grid.ofRows
private theorem box17606_1_gram7_right_eq : splitChild? row17606Orientation.signs box17606_1_gram7_run0 0 0 1 5 (65744366799136) true = box17606_1_gram7_right := by decide +kernel

private def box17606_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram7_left.bind (run row17606Orientation.signs 6 0x71a5a1857185a875715485b1))).map Grid.toRows)
private def box17606_1_gram8_run0 : Option (Grid 12) := box17606_1_gram8_run0Rows.map Grid.ofRows
private theorem box17606_1_gram8_run0_eq : (box17606_1_gram7_left.bind (run row17606Orientation.signs 6 0x71a5a1857185a875715485b1)) = box17606_1_gram8_run0 := by decide +kernel

private theorem box17606_1_gram8_run : box17606_1_gram7_left.bind (run row17606Orientation.signs 6 0x71a5a1857185a875715485b1) = box17606_1_gram8_run0 :=
  box17606_1_gram8_run0_eq

def box17606_1_gram8 : Tree 12 := .close 6 0x71a5a1857185a875715485b1
private theorem box17606_1_gram8_checked : box17606_1_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_1_gram8_run (by decide +kernel)

private def box17606_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram7_right.bind (run row17606Orientation.signs 11 0xa185a87585b1a58151a881a5a875b15485b185212150))).map Grid.toRows)
private def box17606_1_gram9_run0 : Option (Grid 12) := box17606_1_gram9_run0Rows.map Grid.ofRows
private theorem box17606_1_gram9_run0_eq : (box17606_1_gram7_right.bind (run row17606Orientation.signs 11 0xa185a87585b1a58151a881a5a875b15485b185212150)) = box17606_1_gram9_run0 := by decide +kernel

private theorem box17606_1_gram9_run : box17606_1_gram7_right.bind (run row17606Orientation.signs 11 0xa185a87585b1a58151a881a5a875b15485b185212150) = box17606_1_gram9_run0 :=
  box17606_1_gram9_run0_eq

def box17606_1_gram9 : Tree 12 := .close 11 0xa185a87585b1a58151a881a5a875b15485b185212150
private theorem box17606_1_gram9_checked : box17606_1_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_1_gram9_run (by decide +kernel)

def box17606_1_gram7 : Tree 12 := .split 10 0x82b1215050414031431040314310403143104051 1 5 (65744366799136) box17606_1_gram8 box17606_1_gram9
private theorem box17606_1_gram7_checked : box17606_1_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box17606_1_gram7_run box17606_1_gram7_left_eq box17606_1_gram7_right_eq box17606_1_gram8_checked box17606_1_gram9_checked

private theorem box17606_1_gram10_run : box17606_1_gram6_right.bind (run row17606Orientation.signs 0 0x0) = box17606_1_gram6_right :=
  run_from_zero row17606Orientation.signs 0 box17606_1_gram6_right

private def box17606_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram6_right 0 0 0 5 (158265958901298) false).map Grid.toRows)
private def box17606_1_gram10_left : Option (Grid 12) := box17606_1_gram10_leftRows.map Grid.ofRows
private theorem box17606_1_gram10_left_eq : splitChild? row17606Orientation.signs box17606_1_gram6_right 0 0 0 5 (158265958901298) false = box17606_1_gram10_left := by decide +kernel

private def box17606_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram6_right 0 0 0 5 (158265958901298) true).map Grid.toRows)
private def box17606_1_gram10_right : Option (Grid 12) := box17606_1_gram10_rightRows.map Grid.ofRows
private theorem box17606_1_gram10_right_eq : splitChild? row17606Orientation.signs box17606_1_gram6_right 0 0 0 5 (158265958901298) true = box17606_1_gram10_right := by decide +kernel

private def box17606_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram10_left.bind (run row17606Orientation.signs 28 0x8072905282b132808270213097a57095926580723280956070958072905282b1213097a5709592659560905297a592659560956292606052))).map Grid.toRows)
private def box17606_1_gram11_run0 : Option (Grid 12) := box17606_1_gram11_run0Rows.map Grid.ofRows
private theorem box17606_1_gram11_run0_eq : (box17606_1_gram10_left.bind (run row17606Orientation.signs 28 0x8072905282b132808270213097a57095926580723280956070958072905282b1213097a5709592659560905297a592659560956292606052)) = box17606_1_gram11_run0 := by decide +kernel

private theorem box17606_1_gram11_run : box17606_1_gram10_left.bind (run row17606Orientation.signs 28 0x8072905282b132808270213097a57095926580723280956070958072905282b1213097a5709592659560905297a592659560956292606052) = box17606_1_gram11_run0 :=
  box17606_1_gram11_run0_eq

private def box17606_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram11_run0 0 0 1 5 (158265958901298) false).map Grid.toRows)
private def box17606_1_gram11_left : Option (Grid 12) := box17606_1_gram11_leftRows.map Grid.ofRows
private theorem box17606_1_gram11_left_eq : splitChild? row17606Orientation.signs box17606_1_gram11_run0 0 0 1 5 (158265958901298) false = box17606_1_gram11_left := by decide +kernel

private def box17606_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram11_run0 0 0 1 5 (158265958901298) true).map Grid.toRows)
private def box17606_1_gram11_right : Option (Grid 12) := box17606_1_gram11_rightRows.map Grid.ofRows
private theorem box17606_1_gram11_right_eq : splitChild? row17606Orientation.signs box17606_1_gram11_run0 0 0 1 5 (158265958901298) true = box17606_1_gram11_right := by decide +kernel

private def box17606_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram11_left.bind (run row17606Orientation.signs 18 0x20877083807282b17380827021307320328773957095b154807282b13280956021505310))).map Grid.toRows)
private def box17606_1_gram12_run0 : Option (Grid 12) := box17606_1_gram12_run0Rows.map Grid.ofRows
private theorem box17606_1_gram12_run0_eq : (box17606_1_gram11_left.bind (run row17606Orientation.signs 18 0x20877083807282b17380827021307320328773957095b154807282b13280956021505310)) = box17606_1_gram12_run0 := by decide +kernel

private theorem box17606_1_gram12_run : box17606_1_gram11_left.bind (run row17606Orientation.signs 18 0x20877083807282b17380827021307320328773957095b154807282b13280956021505310) = box17606_1_gram12_run0 :=
  box17606_1_gram12_run0_eq

def box17606_1_gram12 : Tree 12 := .close 18 0x20877083807282b17380827021307320328773957095b154807282b13280956021505310
private theorem box17606_1_gram12_checked : box17606_1_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_1_gram12_run (by decide +kernel)

private def box17606_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram11_right.bind (run row17606Orientation.signs 18 0x3120328773952154425382b14321425021304320321097a5b15421544051956021305310))).map Grid.toRows)
private def box17606_1_gram13_run0 : Option (Grid 12) := box17606_1_gram13_run0Rows.map Grid.ofRows
private theorem box17606_1_gram13_run0_eq : (box17606_1_gram11_right.bind (run row17606Orientation.signs 18 0x3120328773952154425382b14321425021304320321097a5b15421544051956021305310)) = box17606_1_gram13_run0 := by decide +kernel

private theorem box17606_1_gram13_run : box17606_1_gram11_right.bind (run row17606Orientation.signs 18 0x3120328773952154425382b14321425021304320321097a5b15421544051956021305310) = box17606_1_gram13_run0 :=
  box17606_1_gram13_run0_eq

def box17606_1_gram13 : Tree 12 := .close 18 0x3120328773952154425382b14321425021304320321097a5b15421544051956021305310
private theorem box17606_1_gram13_checked : box17606_1_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box17606_1_gram13_run (by decide +kernel)

def box17606_1_gram11 : Tree 12 := .split 28 0x8072905282b132808270213097a57095926580723280956070958072905282b1213097a5709592659560905297a592659560956292606052 1 5 (158265958901298) box17606_1_gram12 box17606_1_gram13
private theorem box17606_1_gram11_checked : box17606_1_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_1_gram11_run box17606_1_gram11_left_eq box17606_1_gram11_right_eq box17606_1_gram12_checked box17606_1_gram13_checked

private def box17606_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram10_right.bind (run row17606Orientation.signs 32 0x539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534031634032404310539640524031425063404310403143104052403142504310403143103210605240525310))).map Grid.toRows)
private def box17606_1_gram14_run0 : Option (Grid 12) := box17606_1_gram14_run0Rows.map Grid.ofRows
private theorem box17606_1_gram14_run0_eq : (box17606_1_gram10_right.bind (run row17606Orientation.signs 32 0x539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534031634032404310539640524031425063404310403143104052403142504310403143103210605240525310)) = box17606_1_gram14_run0 := by decide +kernel

private def box17606_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram14_run0.bind (run row17606Orientation.signs 32 0x5396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240))).map Grid.toRows)
private def box17606_1_gram14_run32 : Option (Grid 12) := box17606_1_gram14_run32Rows.map Grid.ofRows
private theorem box17606_1_gram14_run32_eq : (box17606_1_gram14_run0.bind (run row17606Orientation.signs 32 0x5396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240)) = box17606_1_gram14_run32 := by decide +kernel

private def box17606_1_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram14_run32.bind (run row17606Orientation.signs 2 0x53964253))).map Grid.toRows)
private def box17606_1_gram14_run64 : Option (Grid 12) := box17606_1_gram14_run64Rows.map Grid.ofRows
private theorem box17606_1_gram14_run64_eq : (box17606_1_gram14_run32.bind (run row17606Orientation.signs 2 0x53964253)) = box17606_1_gram14_run64 := by decide +kernel

private theorem box17606_1_gram14_run : box17606_1_gram10_right.bind (run row17606Orientation.signs 66 0x539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534031634032404310539640524031425063404310403143104052403142504310403143103210605240525310) = box17606_1_gram14_run64 :=
  run_from_eq row17606Orientation.signs 32 34 0x539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534031634032404310539640524031425063404310403143104052403142504310403143103210605240525310 box17606_1_gram14_run0_eq (run_from_eq row17606Orientation.signs 32 2 0x5396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240 box17606_1_gram14_run32_eq (box17606_1_gram14_run64_eq))

private def box17606_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram14_run64 0 0 1 5 (158265958901298) false).map Grid.toRows)
private def box17606_1_gram14_left : Option (Grid 12) := box17606_1_gram14_leftRows.map Grid.ofRows
private theorem box17606_1_gram14_left_eq : splitChild? row17606Orientation.signs box17606_1_gram14_run64 0 0 1 5 (158265958901298) false = box17606_1_gram14_left := by decide +kernel

private def box17606_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_1_gram14_run64 0 0 1 5 (158265958901298) true).map Grid.toRows)
private def box17606_1_gram14_right : Option (Grid 12) := box17606_1_gram14_rightRows.map Grid.ofRows
private theorem box17606_1_gram14_right_eq : splitChild? row17606Orientation.signs box17606_1_gram14_run64 0 0 1 5 (158265958901298) true = box17606_1_gram14_right := by decide +kernel

private def box17606_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram14_left.bind (run row17606Orientation.signs 15 0x304143a9a38553b8a87585b1b32194603240b1544253853282b121505310))).map Grid.toRows)
private def box17606_1_gram15_run0 : Option (Grid 12) := box17606_1_gram15_run0Rows.map Grid.ofRows
private theorem box17606_1_gram15_run0_eq : (box17606_1_gram14_left.bind (run row17606Orientation.signs 15 0x304143a9a38553b8a87585b1b32194603240b1544253853282b121505310)) = box17606_1_gram15_run0 := by decide +kernel

private theorem box17606_1_gram15_run : box17606_1_gram14_left.bind (run row17606Orientation.signs 15 0x304143a9a38553b8a87585b1b32194603240b1544253853282b121505310) = box17606_1_gram15_run0 :=
  box17606_1_gram15_run0_eq

def box17606_1_gram15 : Tree 12 := .close 15 0x304143a9a38553b8a87585b1b32194603240b1544253853282b121505310
private theorem box17606_1_gram15_checked : box17606_1_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box17606_1_gram15_run (by decide +kernel)

private def box17606_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram14_right.bind (run row17606Orientation.signs 32 0x328773a5a3958253956282b19231213032105396926521b44253914395626342923143219460213032105396926521b442539543914340526342403143219460213032105396b154215442534052403163403240213053104310))).map Grid.toRows)
private def box17606_1_gram16_run0 : Option (Grid 12) := box17606_1_gram16_run0Rows.map Grid.ofRows
private theorem box17606_1_gram16_run0_eq : (box17606_1_gram14_right.bind (run row17606Orientation.signs 32 0x328773a5a3958253956282b19231213032105396926521b44253914395626342923143219460213032105396926521b442539543914340526342403143219460213032105396b154215442534052403163403240213053104310)) = box17606_1_gram16_run0 := by decide +kernel

private def box17606_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_1_gram16_run0.bind (run row17606Orientation.signs 13 0x328773a5a3958253956282b19231213032105396926521b44253))).map Grid.toRows)
private def box17606_1_gram16_run32 : Option (Grid 12) := box17606_1_gram16_run32Rows.map Grid.ofRows
private theorem box17606_1_gram16_run32_eq : (box17606_1_gram16_run0.bind (run row17606Orientation.signs 13 0x328773a5a3958253956282b19231213032105396926521b44253)) = box17606_1_gram16_run32 := by decide +kernel

private theorem box17606_1_gram16_run : box17606_1_gram14_right.bind (run row17606Orientation.signs 45 0x328773a5a3958253956282b19231213032105396926521b44253914395626342923143219460213032105396926521b442539543914340526342403143219460213032105396b154215442534052403163403240213053104310) = box17606_1_gram16_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0x328773a5a3958253956282b19231213032105396926521b44253914395626342923143219460213032105396926521b442539543914340526342403143219460213032105396b154215442534052403163403240213053104310 box17606_1_gram16_run0_eq (box17606_1_gram16_run32_eq)

def box17606_1_gram16 : Tree 12 := .close 45 0x328773a5a3958253956282b19231213032105396926521b44253914395626342923143219460213032105396926521b442539543914340526342403143219460213032105396b154215442534052403163403240213053104310
private theorem box17606_1_gram16_checked : box17606_1_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box17606_1_gram16_run (by decide +kernel)

def box17606_1_gram14 : Tree 12 := .split 66 0x539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534052403163403240431053964253405240316340324043105396425340524031634032404310539642534031634032404310539640524031425063404310403143104052403142504310403143103210605240525310 1 5 (158265958901298) box17606_1_gram15 box17606_1_gram16
private theorem box17606_1_gram14_checked : box17606_1_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_1_gram14_run box17606_1_gram14_left_eq box17606_1_gram14_right_eq box17606_1_gram15_checked box17606_1_gram16_checked

def box17606_1_gram10 : Tree 12 := .split 0 0x0 0 5 (158265958901298) box17606_1_gram11 box17606_1_gram14
private theorem box17606_1_gram10_checked : box17606_1_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_1_gram10_run box17606_1_gram10_left_eq box17606_1_gram10_right_eq box17606_1_gram11_checked box17606_1_gram14_checked

def box17606_1_gram6 : Tree 12 := .split 0 0x0 1 5 (112005162850217) box17606_1_gram7 box17606_1_gram10
private theorem box17606_1_gram6_checked : box17606_1_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_1_gram6_run box17606_1_gram6_left_eq box17606_1_gram6_right_eq box17606_1_gram7_checked box17606_1_gram10_checked

def box17606_1_gram0 : Tree 12 := .split 1 0x4031 0 5 (112005162850217) box17606_1_gram1 box17606_1_gram6
private theorem box17606_1_gram0_checked : box17606_1_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_1_start = true :=
  Tree.checkToFrom_split_eq box17606_1_gram0_run box17606_1_gram0_left_eq box17606_1_gram0_right_eq box17606_1_gram1_checked box17606_1_gram6_checked

def box17606_1 : CoherenceTree 12 := .box box17606_1_gram0

theorem box17606_1_checked : box17606_1.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17606_1_gram0)
    box17606_1_start_eq box17606_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
