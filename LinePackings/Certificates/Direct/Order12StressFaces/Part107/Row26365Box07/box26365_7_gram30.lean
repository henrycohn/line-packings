module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_7_gram30_run : box26365_7_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram2_right

private def box26365_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram2_right 0 0 2 4 (-144312247280537) false).map Grid.toRows)
private def box26365_7_gram30_left : Option (Grid 12) := box26365_7_gram30_leftRows.map Grid.ofRows
private theorem box26365_7_gram30_left_eq : splitChild? row26365Orientation.signs box26365_7_gram2_right 0 0 2 4 (-144312247280537) false = box26365_7_gram30_left := by decide +kernel

private def box26365_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram2_right 0 0 2 4 (-144312247280537) true).map Grid.toRows)
private def box26365_7_gram30_right : Option (Grid 12) := box26365_7_gram30_rightRows.map Grid.ofRows
private theorem box26365_7_gram30_right_eq : splitChild? row26365Orientation.signs box26365_7_gram2_right 0 0 2 4 (-144312247280537) true = box26365_7_gram30_right := by decide +kernel

private def box26365_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram30_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_7_gram31_run0 : Option (Grid 12) := box26365_7_gram31_run0Rows.map Grid.ofRows
private theorem box26365_7_gram31_run0_eq : (box26365_7_gram30_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_7_gram31_run0 := by decide +kernel

private theorem box26365_7_gram31_run : box26365_7_gram30_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_7_gram31_run0 :=
  box26365_7_gram31_run0_eq

def box26365_7_gram31 : Tree 12 := .close 1 0x4120
private theorem box26365_7_gram31_checked : box26365_7_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram31_run (by decide +kernel)

private def box26365_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram30_right.bind (run row26365Orientation.signs 14 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a165a261))).map Grid.toRows)
private def box26365_7_gram32_run0 : Option (Grid 12) := box26365_7_gram32_run0Rows.map Grid.ofRows
private theorem box26365_7_gram32_run0_eq : (box26365_7_gram30_right.bind (run row26365Orientation.signs 14 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a165a261)) = box26365_7_gram32_run0 := by decide +kernel

private theorem box26365_7_gram32_run : box26365_7_gram30_right.bind (run row26365Orientation.signs 14 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a165a261) = box26365_7_gram32_run0 :=
  box26365_7_gram32_run0_eq

private def box26365_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram32_run0 0 0 2 9 (-137144582048528) false).map Grid.toRows)
private def box26365_7_gram32_left : Option (Grid 12) := box26365_7_gram32_leftRows.map Grid.ofRows
private theorem box26365_7_gram32_left_eq : splitChild? row26365Orientation.signs box26365_7_gram32_run0 0 0 2 9 (-137144582048528) false = box26365_7_gram32_left := by decide +kernel

private def box26365_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram32_run0 0 0 2 9 (-137144582048528) true).map Grid.toRows)
private def box26365_7_gram32_right : Option (Grid 12) := box26365_7_gram32_rightRows.map Grid.ofRows
private theorem box26365_7_gram32_right_eq : splitChild? row26365Orientation.signs box26365_7_gram32_run0 0 0 2 9 (-137144582048528) true = box26365_7_gram32_right := by decide +kernel

private theorem box26365_7_gram33_run : box26365_7_gram32_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram32_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram32_left

private def box26365_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram32_left 0 0 2 4 (-126785036693642) false).map Grid.toRows)
private def box26365_7_gram33_left : Option (Grid 12) := box26365_7_gram33_leftRows.map Grid.ofRows
private theorem box26365_7_gram33_left_eq : splitChild? row26365Orientation.signs box26365_7_gram32_left 0 0 2 4 (-126785036693642) false = box26365_7_gram33_left := by decide +kernel

private def box26365_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram32_left 0 0 2 4 (-126785036693642) true).map Grid.toRows)
private def box26365_7_gram33_right : Option (Grid 12) := box26365_7_gram33_rightRows.map Grid.ofRows
private theorem box26365_7_gram33_right_eq : splitChild? row26365Orientation.signs box26365_7_gram32_left 0 0 2 4 (-126785036693642) true = box26365_7_gram33_right := by decide +kernel

private def box26365_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram33_left.bind (run row26365Orientation.signs 30 0xa953a742a251a3215321a386a186a251a821a297a186a165704265a1a951a251a82163409140a297a186639452937492964290429132a82132402140))).map Grid.toRows)
private def box26365_7_gram34_run0 : Option (Grid 12) := box26365_7_gram34_run0Rows.map Grid.ofRows
private theorem box26365_7_gram34_run0_eq : (box26365_7_gram33_left.bind (run row26365Orientation.signs 30 0xa953a742a251a3215321a386a186a251a821a297a186a165704265a1a951a251a82163409140a297a186639452937492964290429132a82132402140)) = box26365_7_gram34_run0 := by decide +kernel

private theorem box26365_7_gram34_run : box26365_7_gram33_left.bind (run row26365Orientation.signs 30 0xa953a742a251a3215321a386a186a251a821a297a186a165704265a1a951a251a82163409140a297a186639452937492964290429132a82132402140) = box26365_7_gram34_run0 :=
  box26365_7_gram34_run0_eq

private def box26365_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram34_run0 0 0 2 9 (-148744380106103) false).map Grid.toRows)
private def box26365_7_gram34_left : Option (Grid 12) := box26365_7_gram34_leftRows.map Grid.ofRows
private theorem box26365_7_gram34_left_eq : splitChild? row26365Orientation.signs box26365_7_gram34_run0 0 0 2 9 (-148744380106103) false = box26365_7_gram34_left := by decide +kernel

private def box26365_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram34_run0 0 0 2 9 (-148744380106103) true).map Grid.toRows)
private def box26365_7_gram34_right : Option (Grid 12) := box26365_7_gram34_rightRows.map Grid.ofRows
private theorem box26365_7_gram34_right_eq : splitChild? row26365Orientation.signs box26365_7_gram34_run0 0 0 2 9 (-148744380106103) true = box26365_7_gram34_right := by decide +kernel

private def box26365_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram34_left.bind (run row26365Orientation.signs 32 0x82b7b281876171407130b1a982a67196b1a591a5a19573927092a962b532a951a2519041a821a297b28791a5a19573645293a9628761a25153219140a2977196719452937692749290729642))).map Grid.toRows)
private def box26365_7_gram35_run0 : Option (Grid 12) := box26365_7_gram35_run0Rows.map Grid.ofRows
private theorem box26365_7_gram35_run0_eq : (box26365_7_gram34_left.bind (run row26365Orientation.signs 32 0x82b7b281876171407130b1a982a67196b1a591a5a19573927092a962b532a951a2519041a821a297b28791a5a19573645293a9628761a25153219140a2977196719452937692749290729642)) = box26365_7_gram35_run0 := by decide +kernel

private def box26365_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram35_run0.bind (run row26365Orientation.signs 6 0x82b7b281876171407130b1a9))).map Grid.toRows)
private def box26365_7_gram35_run32 : Option (Grid 12) := box26365_7_gram35_run32Rows.map Grid.ofRows
private theorem box26365_7_gram35_run32_eq : (box26365_7_gram35_run0.bind (run row26365Orientation.signs 6 0x82b7b281876171407130b1a9)) = box26365_7_gram35_run32 := by decide +kernel

private theorem box26365_7_gram35_run : box26365_7_gram34_left.bind (run row26365Orientation.signs 38 0x82b7b281876171407130b1a982a67196b1a591a5a19573927092a962b532a951a2519041a821a297b28791a5a19573645293a9628761a25153219140a2977196719452937692749290729642) = box26365_7_gram35_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0x82b7b281876171407130b1a982a67196b1a591a5a19573927092a962b532a951a2519041a821a297b28791a5a19573645293a9628761a25153219140a2977196719452937692749290729642 box26365_7_gram35_run0_eq (box26365_7_gram35_run32_eq)

def box26365_7_gram35 : Tree 12 := .close 38 0x82b7b281876171407130b1a982a67196b1a591a5a19573927092a962b532a951a2519041a821a297b28791a5a19573645293a9628761a25153219140a2977196719452937692749290729642
private theorem box26365_7_gram35_checked : box26365_7_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram35_run (by decide +kernel)

private def box26365_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram34_right.bind (run row26365Orientation.signs 10 0xa195a962a2519140a29791a552939072a9629642))).map Grid.toRows)
private def box26365_7_gram36_run0 : Option (Grid 12) := box26365_7_gram36_run0Rows.map Grid.ofRows
private theorem box26365_7_gram36_run0_eq : (box26365_7_gram34_right.bind (run row26365Orientation.signs 10 0xa195a962a2519140a29791a552939072a9629642)) = box26365_7_gram36_run0 := by decide +kernel

private theorem box26365_7_gram36_run : box26365_7_gram34_right.bind (run row26365Orientation.signs 10 0xa195a962a2519140a29791a552939072a9629642) = box26365_7_gram36_run0 :=
  box26365_7_gram36_run0_eq

def box26365_7_gram36 : Tree 12 := .close 10 0xa195a962a2519140a29791a552939072a9629642
private theorem box26365_7_gram36_checked : box26365_7_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram36_run (by decide +kernel)

def box26365_7_gram34 : Tree 12 := .split 30 0xa953a742a251a3215321a386a186a251a821a297a186a165704265a1a951a251a82163409140a297a186639452937492964290429132a82132402140 2 9 (-148744380106103) box26365_7_gram35 box26365_7_gram36
private theorem box26365_7_gram34_checked : box26365_7_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram34_run box26365_7_gram34_left_eq box26365_7_gram34_right_eq box26365_7_gram35_checked box26365_7_gram36_checked

private def box26365_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram33_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_7_gram37_run0 : Option (Grid 12) := box26365_7_gram37_run0Rows.map Grid.ofRows
private theorem box26365_7_gram37_run0_eq : (box26365_7_gram33_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_7_gram37_run0 := by decide +kernel

private theorem box26365_7_gram37_run : box26365_7_gram33_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_7_gram37_run0 :=
  box26365_7_gram37_run0_eq

private def box26365_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram37_run0 0 0 2 9 (-148744380106103) false).map Grid.toRows)
private def box26365_7_gram37_left : Option (Grid 12) := box26365_7_gram37_leftRows.map Grid.ofRows
private theorem box26365_7_gram37_left_eq : splitChild? row26365Orientation.signs box26365_7_gram37_run0 0 0 2 9 (-148744380106103) false = box26365_7_gram37_left := by decide +kernel

private def box26365_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram37_run0 0 0 2 9 (-148744380106103) true).map Grid.toRows)
private def box26365_7_gram37_right : Option (Grid 12) := box26365_7_gram37_rightRows.map Grid.ofRows
private theorem box26365_7_gram37_right_eq : splitChild? row26365Orientation.signs box26365_7_gram37_run0 0 0 2 9 (-148744380106103) true = box26365_7_gram37_right := by decide +kernel

private def box26365_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram37_left.bind (run row26365Orientation.signs 16 0xa821a165219465a1a261904191409130a297a1869072a7427042a821a2977492))).map Grid.toRows)
private def box26365_7_gram38_run0 : Option (Grid 12) := box26365_7_gram38_run0Rows.map Grid.ofRows
private theorem box26365_7_gram38_run0_eq : (box26365_7_gram37_left.bind (run row26365Orientation.signs 16 0xa821a165219465a1a261904191409130a297a1869072a7427042a821a2977492)) = box26365_7_gram38_run0 := by decide +kernel

private theorem box26365_7_gram38_run : box26365_7_gram37_left.bind (run row26365Orientation.signs 16 0xa821a165219465a1a261904191409130a297a1869072a7427042a821a2977492) = box26365_7_gram38_run0 :=
  box26365_7_gram38_run0_eq

private def box26365_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram38_run0 0 0 2 4 (-118021431400195) false).map Grid.toRows)
private def box26365_7_gram38_left : Option (Grid 12) := box26365_7_gram38_leftRows.map Grid.ofRows
private theorem box26365_7_gram38_left_eq : splitChild? row26365Orientation.signs box26365_7_gram38_run0 0 0 2 4 (-118021431400195) false = box26365_7_gram38_left := by decide +kernel

private def box26365_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram38_run0 0 0 2 4 (-118021431400195) true).map Grid.toRows)
private def box26365_7_gram38_right : Option (Grid 12) := box26365_7_gram38_rightRows.map Grid.ofRows
private theorem box26365_7_gram38_right_eq : splitChild? row26365Orientation.signs box26365_7_gram38_run0 0 0 2 4 (-118021431400195) true = box26365_7_gram38_right := by decide +kernel

private def box26365_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram38_left.bind (run row26365Orientation.signs 29 0x742070929042904191a5a962a251a186619491a5a962a251a2975293a742a2515321a18661942194529391407492907296427042a82132402140))).map Grid.toRows)
private def box26365_7_gram39_run0 : Option (Grid 12) := box26365_7_gram39_run0Rows.map Grid.ofRows
private theorem box26365_7_gram39_run0_eq : (box26365_7_gram38_left.bind (run row26365Orientation.signs 29 0x742070929042904191a5a962a251a186619491a5a962a251a2975293a742a2515321a18661942194529391407492907296427042a82132402140)) = box26365_7_gram39_run0 := by decide +kernel

private theorem box26365_7_gram39_run : box26365_7_gram38_left.bind (run row26365Orientation.signs 29 0x742070929042904191a5a962a251a186619491a5a962a251a2975293a742a2515321a18661942194529391407492907296427042a82132402140) = box26365_7_gram39_run0 :=
  box26365_7_gram39_run0_eq

def box26365_7_gram39 : Tree 12 := .close 29 0x742070929042904191a5a962a251a186619491a5a962a251a2975293a742a2515321a18661942194529391407492907296427042a82132402140
private theorem box26365_7_gram39_checked : box26365_7_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram39_run (by decide +kernel)

private def box26365_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram38_right.bind (run row26365Orientation.signs 17 0xa16561946593964265a1539193406340924091406140a18663946194609496429042))).map Grid.toRows)
private def box26365_7_gram40_run0 : Option (Grid 12) := box26365_7_gram40_run0Rows.map Grid.ofRows
private theorem box26365_7_gram40_run0_eq : (box26365_7_gram38_right.bind (run row26365Orientation.signs 17 0xa16561946593964265a1539193406340924091406140a18663946194609496429042)) = box26365_7_gram40_run0 := by decide +kernel

private theorem box26365_7_gram40_run : box26365_7_gram38_right.bind (run row26365Orientation.signs 17 0xa16561946593964265a1539193406340924091406140a18663946194609496429042) = box26365_7_gram40_run0 :=
  box26365_7_gram40_run0_eq

def box26365_7_gram40 : Tree 12 := .close 17 0xa16561946593964265a1539193406340924091406140a18663946194609496429042
private theorem box26365_7_gram40_checked : box26365_7_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram40_run (by decide +kernel)

def box26365_7_gram38 : Tree 12 := .split 16 0xa821a165219465a1a261904191409130a297a1869072a7427042a821a2977492 2 4 (-118021431400195) box26365_7_gram39 box26365_7_gram40
private theorem box26365_7_gram38_checked : box26365_7_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram38_run box26365_7_gram38_left_eq box26365_7_gram38_right_eq box26365_7_gram39_checked box26365_7_gram40_checked

private def box26365_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram37_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a186a16565a1a821a297a951a251a1862194a8219140a297a165907265a1a261a9517096a18660929041a82191409130a297a1655293769274929072964265a1))).map Grid.toRows)
private def box26365_7_gram41_run0 : Option (Grid 12) := box26365_7_gram41_run0Rows.map Grid.ofRows
private theorem box26365_7_gram41_run0_eq : (box26365_7_gram37_right.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a186a16565a1a821a297a951a251a1862194a8219140a297a165907265a1a261a9517096a18660929041a82191409130a297a1655293769274929072964265a1)) = box26365_7_gram41_run0 := by decide +kernel

private def box26365_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram41_run0.bind (run row26365Orientation.signs 7 0xa297a186a16565a1a951a251a821))).map Grid.toRows)
private def box26365_7_gram41_run32 : Option (Grid 12) := box26365_7_gram41_run32Rows.map Grid.ofRows
private theorem box26365_7_gram41_run32_eq : (box26365_7_gram41_run0.bind (run row26365Orientation.signs 7 0xa297a186a16565a1a951a251a821)) = box26365_7_gram41_run32 := by decide +kernel

private theorem box26365_7_gram41_run : box26365_7_gram37_right.bind (run row26365Orientation.signs 39 0xa297a186a16565a1a951a251a821a186a16565a1a821a297a951a251a1862194a8219140a297a165907265a1a261a9517096a18660929041a82191409130a297a1655293769274929072964265a1) = box26365_7_gram41_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa297a186a16565a1a951a251a821a186a16565a1a821a297a951a251a1862194a8219140a297a165907265a1a261a9517096a18660929041a82191409130a297a1655293769274929072964265a1 box26365_7_gram41_run0_eq (box26365_7_gram41_run32_eq)

private def box26365_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram41_run32 0 0 2 4 (-118021431400195) false).map Grid.toRows)
private def box26365_7_gram41_left : Option (Grid 12) := box26365_7_gram41_leftRows.map Grid.ofRows
private theorem box26365_7_gram41_left_eq : splitChild? row26365Orientation.signs box26365_7_gram41_run32 0 0 2 4 (-118021431400195) false = box26365_7_gram41_left := by decide +kernel

private def box26365_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram41_run32 0 0 2 4 (-118021431400195) true).map Grid.toRows)
private def box26365_7_gram41_right : Option (Grid 12) := box26365_7_gram41_rightRows.map Grid.ofRows
private theorem box26365_7_gram41_right_eq : splitChild? row26365Orientation.signs box26365_7_gram41_run32 0 0 2 4 (-118021431400195) true = box26365_7_gram41_right := by decide +kernel

private def box26365_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram41_left.bind (run row26365Orientation.signs 23 0x86a1a86181a6a186a1956194a962a251a8219140a297a186619421945293907296427042a951a251a82132402140))).map Grid.toRows)
private def box26365_7_gram42_run0 : Option (Grid 12) := box26365_7_gram42_run0Rows.map Grid.ofRows
private theorem box26365_7_gram42_run0_eq : (box26365_7_gram41_left.bind (run row26365Orientation.signs 23 0x86a1a86181a6a186a1956194a962a251a8219140a297a186619421945293907296427042a951a251a82132402140)) = box26365_7_gram42_run0 := by decide +kernel

private theorem box26365_7_gram42_run : box26365_7_gram41_left.bind (run row26365Orientation.signs 23 0x86a1a86181a6a186a1956194a962a251a8219140a297a186619421945293907296427042a951a251a82132402140) = box26365_7_gram42_run0 :=
  box26365_7_gram42_run0_eq

def box26365_7_gram42 : Tree 12 := .close 23 0x86a1a86181a6a186a1956194a962a251a8219140a297a186619421945293907296427042a951a251a82132402140
private theorem box26365_7_gram42_checked : box26365_7_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram42_run (by decide +kernel)

private def box26365_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram41_right.bind (run row26365Orientation.signs 1 0x9042))).map Grid.toRows)
private def box26365_7_gram43_run0 : Option (Grid 12) := box26365_7_gram43_run0Rows.map Grid.ofRows
private theorem box26365_7_gram43_run0_eq : (box26365_7_gram41_right.bind (run row26365Orientation.signs 1 0x9042)) = box26365_7_gram43_run0 := by decide +kernel

private theorem box26365_7_gram43_run : box26365_7_gram41_right.bind (run row26365Orientation.signs 1 0x9042) = box26365_7_gram43_run0 :=
  box26365_7_gram43_run0_eq

def box26365_7_gram43 : Tree 12 := .close 1 0x9042
private theorem box26365_7_gram43_checked : box26365_7_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram43_run (by decide +kernel)

def box26365_7_gram41 : Tree 12 := .split 39 0xa297a186a16565a1a951a251a821a186a16565a1a821a297a951a251a1862194a8219140a297a165907265a1a261a9517096a18660929041a82191409130a297a1655293769274929072964265a1 2 4 (-118021431400195) box26365_7_gram42 box26365_7_gram43
private theorem box26365_7_gram41_checked : box26365_7_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram41_run box26365_7_gram41_left_eq box26365_7_gram41_right_eq box26365_7_gram42_checked box26365_7_gram43_checked

def box26365_7_gram37 : Tree 12 := .split 2 0x70427492 2 9 (-148744380106103) box26365_7_gram38 box26365_7_gram41
private theorem box26365_7_gram37_checked : box26365_7_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram37_run box26365_7_gram37_left_eq box26365_7_gram37_right_eq box26365_7_gram38_checked box26365_7_gram41_checked

def box26365_7_gram33 : Tree 12 := .split 0 0x0 2 4 (-126785036693642) box26365_7_gram34 box26365_7_gram37
private theorem box26365_7_gram33_checked : box26365_7_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram33_run box26365_7_gram33_left_eq box26365_7_gram33_right_eq box26365_7_gram34_checked box26365_7_gram37_checked

private def box26365_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram32_right.bind (run row26365Orientation.signs 7 0x9072709652937692609296429042))).map Grid.toRows)
private def box26365_7_gram44_run0 : Option (Grid 12) := box26365_7_gram44_run0Rows.map Grid.ofRows
private theorem box26365_7_gram44_run0_eq : (box26365_7_gram32_right.bind (run row26365Orientation.signs 7 0x9072709652937692609296429042)) = box26365_7_gram44_run0 := by decide +kernel

private theorem box26365_7_gram44_run : box26365_7_gram32_right.bind (run row26365Orientation.signs 7 0x9072709652937692609296429042) = box26365_7_gram44_run0 :=
  box26365_7_gram44_run0_eq

private def box26365_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram44_run0 0 0 2 4 (-126785036693642) false).map Grid.toRows)
private def box26365_7_gram44_left : Option (Grid 12) := box26365_7_gram44_leftRows.map Grid.ofRows
private theorem box26365_7_gram44_left_eq : splitChild? row26365Orientation.signs box26365_7_gram44_run0 0 0 2 4 (-126785036693642) false = box26365_7_gram44_left := by decide +kernel

private def box26365_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram44_run0 0 0 2 4 (-126785036693642) true).map Grid.toRows)
private def box26365_7_gram44_right : Option (Grid 12) := box26365_7_gram44_rightRows.map Grid.ofRows
private theorem box26365_7_gram44_right_eq : splitChild? row26365Orientation.signs box26365_7_gram44_run0 0 0 2 4 (-126785036693642) true = box26365_7_gram44_right := by decide +kernel

private def box26365_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram44_left.bind (run row26365Orientation.signs 32 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821a3219140a386a186a1959072a962a251a82163409140a186a165a3947092907265a1a951a251a8217096a186639460945293769296429132a251a82132402140))).map Grid.toRows)
private def box26365_7_gram45_run0 : Option (Grid 12) := box26365_7_gram45_run0Rows.map Grid.ofRows
private theorem box26365_7_gram45_run0_eq : (box26365_7_gram44_left.bind (run row26365Orientation.signs 32 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821a3219140a386a186a1959072a962a251a82163409140a186a165a3947092907265a1a951a251a8217096a186639460945293769296429132a251a82132402140)) = box26365_7_gram45_run0 := by decide +kernel

private def box26365_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram45_run0.bind (run row26365Orientation.signs 25 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821))).map Grid.toRows)
private def box26365_7_gram45_run32 : Option (Grid 12) := box26365_7_gram45_run32Rows.map Grid.ofRows
private theorem box26365_7_gram45_run32_eq : (box26365_7_gram45_run0.bind (run row26365Orientation.signs 25 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821)) = box26365_7_gram45_run32 := by decide +kernel

private theorem box26365_7_gram45_run : box26365_7_gram44_left.bind (run row26365Orientation.signs 57 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821a3219140a386a186a1959072a962a251a82163409140a186a165a3947092907265a1a951a251a8217096a186639460945293769296429132a251a82132402140) = box26365_7_gram45_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821a3219140a386a186a1959072a962a251a82163409140a186a165a3947092907265a1a951a251a8217096a186639460945293769296429132a251a82132402140 box26365_7_gram45_run0_eq (box26365_7_gram45_run32_eq)

def box26365_7_gram45 : Tree 12 := .close 57 0xa195a962a2619640914091a5a1956094a962a2519041a297a18691a5a962a951a821a297a18691a5a195a953a962a251a821a3219140a386a186a1959072a962a251a82163409140a186a165a3947092907265a1a951a251a8217096a186639460945293769296429132a251a82132402140
private theorem box26365_7_gram45_checked : box26365_7_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram45_run (by decide +kernel)

private def box26365_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram44_right.bind (run row26365Orientation.signs 16 0xa16565a1a186a82191402194907290419130709290727096a264769260929642))).map Grid.toRows)
private def box26365_7_gram46_run0 : Option (Grid 12) := box26365_7_gram46_run0Rows.map Grid.ofRows
private theorem box26365_7_gram46_run0_eq : (box26365_7_gram44_right.bind (run row26365Orientation.signs 16 0xa16565a1a186a82191402194907290419130709290727096a264769260929642)) = box26365_7_gram46_run0 := by decide +kernel

private theorem box26365_7_gram46_run : box26365_7_gram44_right.bind (run row26365Orientation.signs 16 0xa16565a1a186a82191402194907290419130709290727096a264769260929642) = box26365_7_gram46_run0 :=
  box26365_7_gram46_run0_eq

private def box26365_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram46_run0 0 0 2 9 (-125544783990953) false).map Grid.toRows)
private def box26365_7_gram46_left : Option (Grid 12) := box26365_7_gram46_leftRows.map Grid.ofRows
private theorem box26365_7_gram46_left_eq : splitChild? row26365Orientation.signs box26365_7_gram46_run0 0 0 2 9 (-125544783990953) false = box26365_7_gram46_left := by decide +kernel

private def box26365_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram46_run0 0 0 2 9 (-125544783990953) true).map Grid.toRows)
private def box26365_7_gram46_right : Option (Grid 12) := box26365_7_gram46_rightRows.map Grid.ofRows
private theorem box26365_7_gram46_right_eq : splitChild? row26365Orientation.signs box26365_7_gram46_run0 0 0 2 9 (-125544783990953) true = box26365_7_gram46_right := by decide +kernel

private def box26365_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram46_left.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a165529365a1a951a251a8213210a297a186a165219465a1a261a951a8219140a297a186a1652194529374929072964265a1a951a8213290))).map Grid.toRows)
private def box26365_7_gram47_run0 : Option (Grid 12) := box26365_7_gram47_run0Rows.map Grid.ofRows
private theorem box26365_7_gram47_run0_eq : (box26365_7_gram46_left.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a165529365a1a951a251a8213210a297a186a165219465a1a261a951a8219140a297a186a1652194529374929072964265a1a951a8213290)) = box26365_7_gram47_run0 := by decide +kernel

private def box26365_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram47_run0.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951))).map Grid.toRows)
private def box26365_7_gram47_run32 : Option (Grid 12) := box26365_7_gram47_run32Rows.map Grid.ofRows
private theorem box26365_7_gram47_run32_eq : (box26365_7_gram47_run0.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951)) = box26365_7_gram47_run32 := by decide +kernel

private def box26365_7_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram47_run32.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297))).map Grid.toRows)
private def box26365_7_gram47_run64 : Option (Grid 12) := box26365_7_gram47_run64Rows.map Grid.ofRows
private theorem box26365_7_gram47_run64_eq : (box26365_7_gram47_run32.bind (run row26365Orientation.signs 32 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297)) = box26365_7_gram47_run64 := by decide +kernel

private def box26365_7_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram47_run64.bind (run row26365Orientation.signs 7 0xa18691a5a195619421946092a962))).map Grid.toRows)
private def box26365_7_gram47_run96 : Option (Grid 12) := box26365_7_gram47_run96Rows.map Grid.ofRows
private theorem box26365_7_gram47_run96_eq : (box26365_7_gram47_run64.bind (run row26365Orientation.signs 7 0xa18691a5a195619421946092a962)) = box26365_7_gram47_run96 := by decide +kernel

private theorem box26365_7_gram47_run : box26365_7_gram46_left.bind (run row26365Orientation.signs 103 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a165529365a1a951a251a8213210a297a186a165219465a1a261a951a8219140a297a186a1652194529374929072964265a1a951a8213290) = box26365_7_gram47_run96 :=
  run_from_eq row26365Orientation.signs 32 71 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a165529365a1a951a251a8213210a297a186a165219465a1a261a951a8219140a297a186a1652194529374929072964265a1a951a8213290 box26365_7_gram47_run0_eq (run_from_eq row26365Orientation.signs 32 39 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951 box26365_7_gram47_run32_eq (run_from_eq row26365Orientation.signs 32 7 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297 box26365_7_gram47_run64_eq (box26365_7_gram47_run96_eq)))

private def box26365_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram47_run96 0 0 2 4 (-118021431400195) false).map Grid.toRows)
private def box26365_7_gram47_left : Option (Grid 12) := box26365_7_gram47_leftRows.map Grid.ofRows
private theorem box26365_7_gram47_left_eq : splitChild? row26365Orientation.signs box26365_7_gram47_run96 0 0 2 4 (-118021431400195) false = box26365_7_gram47_left := by decide +kernel

private def box26365_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram47_run96 0 0 2 4 (-118021431400195) true).map Grid.toRows)
private def box26365_7_gram47_right : Option (Grid 12) := box26365_7_gram47_rightRows.map Grid.ofRows
private theorem box26365_7_gram47_right_eq : splitChild? row26365Orientation.signs box26365_7_gram47_run96 0 0 2 4 (-118021431400195) true = box26365_7_gram47_right := by decide +kernel

private def box26365_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram47_left.bind (run row26365Orientation.signs 12 0xa962964296a1a961a261a951a25196409240914061402140))).map Grid.toRows)
private def box26365_7_gram48_run0 : Option (Grid 12) := box26365_7_gram48_run0Rows.map Grid.ofRows
private theorem box26365_7_gram48_run0_eq : (box26365_7_gram47_left.bind (run row26365Orientation.signs 12 0xa962964296a1a961a261a951a25196409240914061402140)) = box26365_7_gram48_run0 := by decide +kernel

private theorem box26365_7_gram48_run : box26365_7_gram47_left.bind (run row26365Orientation.signs 12 0xa962964296a1a961a261a951a25196409240914061402140) = box26365_7_gram48_run0 :=
  box26365_7_gram48_run0_eq

def box26365_7_gram48 : Tree 12 := .close 12 0xa962964296a1a961a261a951a25196409240914061402140
private theorem box26365_7_gram48_checked : box26365_7_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram48_run (by decide +kernel)

private def box26365_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram47_right.bind (run row26365Orientation.signs 2 0x72407420))).map Grid.toRows)
private def box26365_7_gram49_run0 : Option (Grid 12) := box26365_7_gram49_run0Rows.map Grid.ofRows
private theorem box26365_7_gram49_run0_eq : (box26365_7_gram47_right.bind (run row26365Orientation.signs 2 0x72407420)) = box26365_7_gram49_run0 := by decide +kernel

private theorem box26365_7_gram49_run : box26365_7_gram47_right.bind (run row26365Orientation.signs 2 0x72407420) = box26365_7_gram49_run0 :=
  box26365_7_gram49_run0_eq

def box26365_7_gram49 : Tree 12 := .close 2 0x72407420
private theorem box26365_7_gram49_checked : box26365_7_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram49_run (by decide +kernel)

def box26365_7_gram47 : Tree 12 := .split 103 0xa18691a5a195619421946092a9629042a951a2519041a821a297a18691a5619421947092a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a96265a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a251a821a297a186a165529365a1a951a251a8213210a297a186a165219465a1a261a951a8219140a297a186a1652194529374929072964265a1a951a8213290 2 4 (-118021431400195) box26365_7_gram48 box26365_7_gram49
private theorem box26365_7_gram47_checked : box26365_7_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram47_run box26365_7_gram47_left_eq box26365_7_gram47_right_eq box26365_7_gram48_checked box26365_7_gram49_checked

private def box26365_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram46_right.bind (run row26365Orientation.signs 32 0xa794a953a962a352a742a251a321532132402140a297a386a18621945293a8428432a951a251532132909340634091407420631021945293709260929072964290423290))).map Grid.toRows)
private def box26365_7_gram50_run0 : Option (Grid 12) := box26365_7_gram50_run0Rows.map Grid.ofRows
private theorem box26365_7_gram50_run0_eq : (box26365_7_gram46_right.bind (run row26365Orientation.signs 32 0xa794a953a962a352a742a251a321532132402140a297a386a18621945293a8428432a951a251532132909340634091407420631021945293709260929072964290423290)) = box26365_7_gram50_run0 := by decide +kernel

private def box26365_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram50_run0.bind (run row26365Orientation.signs 2 0xa794a953))).map Grid.toRows)
private def box26365_7_gram50_run32 : Option (Grid 12) := box26365_7_gram50_run32Rows.map Grid.ofRows
private theorem box26365_7_gram50_run32_eq : (box26365_7_gram50_run0.bind (run row26365Orientation.signs 2 0xa794a953)) = box26365_7_gram50_run32 := by decide +kernel

private theorem box26365_7_gram50_run : box26365_7_gram46_right.bind (run row26365Orientation.signs 34 0xa794a953a962a352a742a251a321532132402140a297a386a18621945293a8428432a951a251532132909340634091407420631021945293709260929072964290423290) = box26365_7_gram50_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xa794a953a962a352a742a251a321532132402140a297a386a18621945293a8428432a951a251532132909340634091407420631021945293709260929072964290423290 box26365_7_gram50_run0_eq (box26365_7_gram50_run32_eq)

def box26365_7_gram50 : Tree 12 := .close 34 0xa794a953a962a352a742a251a321532132402140a297a386a18621945293a8428432a951a251532132909340634091407420631021945293709260929072964290423290
private theorem box26365_7_gram50_checked : box26365_7_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram50_run (by decide +kernel)

def box26365_7_gram46 : Tree 12 := .split 16 0xa16565a1a186a82191402194907290419130709290727096a264769260929642 2 9 (-125544783990953) box26365_7_gram47 box26365_7_gram50
private theorem box26365_7_gram46_checked : box26365_7_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram46_run box26365_7_gram46_left_eq box26365_7_gram46_right_eq box26365_7_gram47_checked box26365_7_gram50_checked

def box26365_7_gram44 : Tree 12 := .split 7 0x9072709652937692609296429042 2 4 (-126785036693642) box26365_7_gram45 box26365_7_gram46
private theorem box26365_7_gram44_checked : box26365_7_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram44_run box26365_7_gram44_left_eq box26365_7_gram44_right_eq box26365_7_gram45_checked box26365_7_gram46_checked

def box26365_7_gram32 : Tree 12 := .split 14 0xa186a821a16565a1a261a186a821a16565a1a261a186a821a165a261 2 9 (-137144582048528) box26365_7_gram33 box26365_7_gram44
private theorem box26365_7_gram32_checked : box26365_7_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram32_run box26365_7_gram32_left_eq box26365_7_gram32_right_eq box26365_7_gram33_checked box26365_7_gram44_checked

def box26365_7_gram30 : Tree 12 := .split 0 0x0 2 4 (-144312247280537) box26365_7_gram31 box26365_7_gram32
theorem box26365_7_gram30_checked : box26365_7_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram30_run box26365_7_gram30_left_eq box26365_7_gram30_right_eq box26365_7_gram31_checked box26365_7_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
