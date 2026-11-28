module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

/-! # Gram checks for row 19929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873b1326032502121303210a387a8b3a873b2532153213042103210a387a8b3a873215363b221303210a387a8b3a873b253215321303210))).map Grid.toRows)
private def box19929_12_gram30_run0 : Option (Grid 12) := box19929_12_gram30_run0Rows.map Grid.ofRows
private theorem box19929_12_gram30_run0_eq : (box19929_12_gram0_right.bind (run row19929Orientation.signs 32 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873b1326032502121303210a387a8b3a873b2532153213042103210a387a8b3a873215363b221303210a387a8b3a873b253215321303210)) = box19929_12_gram30_run0 := by decide +kernel

private def box19929_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram30_run0.bind (run row19929Orientation.signs 7 0xa387a8b3a873a387a8b3a873a387))).map Grid.toRows)
private def box19929_12_gram30_run32 : Option (Grid 12) := box19929_12_gram30_run32Rows.map Grid.ofRows
private theorem box19929_12_gram30_run32_eq : (box19929_12_gram30_run0.bind (run row19929Orientation.signs 7 0xa387a8b3a873a387a8b3a873a387)) = box19929_12_gram30_run32 := by decide +kernel

private theorem box19929_12_gram30_run : box19929_12_gram0_right.bind (run row19929Orientation.signs 39 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873b1326032502121303210a387a8b3a873b2532153213042103210a387a8b3a873215363b221303210a387a8b3a873b253215321303210) = box19929_12_gram30_run32 :=
  run_from_eq row19929Orientation.signs 32 7 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873b1326032502121303210a387a8b3a873b2532153213042103210a387a8b3a873215363b221303210a387a8b3a873b253215321303210 box19929_12_gram30_run0_eq (box19929_12_gram30_run32_eq)

private def box19929_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram30_run32 0 0 0 7 (109351733284264) false).map Grid.toRows)
private def box19929_12_gram30_left : Option (Grid 12) := box19929_12_gram30_leftRows.map Grid.ofRows
private theorem box19929_12_gram30_left_eq : splitChild? row19929Orientation.signs box19929_12_gram30_run32 0 0 0 7 (109351733284264) false = box19929_12_gram30_left := by decide +kernel

private def box19929_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram30_run32 0 0 0 7 (109351733284264) true).map Grid.toRows)
private def box19929_12_gram30_right : Option (Grid 12) := box19929_12_gram30_rightRows.map Grid.ofRows
private theorem box19929_12_gram30_right_eq : splitChild? row19929Orientation.signs box19929_12_gram30_run32 0 0 0 7 (109351733284264) true = box19929_12_gram30_right := by decide +kernel

private def box19929_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram30_left.bind (run row19929Orientation.signs 32 0x60b2b051b187b087b740b051b187b740b051b187b740b051a087a8b3a051a387b187a2b3a873a15360a2b7a8b487a387a087a8b3a5b3a2b3a873847081707230))).map Grid.toRows)
private def box19929_12_gram31_run0 : Option (Grid 12) := box19929_12_gram31_run0Rows.map Grid.ofRows
private theorem box19929_12_gram31_run0_eq : (box19929_12_gram30_left.bind (run row19929Orientation.signs 32 0x60b2b051b187b087b740b051b187b740b051b187b740b051a087a8b3a051a387b187a2b3a873a15360a2b7a8b487a387a087a8b3a5b3a2b3a873847081707230)) = box19929_12_gram31_run0 := by decide +kernel

private theorem box19929_12_gram31_run : box19929_12_gram30_left.bind (run row19929Orientation.signs 32 0x60b2b051b187b087b740b051b187b740b051b187b740b051a087a8b3a051a387b187a2b3a873a15360a2b7a8b487a387a087a8b3a5b3a2b3a873847081707230) = box19929_12_gram31_run0 :=
  box19929_12_gram31_run0_eq

private def box19929_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram31_run0 0 0 0 10 (21769501274039) false).map Grid.toRows)
private def box19929_12_gram31_left : Option (Grid 12) := box19929_12_gram31_leftRows.map Grid.ofRows
private theorem box19929_12_gram31_left_eq : splitChild? row19929Orientation.signs box19929_12_gram31_run0 0 0 0 10 (21769501274039) false = box19929_12_gram31_left := by decide +kernel

private def box19929_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram31_run0 0 0 0 10 (21769501274039) true).map Grid.toRows)
private def box19929_12_gram31_right : Option (Grid 12) := box19929_12_gram31_rightRows.map Grid.ofRows
private theorem box19929_12_gram31_right_eq : splitChild? row19929Orientation.signs box19929_12_gram31_run0 0 0 0 10 (21769501274039) true = box19929_12_gram31_right := by decide +kernel

private def box19929_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram31_left.bind (run row19929Orientation.signs 32 0xb04240717051503142b0b4a074a053a07130b42070ba75b8b0a7a387a08742a640a660a4a8b3a5b3a2b385a370a3a26360b2b062a06264b063a08510b7a8a38760a4b0a350a364b0b4a0a870))).map Grid.toRows)
private def box19929_12_gram32_run0 : Option (Grid 12) := box19929_12_gram32_run0Rows.map Grid.ofRows
private theorem box19929_12_gram32_run0_eq : (box19929_12_gram31_left.bind (run row19929Orientation.signs 32 0xb04240717051503142b0b4a074a053a07130b42070ba75b8b0a7a387a08742a640a660a4a8b3a5b3a2b385a370a3a26360b2b062a06264b063a08510b7a8a38760a4b0a350a364b0b4a0a870)) = box19929_12_gram32_run0 := by decide +kernel

private def box19929_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram32_run0.bind (run row19929Orientation.signs 6 0xb04240717051503142b0b4a0))).map Grid.toRows)
private def box19929_12_gram32_run32 : Option (Grid 12) := box19929_12_gram32_run32Rows.map Grid.ofRows
private theorem box19929_12_gram32_run32_eq : (box19929_12_gram32_run0.bind (run row19929Orientation.signs 6 0xb04240717051503142b0b4a0)) = box19929_12_gram32_run32 := by decide +kernel

private theorem box19929_12_gram32_run : box19929_12_gram31_left.bind (run row19929Orientation.signs 38 0xb04240717051503142b0b4a074a053a07130b42070ba75b8b0a7a387a08742a640a660a4a8b3a5b3a2b385a370a3a26360b2b062a06264b063a08510b7a8a38760a4b0a350a364b0b4a0a870) = box19929_12_gram32_run32 :=
  run_from_eq row19929Orientation.signs 32 6 0xb04240717051503142b0b4a074a053a07130b42070ba75b8b0a7a387a08742a640a660a4a8b3a5b3a2b385a370a3a26360b2b062a06264b063a08510b7a8a38760a4b0a350a364b0b4a0a870 box19929_12_gram32_run0_eq (box19929_12_gram32_run32_eq)

def box19929_12_gram32 : Tree 12 := .close 38 0xb04240717051503142b0b4a074a053a07130b42070ba75b8b0a7a387a08742a640a660a4a8b3a5b3a2b385a370a3a26360b2b062a06264b063a08510b7a8a38760a4b0a350a364b0b4a0a870
private theorem box19929_12_gram32_checked : box19929_12_gram32.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram32_run (by decide +kernel)

private def box19929_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram31_right.bind (run row19929Orientation.signs 18 0x721070ba72a676b4b07464b3a2b3b2532153b732a032b4a063a043a072a032a0a230a320))).map Grid.toRows)
private def box19929_12_gram33_run0 : Option (Grid 12) := box19929_12_gram33_run0Rows.map Grid.ofRows
private theorem box19929_12_gram33_run0_eq : (box19929_12_gram31_right.bind (run row19929Orientation.signs 18 0x721070ba72a676b4b07464b3a2b3b2532153b732a032b4a063a043a072a032a0a230a320)) = box19929_12_gram33_run0 := by decide +kernel

private theorem box19929_12_gram33_run : box19929_12_gram31_right.bind (run row19929Orientation.signs 18 0x721070ba72a676b4b07464b3a2b3b2532153b732a032b4a063a043a072a032a0a230a320) = box19929_12_gram33_run0 :=
  box19929_12_gram33_run0_eq

def box19929_12_gram33 : Tree 12 := .close 18 0x721070ba72a676b4b07464b3a2b3b2532153b732a032b4a063a043a072a032a0a230a320
private theorem box19929_12_gram33_checked : box19929_12_gram33.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram33_run (by decide +kernel)

def box19929_12_gram31 : Tree 12 := .split 32 0x60b2b051b187b087b740b051b187b740b051b187b740b051a087a8b3a051a387b187a2b3a873a15360a2b7a8b487a387a087a8b3a5b3a2b3a873847081707230 0 10 (21769501274039) box19929_12_gram32 box19929_12_gram33
private theorem box19929_12_gram31_checked : box19929_12_gram31.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram31_run box19929_12_gram31_left_eq box19929_12_gram31_right_eq box19929_12_gram32_checked box19929_12_gram33_checked

private def box19929_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram30_right.bind (run row19929Orientation.signs 7 0xa387a5b3a2b370a3a87364a8a073))).map Grid.toRows)
private def box19929_12_gram34_run0 : Option (Grid 12) := box19929_12_gram34_run0Rows.map Grid.ofRows
private theorem box19929_12_gram34_run0_eq : (box19929_12_gram30_right.bind (run row19929Orientation.signs 7 0xa387a5b3a2b370a3a87364a8a073)) = box19929_12_gram34_run0 := by decide +kernel

private theorem box19929_12_gram34_run : box19929_12_gram30_right.bind (run row19929Orientation.signs 7 0xa387a5b3a2b370a3a87364a8a073) = box19929_12_gram34_run0 :=
  box19929_12_gram34_run0_eq

private def box19929_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram34_run0 0 0 0 10 (-7580645152351) false).map Grid.toRows)
private def box19929_12_gram34_left : Option (Grid 12) := box19929_12_gram34_leftRows.map Grid.ofRows
private theorem box19929_12_gram34_left_eq : splitChild? row19929Orientation.signs box19929_12_gram34_run0 0 0 0 10 (-7580645152351) false = box19929_12_gram34_left := by decide +kernel

private def box19929_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram34_run0 0 0 0 10 (-7580645152351) true).map Grid.toRows)
private def box19929_12_gram34_right : Option (Grid 12) := box19929_12_gram34_rightRows.map Grid.ofRows
private theorem box19929_12_gram34_right_eq : splitChild? row19929Orientation.signs box19929_12_gram34_run0 0 0 0 10 (-7580645152351) true = box19929_12_gram34_right := by decide +kernel

private theorem box19929_12_gram35_run : box19929_12_gram34_left.bind (run row19929Orientation.signs 0 0x0) = box19929_12_gram34_left :=
  run_from_zero row19929Orientation.signs 0 box19929_12_gram34_left

private def box19929_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram34_left 0 0 0 7 (148185717342266) false).map Grid.toRows)
private def box19929_12_gram35_left : Option (Grid 12) := box19929_12_gram35_leftRows.map Grid.ofRows
private theorem box19929_12_gram35_left_eq : splitChild? row19929Orientation.signs box19929_12_gram34_left 0 0 0 7 (148185717342266) false = box19929_12_gram35_left := by decide +kernel

private def box19929_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram34_left 0 0 0 7 (148185717342266) true).map Grid.toRows)
private def box19929_12_gram35_right : Option (Grid 12) := box19929_12_gram35_rightRows.map Grid.ofRows
private theorem box19929_12_gram35_right_eq : splitChild? row19929Orientation.signs box19929_12_gram34_left 0 0 0 7 (148185717342266) true = box19929_12_gram35_right := by decide +kernel

private def box19929_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram35_left.bind (run row19929Orientation.signs 11 0xa387a8b3a5b3a387a8b3a387a870b083807343717130))).map Grid.toRows)
private def box19929_12_gram36_run0 : Option (Grid 12) := box19929_12_gram36_run0Rows.map Grid.ofRows
private theorem box19929_12_gram36_run0_eq : (box19929_12_gram35_left.bind (run row19929Orientation.signs 11 0xa387a8b3a5b3a387a8b3a387a870b083807343717130)) = box19929_12_gram36_run0 := by decide +kernel

private theorem box19929_12_gram36_run : box19929_12_gram35_left.bind (run row19929Orientation.signs 11 0xa387a8b3a5b3a387a8b3a387a870b083807343717130) = box19929_12_gram36_run0 :=
  box19929_12_gram36_run0_eq

private def box19929_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram36_run0 0 0 0 10 (-35249960732863) false).map Grid.toRows)
private def box19929_12_gram36_left : Option (Grid 12) := box19929_12_gram36_leftRows.map Grid.ofRows
private theorem box19929_12_gram36_left_eq : splitChild? row19929Orientation.signs box19929_12_gram36_run0 0 0 0 10 (-35249960732863) false = box19929_12_gram36_left := by decide +kernel

private def box19929_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram36_run0 0 0 0 10 (-35249960732863) true).map Grid.toRows)
private def box19929_12_gram36_right : Option (Grid 12) := box19929_12_gram36_rightRows.map Grid.ofRows
private theorem box19929_12_gram36_right_eq : splitChild? row19929Orientation.signs box19929_12_gram36_run0 0 0 0 10 (-35249960732863) true = box19929_12_gram36_right := by decide +kernel

private def box19929_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram36_left.bind (run row19929Orientation.signs 13 0x431040a660a460b2b062648060a460b26480b0a884a043a0a870))).map Grid.toRows)
private def box19929_12_gram37_run0 : Option (Grid 12) := box19929_12_gram37_run0Rows.map Grid.ofRows
private theorem box19929_12_gram37_run0_eq : (box19929_12_gram36_left.bind (run row19929Orientation.signs 13 0x431040a660a460b2b062648060a460b26480b0a884a043a0a870)) = box19929_12_gram37_run0 := by decide +kernel

private theorem box19929_12_gram37_run : box19929_12_gram36_left.bind (run row19929Orientation.signs 13 0x431040a660a460b2b062648060a460b26480b0a884a043a0a870) = box19929_12_gram37_run0 :=
  box19929_12_gram37_run0_eq

def box19929_12_gram37 : Tree 12 := .close 13 0x431040a660a460b2b062648060a460b26480b0a884a043a0a870
private theorem box19929_12_gram37_checked : box19929_12_gram37.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram37_run (by decide +kernel)

private def box19929_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram36_right.bind (run row19929Orientation.signs 16 0x705175417531503154a053a0a540a387a5b350a354a1a531503153a0a870a130))).map Grid.toRows)
private def box19929_12_gram38_run0 : Option (Grid 12) := box19929_12_gram38_run0Rows.map Grid.ofRows
private theorem box19929_12_gram38_run0_eq : (box19929_12_gram36_right.bind (run row19929Orientation.signs 16 0x705175417531503154a053a0a540a387a5b350a354a1a531503153a0a870a130)) = box19929_12_gram38_run0 := by decide +kernel

private theorem box19929_12_gram38_run : box19929_12_gram36_right.bind (run row19929Orientation.signs 16 0x705175417531503154a053a0a540a387a5b350a354a1a531503153a0a870a130) = box19929_12_gram38_run0 :=
  box19929_12_gram38_run0_eq

def box19929_12_gram38 : Tree 12 := .close 16 0x705175417531503154a053a0a540a387a5b350a354a1a531503153a0a870a130
private theorem box19929_12_gram38_checked : box19929_12_gram38.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram38_run (by decide +kernel)

def box19929_12_gram36 : Tree 12 := .split 11 0xa387a8b3a5b3a387a8b3a387a870b083807343717130 0 10 (-35249960732863) box19929_12_gram37 box19929_12_gram38
private theorem box19929_12_gram36_checked : box19929_12_gram36.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram36_run box19929_12_gram36_left_eq box19929_12_gram36_right_eq box19929_12_gram37_checked box19929_12_gram38_checked

private def box19929_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram35_right.bind (run row19929Orientation.signs 3 0x9087a0738073))).map Grid.toRows)
private def box19929_12_gram39_run0 : Option (Grid 12) := box19929_12_gram39_run0Rows.map Grid.ofRows
private theorem box19929_12_gram39_run0_eq : (box19929_12_gram35_right.bind (run row19929Orientation.signs 3 0x9087a0738073)) = box19929_12_gram39_run0 := by decide +kernel

private theorem box19929_12_gram39_run : box19929_12_gram35_right.bind (run row19929Orientation.signs 3 0x9087a0738073) = box19929_12_gram39_run0 :=
  box19929_12_gram39_run0_eq

private def box19929_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram39_run0 0 0 0 10 (-36540654932393) false).map Grid.toRows)
private def box19929_12_gram39_left : Option (Grid 12) := box19929_12_gram39_leftRows.map Grid.ofRows
private theorem box19929_12_gram39_left_eq : splitChild? row19929Orientation.signs box19929_12_gram39_run0 0 0 0 10 (-36540654932393) false = box19929_12_gram39_left := by decide +kernel

private def box19929_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram39_run0 0 0 0 10 (-36540654932393) true).map Grid.toRows)
private def box19929_12_gram39_right : Option (Grid 12) := box19929_12_gram39_rightRows.map Grid.ofRows
private theorem box19929_12_gram39_right_eq : splitChild? row19929Orientation.signs box19929_12_gram39_run0 0 0 0 10 (-36540654932393) true = box19929_12_gram39_right := by decide +kernel

private def box19929_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram39_left.bind (run row19929Orientation.signs 5 0x61a4648061a384a0a130))).map Grid.toRows)
private def box19929_12_gram40_run0 : Option (Grid 12) := box19929_12_gram40_run0Rows.map Grid.ofRows
private theorem box19929_12_gram40_run0_eq : (box19929_12_gram39_left.bind (run row19929Orientation.signs 5 0x61a4648061a384a0a130)) = box19929_12_gram40_run0 := by decide +kernel

private theorem box19929_12_gram40_run : box19929_12_gram39_left.bind (run row19929Orientation.signs 5 0x61a4648061a384a0a130) = box19929_12_gram40_run0 :=
  box19929_12_gram40_run0_eq

private def box19929_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram40_run0 0 0 0 7 (167602709371267) false).map Grid.toRows)
private def box19929_12_gram40_left : Option (Grid 12) := box19929_12_gram40_leftRows.map Grid.ofRows
private theorem box19929_12_gram40_left_eq : splitChild? row19929Orientation.signs box19929_12_gram40_run0 0 0 0 7 (167602709371267) false = box19929_12_gram40_left := by decide +kernel

private def box19929_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram40_run0 0 0 0 7 (167602709371267) true).map Grid.toRows)
private def box19929_12_gram40_right : Option (Grid 12) := box19929_12_gram40_rightRows.map Grid.ofRows
private theorem box19929_12_gram40_right_eq : splitChild? row19929Orientation.signs box19929_12_gram40_run0 0 0 0 7 (167602709371267) true = box19929_12_gram40_right := by decide +kernel

private def box19929_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram40_left.bind (run row19929Orientation.signs 29 0xa062608186906180861061a460a4a25360b2b06290626481908160818471927190716180a130813072109174a5b3b0a38073a370817072307130))).map Grid.toRows)
private def box19929_12_gram41_run0 : Option (Grid 12) := box19929_12_gram41_run0Rows.map Grid.ofRows
private theorem box19929_12_gram41_run0_eq : (box19929_12_gram40_left.bind (run row19929Orientation.signs 29 0xa062608186906180861061a460a4a25360b2b06290626481908160818471927190716180a130813072109174a5b3b0a38073a370817072307130)) = box19929_12_gram41_run0 := by decide +kernel

private theorem box19929_12_gram41_run : box19929_12_gram40_left.bind (run row19929Orientation.signs 29 0xa062608186906180861061a460a4a25360b2b06290626481908160818471927190716180a130813072109174a5b3b0a38073a370817072307130) = box19929_12_gram41_run0 :=
  box19929_12_gram41_run0_eq

def box19929_12_gram41 : Tree 12 := .close 29 0xa062608186906180861061a460a4a25360b2b06290626481908160818471927190716180a130813072109174a5b3b0a38073a370817072307130
private theorem box19929_12_gram41_checked : box19929_12_gram41.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram41_run (by decide +kernel)

private def box19929_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram40_right.bind (run row19929Orientation.signs 30 0xa06460b2b062403164a0431040a660a460b2b0626481438140818471437161808130713061a460a4b0a370a380736081648061808470a37081707130))).map Grid.toRows)
private def box19929_12_gram42_run0 : Option (Grid 12) := box19929_12_gram42_run0Rows.map Grid.ofRows
private theorem box19929_12_gram42_run0_eq : (box19929_12_gram40_right.bind (run row19929Orientation.signs 30 0xa06460b2b062403164a0431040a660a460b2b0626481438140818471437161808130713061a460a4b0a370a380736081648061808470a37081707130)) = box19929_12_gram42_run0 := by decide +kernel

private theorem box19929_12_gram42_run : box19929_12_gram40_right.bind (run row19929Orientation.signs 30 0xa06460b2b062403164a0431040a660a460b2b0626481438140818471437161808130713061a460a4b0a370a380736081648061808470a37081707130) = box19929_12_gram42_run0 :=
  box19929_12_gram42_run0_eq

def box19929_12_gram42 : Tree 12 := .close 30 0xa06460b2b062403164a0431040a660a460b2b0626481438140818471437161808130713061a460a4b0a370a380736081648061808470a37081707130
private theorem box19929_12_gram42_checked : box19929_12_gram42.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram42_run (by decide +kernel)

def box19929_12_gram40 : Tree 12 := .split 5 0x61a4648061a384a0a130 0 7 (167602709371267) box19929_12_gram41 box19929_12_gram42
private theorem box19929_12_gram40_checked : box19929_12_gram40.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram40_run box19929_12_gram40_left_eq box19929_12_gram40_right_eq box19929_12_gram41_checked box19929_12_gram42_checked

private def box19929_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram39_right.bind (run row19929Orientation.signs 14 0x503153a0a350a5305310a5b350a3503153a0a370a5b370a3503153a0))).map Grid.toRows)
private def box19929_12_gram43_run0 : Option (Grid 12) := box19929_12_gram43_run0Rows.map Grid.ofRows
private theorem box19929_12_gram43_run0_eq : (box19929_12_gram39_right.bind (run row19929Orientation.signs 14 0x503153a0a350a5305310a5b350a3503153a0a370a5b370a3503153a0)) = box19929_12_gram43_run0 := by decide +kernel

private theorem box19929_12_gram43_run : box19929_12_gram39_right.bind (run row19929Orientation.signs 14 0x503153a0a350a5305310a5b350a3503153a0a370a5b370a3503153a0) = box19929_12_gram43_run0 :=
  box19929_12_gram43_run0_eq

def box19929_12_gram43 : Tree 12 := .close 14 0x503153a0a350a5305310a5b350a3503153a0a370a5b370a3503153a0
private theorem box19929_12_gram43_checked : box19929_12_gram43.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram43_run (by decide +kernel)

def box19929_12_gram39 : Tree 12 := .split 3 0x9087a0738073 0 10 (-36540654932393) box19929_12_gram40 box19929_12_gram43
private theorem box19929_12_gram39_checked : box19929_12_gram39.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram39_run box19929_12_gram39_left_eq box19929_12_gram39_right_eq box19929_12_gram40_checked box19929_12_gram43_checked

def box19929_12_gram35 : Tree 12 := .split 0 0x0 0 7 (148185717342266) box19929_12_gram36 box19929_12_gram39
private theorem box19929_12_gram35_checked : box19929_12_gram35.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram35_run box19929_12_gram35_left_eq box19929_12_gram35_right_eq box19929_12_gram36_checked box19929_12_gram39_checked

private def box19929_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram34_right.bind (run row19929Orientation.signs 30 0x10b5b065b0a460a46532b4326432b132b03242714251325153214321502154a063a072302130321042a6a2b370a3b253215360a2543143a032a0a230))).map Grid.toRows)
private def box19929_12_gram44_run0 : Option (Grid 12) := box19929_12_gram44_run0Rows.map Grid.ofRows
private theorem box19929_12_gram44_run0_eq : (box19929_12_gram34_right.bind (run row19929Orientation.signs 30 0x10b5b065b0a460a46532b4326432b132b03242714251325153214321502154a063a072302130321042a6a2b370a3b253215360a2543143a032a0a230)) = box19929_12_gram44_run0 := by decide +kernel

private theorem box19929_12_gram44_run : box19929_12_gram34_right.bind (run row19929Orientation.signs 30 0x10b5b065b0a460a46532b4326432b132b03242714251325153214321502154a063a072302130321042a6a2b370a3b253215360a2543143a032a0a230) = box19929_12_gram44_run0 :=
  box19929_12_gram44_run0_eq

def box19929_12_gram44 : Tree 12 := .close 30 0x10b5b065b0a460a46532b4326432b132b03242714251325153214321502154a063a072302130321042a6a2b370a3b253215360a2543143a032a0a230
private theorem box19929_12_gram44_checked : box19929_12_gram44.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram44_run (by decide +kernel)

def box19929_12_gram34 : Tree 12 := .split 7 0xa387a5b3a2b370a3a87364a8a073 0 10 (-7580645152351) box19929_12_gram35 box19929_12_gram44
private theorem box19929_12_gram34_checked : box19929_12_gram34.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram34_run box19929_12_gram34_left_eq box19929_12_gram34_right_eq box19929_12_gram35_checked box19929_12_gram44_checked

def box19929_12_gram30 : Tree 12 := .split 39 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873b1326032502121303210a387a8b3a873b2532153213042103210a387a8b3a873215363b221303210a387a8b3a873b253215321303210 0 7 (109351733284264) box19929_12_gram31 box19929_12_gram34
theorem box19929_12_gram30_checked : box19929_12_gram30.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram30_run box19929_12_gram30_left_eq box19929_12_gram30_right_eq box19929_12_gram31_checked box19929_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
