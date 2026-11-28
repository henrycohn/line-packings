module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram455_run : box36647_9_gram355_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram355_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram355_right

private def box36647_9_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram355_right 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram455_left : Option (Grid 11) := box36647_9_gram455_leftRows.map Grid.ofRows
private theorem box36647_9_gram455_left_eq : splitChild? row36647Orientation.signs box36647_9_gram355_right 0 0 4 6 (-123071375937893) false = box36647_9_gram455_left := by decide +kernel

private def box36647_9_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram355_right 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram455_right : Option (Grid 11) := box36647_9_gram455_rightRows.map Grid.ofRows
private theorem box36647_9_gram455_right_eq : splitChild? row36647Orientation.signs box36647_9_gram355_right 0 0 4 6 (-123071375937893) true = box36647_9_gram455_right := by decide +kernel

private theorem box36647_9_gram456_run : box36647_9_gram455_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram455_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram455_left

private def box36647_9_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram455_left 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram456_left : Option (Grid 11) := box36647_9_gram456_leftRows.map Grid.ofRows
private theorem box36647_9_gram456_left_eq : splitChild? row36647Orientation.signs box36647_9_gram455_left 0 0 5 6 (173368048372834) false = box36647_9_gram456_left := by decide +kernel

private def box36647_9_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram455_left 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram456_right : Option (Grid 11) := box36647_9_gram456_rightRows.map Grid.ofRows
private theorem box36647_9_gram456_right_eq : splitChild? row36647Orientation.signs box36647_9_gram455_left 0 0 5 6 (173368048372834) true = box36647_9_gram456_right := by decide +kernel

private def box36647_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram456_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_9_gram457_run0 : Option (Grid 11) := box36647_9_gram457_run0Rows.map Grid.ofRows
private theorem box36647_9_gram457_run0_eq : (box36647_9_gram456_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_9_gram457_run0 := by decide +kernel

private theorem box36647_9_gram457_run : box36647_9_gram456_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_9_gram457_run0 :=
  box36647_9_gram457_run0_eq

private def box36647_9_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram457_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram457_left : Option (Grid 11) := box36647_9_gram457_leftRows.map Grid.ofRows
private theorem box36647_9_gram457_left_eq : splitChild? row36647Orientation.signs box36647_9_gram457_run0 0 0 4 5 (22478031068008) false = box36647_9_gram457_left := by decide +kernel

private def box36647_9_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram457_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram457_right : Option (Grid 11) := box36647_9_gram457_rightRows.map Grid.ofRows
private theorem box36647_9_gram457_right_eq : splitChild? row36647Orientation.signs box36647_9_gram457_run0 0 0 4 5 (22478031068008) true = box36647_9_gram457_right := by decide +kernel

private def box36647_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram457_left.bind (run row36647Orientation.signs 8 0x6152215443a8a4654265619491544251))).map Grid.toRows)
private def box36647_9_gram458_run0 : Option (Grid 11) := box36647_9_gram458_run0Rows.map Grid.ofRows
private theorem box36647_9_gram458_run0_eq : (box36647_9_gram457_left.bind (run row36647Orientation.signs 8 0x6152215443a8a4654265619491544251)) = box36647_9_gram458_run0 := by decide +kernel

private theorem box36647_9_gram458_run : box36647_9_gram457_left.bind (run row36647Orientation.signs 8 0x6152215443a8a4654265619491544251) = box36647_9_gram458_run0 :=
  box36647_9_gram458_run0_eq

private def box36647_9_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram458_run0 0 0 4 6 (-135645544046629) false).map Grid.toRows)
private def box36647_9_gram458_left : Option (Grid 11) := box36647_9_gram458_leftRows.map Grid.ofRows
private theorem box36647_9_gram458_left_eq : splitChild? row36647Orientation.signs box36647_9_gram458_run0 0 0 4 6 (-135645544046629) false = box36647_9_gram458_left := by decide +kernel

private def box36647_9_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram458_run0 0 0 4 6 (-135645544046629) true).map Grid.toRows)
private def box36647_9_gram458_right : Option (Grid 11) := box36647_9_gram458_rightRows.map Grid.ofRows
private theorem box36647_9_gram458_right_eq : splitChild? row36647Orientation.signs box36647_9_gram458_run0 0 0 4 6 (-135645544046629) true = box36647_9_gram458_right := by decide +kernel

private def box36647_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram458_left.bind (run row36647Orientation.signs 7 0x61949164915482a686a461949564))).map Grid.toRows)
private def box36647_9_gram459_run0 : Option (Grid 11) := box36647_9_gram459_run0Rows.map Grid.ofRows
private theorem box36647_9_gram459_run0_eq : (box36647_9_gram458_left.bind (run row36647Orientation.signs 7 0x61949164915482a686a461949564)) = box36647_9_gram459_run0 := by decide +kernel

private theorem box36647_9_gram459_run : box36647_9_gram458_left.bind (run row36647Orientation.signs 7 0x61949164915482a686a461949564) = box36647_9_gram459_run0 :=
  box36647_9_gram459_run0_eq

private def box36647_9_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram459_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram459_left : Option (Grid 11) := box36647_9_gram459_leftRows.map Grid.ofRows
private theorem box36647_9_gram459_left_eq : splitChild? row36647Orientation.signs box36647_9_gram459_run0 0 0 5 6 (160793880264098) false = box36647_9_gram459_left := by decide +kernel

private def box36647_9_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram459_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram459_right : Option (Grid 11) := box36647_9_gram459_rightRows.map Grid.ofRows
private theorem box36647_9_gram459_right_eq : splitChild? row36647Orientation.signs box36647_9_gram459_run0 0 0 5 6 (160793880264098) true = box36647_9_gram459_right := by decide +kernel

private def box36647_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram459_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a96498649164615260525042506140515021a465426521656152))).map Grid.toRows)
private def box36647_9_gram460_run0 : Option (Grid 11) := box36647_9_gram460_run0Rows.map Grid.ofRows
private theorem box36647_9_gram460_run0_eq : (box36647_9_gram459_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a96498649164615260525042506140515021a465426521656152)) = box36647_9_gram460_run0 := by decide +kernel

private def box36647_9_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram460_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a9649864916461526052))).map Grid.toRows)
private def box36647_9_gram460_run8 : Option (Grid 11) := box36647_9_gram460_run8Rows.map Grid.ofRows
private theorem box36647_9_gram460_run8_eq : (box36647_9_gram460_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a9649864916461526052)) = box36647_9_gram460_run8 := by decide +kernel

private def box36647_9_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram460_run8.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041))).map Grid.toRows)
private def box36647_9_gram460_run16 : Option (Grid 11) := box36647_9_gram460_run16Rows.map Grid.ofRows
private theorem box36647_9_gram460_run16_eq : (box36647_9_gram460_run8.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a08498645062605280615061406190416041)) = box36647_9_gram460_run16 := by decide +kernel

private def box36647_9_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram460_run16.bind (run row36647Orientation.signs 5 0x90a8a0988096a065a084))).map Grid.toRows)
private def box36647_9_gram460_run24 : Option (Grid 11) := box36647_9_gram460_run24Rows.map Grid.ofRows
private theorem box36647_9_gram460_run24_eq : (box36647_9_gram460_run16.bind (run row36647Orientation.signs 5 0x90a8a0988096a065a084)) = box36647_9_gram460_run24 := by decide +kernel

private theorem box36647_9_gram460_run : box36647_9_gram459_left.bind (run row36647Orientation.signs 29 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a96498649164615260525042506140515021a465426521656152) = box36647_9_gram460_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a96498649164615260525042506140515021a465426521656152 box36647_9_gram460_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a9649864916461526052 box36647_9_gram460_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x90a8a0988096a065a08498645062605280615061406190416041 box36647_9_gram460_run16_eq (box36647_9_gram460_run24_eq)))

def box36647_9_gram460 : Tree 11 := .close 29 0x90a8a0988096a065a08498645062605280615061406190416041406586a48194a96498649164615260525042506140515021a465426521656152
private theorem box36647_9_gram460_checked : box36647_9_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram459_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram460_run (by decide +kernel)

private def box36647_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram459_right.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a964915461523120a465a26542657165216595647652))).map Grid.toRows)
private def box36647_9_gram461_run0 : Option (Grid 11) := box36647_9_gram461_run0Rows.map Grid.ofRows
private theorem box36647_9_gram461_run0_eq : (box36647_9_gram459_right.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a964915461523120a465a26542657165216595647652)) = box36647_9_gram461_run0 := by decide +kernel

private def box36647_9_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a96491546152))).map Grid.toRows)
private def box36647_9_gram461_run8 : Option (Grid 11) := box36647_9_gram461_run8Rows.map Grid.ofRows
private theorem box36647_9_gram461_run8_eq : (box36647_9_gram461_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a96491546152)) = box36647_9_gram461_run8 := by decide +kernel

private def box36647_9_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a32131604210406563726052504240519041638498645062))).map Grid.toRows)
private def box36647_9_gram461_run16 : Option (Grid 11) := box36647_9_gram461_run16Rows.map Grid.ofRows
private theorem box36647_9_gram461_run16_eq : (box36647_9_gram461_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a32131604210406563726052504240519041638498645062)) = box36647_9_gram461_run16 := by decide +kernel

private def box36647_9_gram461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a321316042104065))).map Grid.toRows)
private def box36647_9_gram461_run24 : Option (Grid 11) := box36647_9_gram461_run24Rows.map Grid.ofRows
private theorem box36647_9_gram461_run24_eq : (box36647_9_gram461_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a321316042104065)) = box36647_9_gram461_run24 := by decide +kernel

private def box36647_9_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a8))).map Grid.toRows)
private def box36647_9_gram461_run32 : Option (Grid 11) := box36647_9_gram461_run32Rows.map Grid.ofRows
private theorem box36647_9_gram461_run32_eq : (box36647_9_gram461_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a8)) = box36647_9_gram461_run32 := by decide +kernel

private def box36647_9_gram461_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run32.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a98096925490545042))).map Grid.toRows)
private def box36647_9_gram461_run40 : Option (Grid 11) := box36647_9_gram461_run40Rows.map Grid.ofRows
private theorem box36647_9_gram461_run40_eq : (box36647_9_gram461_run32.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a98096925490545042)) = box36647_9_gram461_run40 := by decide +kernel

private def box36647_9_gram461_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram461_run40.bind (run row36647Orientation.signs 1 0x84a2))).map Grid.toRows)
private def box36647_9_gram461_run48 : Option (Grid 11) := box36647_9_gram461_run48Rows.map Grid.ofRows
private theorem box36647_9_gram461_run48_eq : (box36647_9_gram461_run40.bind (run row36647Orientation.signs 1 0x84a2)) = box36647_9_gram461_run48 := by decide +kernel

private theorem box36647_9_gram461_run : box36647_9_gram459_right.bind (run row36647Orientation.signs 49 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a964915461523120a465a26542657165216595647652) = box36647_9_gram461_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a964915461523120a465a26542657165216595647652 box36647_9_gram461_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a96491546152 box36647_9_gram461_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a32131604210406563726052504240519041638498645062 box36647_9_gram461_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a321316042104065 box36647_9_gram461_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a8 box36647_9_gram461_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x84a2a4828230421082a98096925490545042 box36647_9_gram461_run40_eq (box36647_9_gram461_run48_eq))))))

def box36647_9_gram461 : Tree 11 := .close 49 0x84a2a4828230421082a9809692549054504232a190514051327031604210638443a86052504270614051a3213160421040656372605250424051904163849864506260525061405186a46194a964915461523120a465a26542657165216595647652
private theorem box36647_9_gram461_checked : box36647_9_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram459_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram461_run (by decide +kernel)

def box36647_9_gram459 : Tree 11 := .split 7 0x61949164915482a686a461949564 5 6 (160793880264098) box36647_9_gram460 box36647_9_gram461
private theorem box36647_9_gram459_checked : box36647_9_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram458_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram459_run box36647_9_gram459_left_eq box36647_9_gram459_right_eq box36647_9_gram460_checked box36647_9_gram461_checked

private def box36647_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram458_right.bind (run row36647Orientation.signs 7 0x98646152216586a4819461949164))).map Grid.toRows)
private def box36647_9_gram462_run0 : Option (Grid 11) := box36647_9_gram462_run0Rows.map Grid.ofRows
private theorem box36647_9_gram462_run0_eq : (box36647_9_gram458_right.bind (run row36647Orientation.signs 7 0x98646152216586a4819461949164)) = box36647_9_gram462_run0 := by decide +kernel

private theorem box36647_9_gram462_run : box36647_9_gram458_right.bind (run row36647Orientation.signs 7 0x98646152216586a4819461949164) = box36647_9_gram462_run0 :=
  box36647_9_gram462_run0_eq

private def box36647_9_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram462_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram462_left : Option (Grid 11) := box36647_9_gram462_leftRows.map Grid.ofRows
private theorem box36647_9_gram462_left_eq : splitChild? row36647Orientation.signs box36647_9_gram462_run0 0 0 5 6 (160793880264098) false = box36647_9_gram462_left := by decide +kernel

private def box36647_9_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram462_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram462_right : Option (Grid 11) := box36647_9_gram462_rightRows.map Grid.ofRows
private theorem box36647_9_gram462_right_eq : splitChild? row36647Orientation.signs box36647_9_gram462_run0 0 0 5 6 (160793880264098) true = box36647_9_gram462_right := by decide +kernel

private def box36647_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram462_left.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465a2654265a16595649164816450626152))).map Grid.toRows)
private def box36647_9_gram463_run0 : Option (Grid 11) := box36647_9_gram463_run0Rows.map Grid.ofRows
private theorem box36647_9_gram463_run0_eq : (box36647_9_gram462_left.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465a2654265a16595649164816450626152)) = box36647_9_gram463_run0 := by decide +kernel

private def box36647_9_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram463_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465))).map Grid.toRows)
private def box36647_9_gram463_run8 : Option (Grid 11) := box36647_9_gram463_run8Rows.map Grid.ofRows
private theorem box36647_9_gram463_run8_eq : (box36647_9_gram463_run0.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465)) = box36647_9_gram463_run8 := by decide +kernel

private def box36647_9_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram463_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052))).map Grid.toRows)
private def box36647_9_gram463_run16 : Option (Grid 11) := box36647_9_gram463_run16Rows.map Grid.ofRows
private theorem box36647_9_gram463_run16_eq : (box36647_9_gram463_run8.bind (run row36647Orientation.signs 8 0xa210a09880969086a964986490546054a05260524052)) = box36647_9_gram463_run16 := by decide +kernel

private def box36647_9_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram463_run16.bind (run row36647Orientation.signs 3 0xa210a0988096))).map Grid.toRows)
private def box36647_9_gram463_run24 : Option (Grid 11) := box36647_9_gram463_run24Rows.map Grid.ofRows
private theorem box36647_9_gram463_run24_eq : (box36647_9_gram463_run16.bind (run row36647Orientation.signs 3 0xa210a0988096)) = box36647_9_gram463_run24 := by decide +kernel

private theorem box36647_9_gram463_run : box36647_9_gram462_left.bind (run row36647Orientation.signs 27 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465a2654265a16595649164816450626152) = box36647_9_gram463_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465a2654265a16595649164816450626152 box36647_9_gram463_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465 box36647_9_gram463_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a09880969086a964986490546054a05260524052 box36647_9_gram463_run16_eq (box36647_9_gram463_run24_eq)))

def box36647_9_gram463 : Tree 11 := .close 27 0xa210a09880969086a964986490546054a05260524052504286a1a0615061905140519041a465a2654265a16595649164816450626152
private theorem box36647_9_gram463_checked : box36647_9_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram462_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram463_run (by decide +kernel)

private def box36647_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram462_right.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a0619041a46542654065956460525061))).map Grid.toRows)
private def box36647_9_gram464_run0 : Option (Grid 11) := box36647_9_gram464_run0Rows.map Grid.ofRows
private theorem box36647_9_gram464_run0_eq : (box36647_9_gram462_right.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a0619041a46542654065956460525061)) = box36647_9_gram464_run0 := by decide +kernel

private def box36647_9_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram464_run0.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042))).map Grid.toRows)
private def box36647_9_gram464_run8 : Option (Grid 11) := box36647_9_gram464_run8Rows.map Grid.ofRows
private theorem box36647_9_gram464_run8_eq : (box36647_9_gram464_run0.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042)) = box36647_9_gram464_run8 := by decide +kernel

private def box36647_9_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram464_run8.bind (run row36647Orientation.signs 3 0x6542421040a8))).map Grid.toRows)
private def box36647_9_gram464_run16 : Option (Grid 11) := box36647_9_gram464_run16Rows.map Grid.ofRows
private theorem box36647_9_gram464_run16_eq : (box36647_9_gram464_run8.bind (run row36647Orientation.signs 3 0x6542421040a8)) = box36647_9_gram464_run16 := by decide +kernel

private theorem box36647_9_gram464_run : box36647_9_gram462_right.bind (run row36647Orientation.signs 19 0x6542421040a88096a065406586a49054a05260525042a0619041a46542654065956460525061) = box36647_9_gram464_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x6542421040a88096a065406586a49054a05260525042a0619041a46542654065956460525061 box36647_9_gram464_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x6542421040a88096a065406586a49054a05260525042 box36647_9_gram464_run8_eq (box36647_9_gram464_run16_eq))

def box36647_9_gram464 : Tree 11 := .close 19 0x6542421040a88096a065406586a49054a05260525042a0619041a46542654065956460525061
private theorem box36647_9_gram464_checked : box36647_9_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram462_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram464_run (by decide +kernel)

def box36647_9_gram462 : Tree 11 := .split 7 0x98646152216586a4819461949164 5 6 (160793880264098) box36647_9_gram463 box36647_9_gram464
private theorem box36647_9_gram462_checked : box36647_9_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram458_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram462_run box36647_9_gram462_left_eq box36647_9_gram462_right_eq box36647_9_gram463_checked box36647_9_gram464_checked

def box36647_9_gram458 : Tree 11 := .split 8 0x6152215443a8a4654265619491544251 4 6 (-135645544046629) box36647_9_gram459 box36647_9_gram462
private theorem box36647_9_gram458_checked : box36647_9_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram457_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram458_run box36647_9_gram458_left_eq box36647_9_gram458_right_eq box36647_9_gram459_checked box36647_9_gram462_checked

private def box36647_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram457_right.bind (run row36647Orientation.signs 3 0x654242654251))).map Grid.toRows)
private def box36647_9_gram465_run0 : Option (Grid 11) := box36647_9_gram465_run0Rows.map Grid.ofRows
private theorem box36647_9_gram465_run0_eq : (box36647_9_gram457_right.bind (run row36647Orientation.signs 3 0x654242654251)) = box36647_9_gram465_run0 := by decide +kernel

private theorem box36647_9_gram465_run : box36647_9_gram457_right.bind (run row36647Orientation.signs 3 0x654242654251) = box36647_9_gram465_run0 :=
  box36647_9_gram465_run0_eq

def box36647_9_gram465 : Tree 11 := .close 3 0x654242654251
private theorem box36647_9_gram465_checked : box36647_9_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram457_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram465_run (by decide +kernel)

def box36647_9_gram457 : Tree 11 := .split 3 0x42a621a5a265 4 5 (22478031068008) box36647_9_gram458 box36647_9_gram465
private theorem box36647_9_gram457_checked : box36647_9_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram456_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram457_run box36647_9_gram457_left_eq box36647_9_gram457_right_eq box36647_9_gram458_checked box36647_9_gram465_checked

private def box36647_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram456_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265))).map Grid.toRows)
private def box36647_9_gram466_run0 : Option (Grid 11) := box36647_9_gram466_run0Rows.map Grid.ofRows
private theorem box36647_9_gram466_run0_eq : (box36647_9_gram456_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265)) = box36647_9_gram466_run0 := by decide +kernel

private theorem box36647_9_gram466_run : box36647_9_gram456_right.bind (run row36647Orientation.signs 6 0x4296927676a5a75221a5a265) = box36647_9_gram466_run0 :=
  box36647_9_gram466_run0_eq

private def box36647_9_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram466_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram466_left : Option (Grid 11) := box36647_9_gram466_leftRows.map Grid.ofRows
private theorem box36647_9_gram466_left_eq : splitChild? row36647Orientation.signs box36647_9_gram466_run0 0 0 4 5 (22478031068008) false = box36647_9_gram466_left := by decide +kernel

private def box36647_9_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram466_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram466_right : Option (Grid 11) := box36647_9_gram466_rightRows.map Grid.ofRows
private theorem box36647_9_gram466_right_eq : splitChild? row36647Orientation.signs box36647_9_gram466_run0 0 0 4 5 (22478031068008) true = box36647_9_gram466_right := by decide +kernel

private def box36647_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram466_left.bind (run row36647Orientation.signs 5 0x90419154425140515041))).map Grid.toRows)
private def box36647_9_gram467_run0 : Option (Grid 11) := box36647_9_gram467_run0Rows.map Grid.ofRows
private theorem box36647_9_gram467_run0_eq : (box36647_9_gram466_left.bind (run row36647Orientation.signs 5 0x90419154425140515041)) = box36647_9_gram467_run0 := by decide +kernel

private theorem box36647_9_gram467_run : box36647_9_gram466_left.bind (run row36647Orientation.signs 5 0x90419154425140515041) = box36647_9_gram467_run0 :=
  box36647_9_gram467_run0_eq

private def box36647_9_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram467_run0 0 0 4 6 (-135645544046629) false).map Grid.toRows)
private def box36647_9_gram467_left : Option (Grid 11) := box36647_9_gram467_leftRows.map Grid.ofRows
private theorem box36647_9_gram467_left_eq : splitChild? row36647Orientation.signs box36647_9_gram467_run0 0 0 4 6 (-135645544046629) false = box36647_9_gram467_left := by decide +kernel

private def box36647_9_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram467_run0 0 0 4 6 (-135645544046629) true).map Grid.toRows)
private def box36647_9_gram467_right : Option (Grid 11) := box36647_9_gram467_rightRows.map Grid.ofRows
private theorem box36647_9_gram467_right_eq : splitChild? row36647Orientation.signs box36647_9_gram467_run0 0 0 4 6 (-135645544046629) true = box36647_9_gram467_right := by decide +kernel

private def box36647_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram467_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_9_gram468_run0 : Option (Grid 11) := box36647_9_gram468_run0Rows.map Grid.ofRows
private theorem box36647_9_gram468_run0_eq : (box36647_9_gram467_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_9_gram468_run0 := by decide +kernel

private theorem box36647_9_gram468_run : box36647_9_gram467_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_9_gram468_run0 :=
  box36647_9_gram468_run0_eq

private def box36647_9_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram468_run0 0 0 5 6 (185942216481569) false).map Grid.toRows)
private def box36647_9_gram468_left : Option (Grid 11) := box36647_9_gram468_leftRows.map Grid.ofRows
private theorem box36647_9_gram468_left_eq : splitChild? row36647Orientation.signs box36647_9_gram468_run0 0 0 5 6 (185942216481569) false = box36647_9_gram468_left := by decide +kernel

private def box36647_9_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram468_run0 0 0 5 6 (185942216481569) true).map Grid.toRows)
private def box36647_9_gram468_right : Option (Grid 11) := box36647_9_gram468_rightRows.map Grid.ofRows
private theorem box36647_9_gram468_right_eq : splitChild? row36647Orientation.signs box36647_9_gram468_run0 0 0 5 6 (185942216481569) true = box36647_9_gram468_right := by decide +kernel

private def box36647_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram468_left.bind (run row36647Orientation.signs 8 0x63849864637276a586a471a25062a7526152605243a821a5a765a465a2654265))).map Grid.toRows)
private def box36647_9_gram469_run0 : Option (Grid 11) := box36647_9_gram469_run0Rows.map Grid.ofRows
private theorem box36647_9_gram469_run0_eq : (box36647_9_gram468_left.bind (run row36647Orientation.signs 8 0x63849864637276a586a471a25062a7526152605243a821a5a765a465a2654265)) = box36647_9_gram469_run0 := by decide +kernel

private def box36647_9_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram469_run0.bind (run row36647Orientation.signs 8 0x63849864637276a586a471a25062a752))).map Grid.toRows)
private def box36647_9_gram469_run8 : Option (Grid 11) := box36647_9_gram469_run8Rows.map Grid.ofRows
private theorem box36647_9_gram469_run8_eq : (box36647_9_gram469_run0.bind (run row36647Orientation.signs 8 0x63849864637276a586a471a25062a752)) = box36647_9_gram469_run8 := by decide +kernel

private theorem box36647_9_gram469_run : box36647_9_gram468_left.bind (run row36647Orientation.signs 16 0x63849864637276a586a471a25062a7526152605243a821a5a765a465a2654265) = box36647_9_gram469_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x63849864637276a586a471a25062a7526152605243a821a5a765a465a2654265 box36647_9_gram469_run0_eq (box36647_9_gram469_run8_eq)

private def box36647_9_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram469_run8 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram469_left : Option (Grid 11) := box36647_9_gram469_leftRows.map Grid.ofRows
private theorem box36647_9_gram469_left_eq : splitChild? row36647Orientation.signs box36647_9_gram469_run8 0 0 4 5 (9903862959273) false = box36647_9_gram469_left := by decide +kernel

private def box36647_9_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram469_run8 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram469_right : Option (Grid 11) := box36647_9_gram469_rightRows.map Grid.ofRows
private theorem box36647_9_gram469_right_eq : splitChild? row36647Orientation.signs box36647_9_gram469_run8 0 0 4 5 (9903862959273) true = box36647_9_gram469_right := by decide +kernel

private def box36647_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram469_left.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a4654265216561949564915490545062605240525041))).map Grid.toRows)
private def box36647_9_gram470_run0 : Option (Grid 11) := box36647_9_gram470_run0Rows.map Grid.ofRows
private theorem box36647_9_gram470_run0_eq : (box36647_9_gram469_left.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a4654265216561949564915490545062605240525041)) = box36647_9_gram470_run0 := by decide +kernel

private def box36647_9_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram470_run0.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a46542652165))).map Grid.toRows)
private def box36647_9_gram470_run8 : Option (Grid 11) := box36647_9_gram470_run8Rows.map Grid.ofRows
private theorem box36647_9_gram470_run8_eq : (box36647_9_gram470_run0.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a46542652165)) = box36647_9_gram470_run8 := by decide +kernel

private def box36647_9_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram470_run8.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042))).map Grid.toRows)
private def box36647_9_gram470_run16 : Option (Grid 11) := box36647_9_gram470_run16Rows.map Grid.ofRows
private theorem box36647_9_gram470_run16_eq : (box36647_9_gram470_run8.bind (run row36647Orientation.signs 8 0xa210a0988096216586a46194a96491549054a083a052605240525042)) = box36647_9_gram470_run16 := by decide +kernel

private def box36647_9_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram470_run16.bind (run row36647Orientation.signs 6 0xa210a0988096216586a46194))).map Grid.toRows)
private def box36647_9_gram470_run24 : Option (Grid 11) := box36647_9_gram470_run24Rows.map Grid.ofRows
private theorem box36647_9_gram470_run24_eq : (box36647_9_gram470_run16.bind (run row36647Orientation.signs 6 0xa210a0988096216586a46194)) = box36647_9_gram470_run24 := by decide +kernel

private theorem box36647_9_gram470_run : box36647_9_gram469_left.bind (run row36647Orientation.signs 30 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a4654265216561949564915490545062605240525041) = box36647_9_gram470_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a4654265216561949564915490545062605240525041 box36647_9_gram470_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a46542652165 box36647_9_gram470_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a0988096216586a46194a96491549054a083a052605240525042 box36647_9_gram470_run16_eq (box36647_9_gram470_run24_eq)))

def box36647_9_gram470 : Tree 11 := .close 30 0xa210a0988096216586a46194a96491549054a083a052605240525042a3213160421080963176a4654265216561949564915490545062605240525041
private theorem box36647_9_gram470_checked : box36647_9_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram469_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram470_run (by decide +kernel)

private def box36647_9_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram469_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram471_run0 : Option (Grid 11) := box36647_9_gram471_run0Rows.map Grid.ofRows
private theorem box36647_9_gram471_run0_eq : (box36647_9_gram469_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram471_run0 := by decide +kernel

private theorem box36647_9_gram471_run : box36647_9_gram469_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram471_run0 :=
  box36647_9_gram471_run0_eq

def box36647_9_gram471 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram471_checked : box36647_9_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram469_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram471_run (by decide +kernel)

def box36647_9_gram469 : Tree 11 := .split 16 0x63849864637276a586a471a25062a7526152605243a821a5a765a465a2654265 4 5 (9903862959273) box36647_9_gram470 box36647_9_gram471
private theorem box36647_9_gram469_checked : box36647_9_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram468_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram469_run box36647_9_gram469_left_eq box36647_9_gram469_right_eq box36647_9_gram470_checked box36647_9_gram471_checked

private def box36647_9_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram468_right.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a46194915471a2a7527495a765a465a26542659564))).map Grid.toRows)
private def box36647_9_gram472_run0 : Option (Grid 11) := box36647_9_gram472_run0Rows.map Grid.ofRows
private theorem box36647_9_gram472_run0_eq : (box36647_9_gram468_right.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a46194915471a2a7527495a765a465a26542659564)) = box36647_9_gram472_run0 := by decide +kernel

private def box36647_9_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_run0.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a461949154))).map Grid.toRows)
private def box36647_9_gram472_run8 : Option (Grid 11) := box36647_9_gram472_run8Rows.map Grid.ofRows
private theorem box36647_9_gram472_run8_eq : (box36647_9_gram472_run0.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a461949154)) = box36647_9_gram472_run8 := by decide +kernel

private def box36647_9_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_run8.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a3213176217663725062615260523270))).map Grid.toRows)
private def box36647_9_gram472_run16 : Option (Grid 11) := box36647_9_gram472_run16Rows.map Grid.ofRows
private theorem box36647_9_gram472_run16_eq : (box36647_9_gram472_run8.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a3213176217663725062615260523270)) = box36647_9_gram472_run16 := by decide +kernel

private def box36647_9_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_run16.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051))).map Grid.toRows)
private def box36647_9_gram472_run24 : Option (Grid 11) := box36647_9_gram472_run24Rows.map Grid.ofRows
private theorem box36647_9_gram472_run24_eq : (box36647_9_gram472_run16.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051)) = box36647_9_gram472_run24 := by decide +kernel

private def box36647_9_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_run24.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a8))).map Grid.toRows)
private def box36647_9_gram472_run32 : Option (Grid 11) := box36647_9_gram472_run32Rows.map Grid.ofRows
private theorem box36647_9_gram472_run32_eq : (box36647_9_gram472_run24.bind (run row36647Orientation.signs 8 0x43a8a361638443a8a361638443a86372a342327043a8)) = box36647_9_gram472_run32 := by decide +kernel

private def box36647_9_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_run32.bind (run row36647Orientation.signs 3 0x43a8a3616384))).map Grid.toRows)
private def box36647_9_gram472_run40 : Option (Grid 11) := box36647_9_gram472_run40Rows.map Grid.ofRows
private theorem box36647_9_gram472_run40_eq : (box36647_9_gram472_run32.bind (run row36647Orientation.signs 3 0x43a8a3616384)) = box36647_9_gram472_run40 := by decide +kernel

private theorem box36647_9_gram472_run : box36647_9_gram468_right.bind (run row36647Orientation.signs 43 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a46194915471a2a7527495a765a465a26542659564) = box36647_9_gram472_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a46194915471a2a7527495a765a465a26542659564 box36647_9_gram472_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a461949154 box36647_9_gram472_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a3213176217663725062615260523270 box36647_9_gram472_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051 box36647_9_gram472_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x43a8a361638443a8a361638443a86372a342327043a8 box36647_9_gram472_run32_eq (box36647_9_gram472_run40_eq)))))

private def box36647_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram472_run40 0 0 4 5 (9903862959273) false).map Grid.toRows)
private def box36647_9_gram472_left : Option (Grid 11) := box36647_9_gram472_leftRows.map Grid.ofRows
private theorem box36647_9_gram472_left_eq : splitChild? row36647Orientation.signs box36647_9_gram472_run40 0 0 4 5 (9903862959273) false = box36647_9_gram472_left := by decide +kernel

private def box36647_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram472_run40 0 0 4 5 (9903862959273) true).map Grid.toRows)
private def box36647_9_gram472_right : Option (Grid 11) := box36647_9_gram472_rightRows.map Grid.ofRows
private theorem box36647_9_gram472_right_eq : splitChild? row36647Orientation.signs box36647_9_gram472_run40 0 0 4 5 (9903862959273) true = box36647_9_gram472_right := by decide +kernel

private def box36647_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_left.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a4654265619463849564915460524052a34242515041))).map Grid.toRows)
private def box36647_9_gram473_run0 : Option (Grid 11) := box36647_9_gram473_run0Rows.map Grid.ofRows
private theorem box36647_9_gram473_run0_eq : (box36647_9_gram472_left.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a4654265619463849564915460524052a34242515041)) = box36647_9_gram473_run0 := by decide +kernel

private def box36647_9_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram473_run0.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a46542656194))).map Grid.toRows)
private def box36647_9_gram473_run8 : Option (Grid 11) := box36647_9_gram473_run8Rows.map Grid.ofRows
private theorem box36647_9_gram473_run8_eq : (box36647_9_gram473_run0.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a46542656194)) = box36647_9_gram473_run8 := by decide +kernel

private def box36647_9_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram473_run8.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a05260524052))).map Grid.toRows)
private def box36647_9_gram473_run16 : Option (Grid 11) := box36647_9_gram473_run16Rows.map Grid.ofRows
private theorem box36647_9_gram473_run16_eq : (box36647_9_gram473_run8.bind (run row36647Orientation.signs 8 0x419090a840a88096a06586a4a9649054a0838043a05260524052)) = box36647_9_gram473_run16 := by decide +kernel

private def box36647_9_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram473_run16.bind (run row36647Orientation.signs 5 0x419090a840a88096a065))).map Grid.toRows)
private def box36647_9_gram473_run24 : Option (Grid 11) := box36647_9_gram473_run24Rows.map Grid.ofRows
private theorem box36647_9_gram473_run24_eq : (box36647_9_gram473_run16.bind (run row36647Orientation.signs 5 0x419090a840a88096a065)) = box36647_9_gram473_run24 := by decide +kernel

private theorem box36647_9_gram473_run : box36647_9_gram472_left.bind (run row36647Orientation.signs 29 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a4654265619463849564915460524052a34242515041) = box36647_9_gram473_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a4654265619463849564915460524052a34242515041 box36647_9_gram473_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a46542656194 box36647_9_gram473_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x419090a840a88096a06586a4a9649054a0838043a05260524052 box36647_9_gram473_run16_eq (box36647_9_gram473_run24_eq)))

def box36647_9_gram473 : Tree 11 := .close 29 0x419090a840a88096a06586a4a9649054a0838043a052605240525042a3613160421043a8a4654265619463849564915460524052a34242515041
private theorem box36647_9_gram473_checked : box36647_9_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram472_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram473_run (by decide +kernel)

private def box36647_9_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram472_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_9_gram474_run0 : Option (Grid 11) := box36647_9_gram474_run0Rows.map Grid.ofRows
private theorem box36647_9_gram474_run0_eq : (box36647_9_gram472_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_9_gram474_run0 := by decide +kernel

private theorem box36647_9_gram474_run : box36647_9_gram472_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_9_gram474_run0 :=
  box36647_9_gram474_run0_eq

def box36647_9_gram474 : Tree 11 := .close 2 0x52644251
private theorem box36647_9_gram474_checked : box36647_9_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram472_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram474_run (by decide +kernel)

def box36647_9_gram472 : Tree 11 := .split 43 0x43a8a361638443a8a361638443a86372a342327043a83176506261526052a342704143a84051a32131762176637250626152605232709864704176a521a5a17586a46194915471a2a7527495a765a465a26542659564 4 5 (9903862959273) box36647_9_gram473 box36647_9_gram474
private theorem box36647_9_gram472_checked : box36647_9_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram468_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram472_run box36647_9_gram472_left_eq box36647_9_gram472_right_eq box36647_9_gram473_checked box36647_9_gram474_checked

def box36647_9_gram468 : Tree 11 := .split 1 0x9564 5 6 (185942216481569) box36647_9_gram469 box36647_9_gram472
private theorem box36647_9_gram468_checked : box36647_9_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram467_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram468_run box36647_9_gram468_left_eq box36647_9_gram468_right_eq box36647_9_gram469_checked box36647_9_gram472_checked

private def box36647_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram467_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_9_gram475_run0 : Option (Grid 11) := box36647_9_gram475_run0Rows.map Grid.ofRows
private theorem box36647_9_gram475_run0_eq : (box36647_9_gram467_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_9_gram475_run0 := by decide +kernel

private theorem box36647_9_gram475_run : box36647_9_gram467_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_9_gram475_run0 :=
  box36647_9_gram475_run0_eq

private def box36647_9_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram475_run0 0 0 5 6 (185942216481569) false).map Grid.toRows)
private def box36647_9_gram475_left : Option (Grid 11) := box36647_9_gram475_leftRows.map Grid.ofRows
private theorem box36647_9_gram475_left_eq : splitChild? row36647Orientation.signs box36647_9_gram475_run0 0 0 5 6 (185942216481569) false = box36647_9_gram475_left := by decide +kernel

private def box36647_9_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram475_run0 0 0 5 6 (185942216481569) true).map Grid.toRows)
private def box36647_9_gram475_right : Option (Grid 11) := box36647_9_gram475_rightRows.map Grid.ofRows
private theorem box36647_9_gram475_right_eq : splitChild? row36647Orientation.signs box36647_9_gram475_run0 0 0 5 6 (185942216481569) true = box36647_9_gram475_right := by decide +kernel

private def box36647_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram475_left.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194a96491646152504221a5a465a2654265))).map Grid.toRows)
private def box36647_9_gram476_run0 : Option (Grid 11) := box36647_9_gram476_run0Rows.map Grid.ofRows
private theorem box36647_9_gram476_run0_eq : (box36647_9_gram475_left.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194a96491646152504221a5a465a2654265)) = box36647_9_gram476_run0 := by decide +kernel

private def box36647_9_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram476_run0.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194))).map Grid.toRows)
private def box36647_9_gram476_run8 : Option (Grid 11) := box36647_9_gram476_run8Rows.map Grid.ofRows
private theorem box36647_9_gram476_run8_eq : (box36647_9_gram476_run0.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194)) = box36647_9_gram476_run8 := by decide +kernel

private def box36647_9_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram476_run8.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a0625062605250619041604140218095))).map Grid.toRows)
private def box36647_9_gram476_run16 : Option (Grid 11) := box36647_9_gram476_run16Rows.map Grid.ofRows
private theorem box36647_9_gram476_run16_eq : (box36647_9_gram476_run8.bind (run row36647Orientation.signs 8 0xa0988096a065a0849054a0625062605250619041604140218095)) = box36647_9_gram476_run16 := by decide +kernel

private def box36647_9_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram476_run16.bind (run row36647Orientation.signs 5 0xa0988096a065a0849054))).map Grid.toRows)
private def box36647_9_gram476_run24 : Option (Grid 11) := box36647_9_gram476_run24Rows.map Grid.ofRows
private theorem box36647_9_gram476_run24_eq : (box36647_9_gram476_run16.bind (run row36647Orientation.signs 5 0xa0988096a065a0849054)) = box36647_9_gram476_run24 := by decide +kernel

private theorem box36647_9_gram476_run : box36647_9_gram475_left.bind (run row36647Orientation.signs 29 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194a96491646152504221a5a465a2654265) = box36647_9_gram476_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194a96491646152504221a5a465a2654265 box36647_9_gram476_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194 box36647_9_gram476_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa0988096a065a0849054a0625062605250619041604140218095 box36647_9_gram476_run16_eq (box36647_9_gram476_run24_eq)))

def box36647_9_gram476 : Tree 11 := .close 29 0xa0988096a065a0849054a062506260525061904160414021809598649164615290514051216586a46194a96491646152504221a5a465a2654265
private theorem box36647_9_gram476_checked : box36647_9_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram475_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram476_run (by decide +kernel)

private def box36647_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram475_right.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495a765a465a26542659564a06250626052))).map Grid.toRows)
private def box36647_9_gram477_run0 : Option (Grid 11) := box36647_9_gram477_run0Rows.map Grid.ofRows
private theorem box36647_9_gram477_run0_eq : (box36647_9_gram475_right.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495a765a465a26542659564a06250626052)) = box36647_9_gram477_run0 := by decide +kernel

private def box36647_9_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run0.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495))).map Grid.toRows)
private def box36647_9_gram477_run8 : Option (Grid 11) := box36647_9_gram477_run8Rows.map Grid.ofRows
private theorem box36647_9_gram477_run8_eq : (box36647_9_gram477_run0.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495)) = box36647_9_gram477_run8 := by decide +kernel

private def box36647_9_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run8.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a5))).map Grid.toRows)
private def box36647_9_gram477_run16 : Option (Grid 11) := box36647_9_gram477_run16Rows.map Grid.ofRows
private theorem box36647_9_gram477_run16_eq : (box36647_9_gram477_run8.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a5)) = box36647_9_gram477_run16 := by decide +kernel

private def box36647_9_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run16.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176))).map Grid.toRows)
private def box36647_9_gram477_run24 : Option (Grid 11) := box36647_9_gram477_run24Rows.map Grid.ofRows
private theorem box36647_9_gram477_run24_eq : (box36647_9_gram477_run16.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176)) = box36647_9_gram477_run24 := by decide +kernel

private def box36647_9_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run24.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a34253424021))).map Grid.toRows)
private def box36647_9_gram477_run32 : Option (Grid 11) := box36647_9_gram477_run32Rows.map Grid.ofRows
private theorem box36647_9_gram477_run32_eq : (box36647_9_gram477_run24.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a34253424021)) = box36647_9_gram477_run32 := by decide +kernel

private def box36647_9_gram477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run32.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a17571656194))).map Grid.toRows)
private def box36647_9_gram477_run40 : Option (Grid 11) := box36647_9_gram477_run40Rows.map Grid.ofRows
private theorem box36647_9_gram477_run40_eq : (box36647_9_gram477_run32.bind (run row36647Orientation.signs 8 0x21a02150a065a08380435042a361421043a8a17571656194)) = box36647_9_gram477_run40 := by decide +kernel

private def box36647_9_gram477_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram477_run40.bind (run row36647Orientation.signs 4 0x21a02150a065a083))).map Grid.toRows)
private def box36647_9_gram477_run48 : Option (Grid 11) := box36647_9_gram477_run48Rows.map Grid.ofRows
private theorem box36647_9_gram477_run48_eq : (box36647_9_gram477_run40.bind (run row36647Orientation.signs 4 0x21a02150a065a083)) = box36647_9_gram477_run48 := by decide +kernel

private theorem box36647_9_gram477_run : box36647_9_gram475_right.bind (run row36647Orientation.signs 52 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495a765a465a26542659564a06250626052) = box36647_9_gram477_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495a765a465a26542659564a06250626052 box36647_9_gram477_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495 box36647_9_gram477_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a5 box36647_9_gram477_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176 box36647_9_gram477_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a34253424021 box36647_9_gram477_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x21a02150a065a08380435042a361421043a8a17571656194 box36647_9_gram477_run40_eq (box36647_9_gram477_run48_eq))))))

def box36647_9_gram477 : Tree 11 := .close 52 0x21a02150a065a08380435042a361421043a8a1757165619463849164315463726152a342534240213270215043a85042a361704142103176a17571656384637261524051215076a586a461949154a7525042405143a87495a765a465a26542659564a06250626052
private theorem box36647_9_gram477_checked : box36647_9_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram475_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram477_run (by decide +kernel)

def box36647_9_gram475 : Tree 11 := .split 3 0x619491549564 5 6 (185942216481569) box36647_9_gram476 box36647_9_gram477
private theorem box36647_9_gram475_checked : box36647_9_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram467_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram475_run box36647_9_gram475_left_eq box36647_9_gram475_right_eq box36647_9_gram476_checked box36647_9_gram477_checked

def box36647_9_gram467 : Tree 11 := .split 5 0x90419154425140515041 4 6 (-135645544046629) box36647_9_gram468 box36647_9_gram475
private theorem box36647_9_gram467_checked : box36647_9_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram466_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram467_run box36647_9_gram467_left_eq box36647_9_gram467_right_eq box36647_9_gram468_checked box36647_9_gram475_checked

private def box36647_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram466_right.bind (run row36647Orientation.signs 8 0x4251429621767694619492649154956274627652645261526542429692544276749595644251))).map Grid.toRows)
private def box36647_9_gram478_run0 : Option (Grid 11) := box36647_9_gram478_run0Rows.map Grid.ofRows
private theorem box36647_9_gram478_run0_eq : (box36647_9_gram466_right.bind (run row36647Orientation.signs 8 0x4251429621767694619492649154956274627652645261526542429692544276749595644251)) = box36647_9_gram478_run0 := by decide +kernel

private def box36647_9_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram478_run0.bind (run row36647Orientation.signs 8 0x42514296217676946194926491549562746276526452))).map Grid.toRows)
private def box36647_9_gram478_run8 : Option (Grid 11) := box36647_9_gram478_run8Rows.map Grid.ofRows
private theorem box36647_9_gram478_run8_eq : (box36647_9_gram478_run0.bind (run row36647Orientation.signs 8 0x42514296217676946194926491549562746276526452)) = box36647_9_gram478_run8 := by decide +kernel

private def box36647_9_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram478_run8.bind (run row36647Orientation.signs 3 0x425142962176))).map Grid.toRows)
private def box36647_9_gram478_run16 : Option (Grid 11) := box36647_9_gram478_run16Rows.map Grid.ofRows
private theorem box36647_9_gram478_run16_eq : (box36647_9_gram478_run8.bind (run row36647Orientation.signs 3 0x425142962176)) = box36647_9_gram478_run16 := by decide +kernel

private theorem box36647_9_gram478_run : box36647_9_gram466_right.bind (run row36647Orientation.signs 19 0x4251429621767694619492649154956274627652645261526542429692544276749595644251) = box36647_9_gram478_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x4251429621767694619492649154956274627652645261526542429692544276749595644251 box36647_9_gram478_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42514296217676946194926491549562746276526452 box36647_9_gram478_run8_eq (box36647_9_gram478_run16_eq))

def box36647_9_gram478 : Tree 11 := .close 19 0x4251429621767694619492649154956274627652645261526542429692544276749595644251
private theorem box36647_9_gram478_checked : box36647_9_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram466_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram478_run (by decide +kernel)

def box36647_9_gram466 : Tree 11 := .split 6 0x4296927676a5a75221a5a265 4 5 (22478031068008) box36647_9_gram467 box36647_9_gram478
private theorem box36647_9_gram466_checked : box36647_9_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram456_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram466_run box36647_9_gram466_left_eq box36647_9_gram466_right_eq box36647_9_gram467_checked box36647_9_gram478_checked

def box36647_9_gram456 : Tree 11 := .split 0 0x0 5 6 (173368048372834) box36647_9_gram457 box36647_9_gram466
private theorem box36647_9_gram456_checked : box36647_9_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram455_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram456_run box36647_9_gram456_left_eq box36647_9_gram456_right_eq box36647_9_gram457_checked box36647_9_gram466_checked

private def box36647_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram455_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram479_run0 : Option (Grid 11) := box36647_9_gram479_run0Rows.map Grid.ofRows
private theorem box36647_9_gram479_run0_eq : (box36647_9_gram455_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram479_run0 := by decide +kernel

private theorem box36647_9_gram479_run : box36647_9_gram455_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_9_gram479_run0 :=
  box36647_9_gram479_run0_eq

private def box36647_9_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram479_run0 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram479_left : Option (Grid 11) := box36647_9_gram479_leftRows.map Grid.ofRows
private theorem box36647_9_gram479_left_eq : splitChild? row36647Orientation.signs box36647_9_gram479_run0 0 0 5 6 (173368048372834) false = box36647_9_gram479_left := by decide +kernel

private def box36647_9_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram479_run0 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram479_right : Option (Grid 11) := box36647_9_gram479_rightRows.map Grid.ofRows
private theorem box36647_9_gram479_right_eq : splitChild? row36647Orientation.signs box36647_9_gram479_run0 0 0 5 6 (173368048372834) true = box36647_9_gram479_right := by decide +kernel

private def box36647_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram479_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_9_gram480_run0 : Option (Grid 11) := box36647_9_gram480_run0Rows.map Grid.ofRows
private theorem box36647_9_gram480_run0_eq : (box36647_9_gram479_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_9_gram480_run0 := by decide +kernel

private theorem box36647_9_gram480_run : box36647_9_gram479_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_9_gram480_run0 :=
  box36647_9_gram480_run0_eq

private def box36647_9_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram480_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram480_left : Option (Grid 11) := box36647_9_gram480_leftRows.map Grid.ofRows
private theorem box36647_9_gram480_left_eq : splitChild? row36647Orientation.signs box36647_9_gram480_run0 0 0 4 5 (22478031068008) false = box36647_9_gram480_left := by decide +kernel

private def box36647_9_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram480_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram480_right : Option (Grid 11) := box36647_9_gram480_rightRows.map Grid.ofRows
private theorem box36647_9_gram480_right_eq : splitChild? row36647Orientation.signs box36647_9_gram480_run0 0 0 4 5 (22478031068008) true = box36647_9_gram480_right := by decide +kernel

private def box36647_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram480_left.bind (run row36647Orientation.signs 7 0x6542421040512150504242654251))).map Grid.toRows)
private def box36647_9_gram481_run0 : Option (Grid 11) := box36647_9_gram481_run0Rows.map Grid.ofRows
private theorem box36647_9_gram481_run0_eq : (box36647_9_gram480_left.bind (run row36647Orientation.signs 7 0x6542421040512150504242654251)) = box36647_9_gram481_run0 := by decide +kernel

private theorem box36647_9_gram481_run : box36647_9_gram480_left.bind (run row36647Orientation.signs 7 0x6542421040512150504242654251) = box36647_9_gram481_run0 :=
  box36647_9_gram481_run0_eq

def box36647_9_gram481 : Tree 11 := .close 7 0x6542421040512150504242654251
private theorem box36647_9_gram481_checked : box36647_9_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram480_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram481_run (by decide +kernel)

private def box36647_9_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram480_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram482_run0 : Option (Grid 11) := box36647_9_gram482_run0Rows.map Grid.ofRows
private theorem box36647_9_gram482_run0_eq : (box36647_9_gram480_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram482_run0 := by decide +kernel

private theorem box36647_9_gram482_run : box36647_9_gram480_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram482_run0 :=
  box36647_9_gram482_run0_eq

def box36647_9_gram482 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram482_checked : box36647_9_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram480_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram482_run (by decide +kernel)

def box36647_9_gram480 : Tree 11 := .split 1 0x4265 4 5 (22478031068008) box36647_9_gram481 box36647_9_gram482
private theorem box36647_9_gram480_checked : box36647_9_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram479_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram480_run box36647_9_gram480_left_eq box36647_9_gram480_right_eq box36647_9_gram481_checked box36647_9_gram482_checked

private def box36647_9_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram479_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652))).map Grid.toRows)
private def box36647_9_gram483_run0 : Option (Grid 11) := box36647_9_gram483_run0Rows.map Grid.ofRows
private theorem box36647_9_gram483_run0_eq : (box36647_9_gram479_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652)) = box36647_9_gram483_run0 := by decide +kernel

private theorem box36647_9_gram483_run : box36647_9_gram479_right.bind (run row36647Orientation.signs 6 0x427621a57495a26595647652) = box36647_9_gram483_run0 :=
  box36647_9_gram483_run0_eq

private def box36647_9_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram483_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram483_left : Option (Grid 11) := box36647_9_gram483_leftRows.map Grid.ofRows
private theorem box36647_9_gram483_left_eq : splitChild? row36647Orientation.signs box36647_9_gram483_run0 0 0 4 5 (22478031068008) false = box36647_9_gram483_left := by decide +kernel

private def box36647_9_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram483_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram483_right : Option (Grid 11) := box36647_9_gram483_rightRows.map Grid.ofRows
private theorem box36647_9_gram483_right_eq : splitChild? row36647Orientation.signs box36647_9_gram483_run0 0 0 4 5 (22478031068008) true = box36647_9_gram483_right := by decide +kernel

private def box36647_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram483_left.bind (run row36647Orientation.signs 8 0x9164915461545462645261526542215042105042405121545042405142655062605242515041))).map Grid.toRows)
private def box36647_9_gram484_run0 : Option (Grid 11) := box36647_9_gram484_run0Rows.map Grid.ofRows
private theorem box36647_9_gram484_run0_eq : (box36647_9_gram483_left.bind (run row36647Orientation.signs 8 0x9164915461545462645261526542215042105042405121545042405142655062605242515041)) = box36647_9_gram484_run0 := by decide +kernel

private def box36647_9_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram484_run0.bind (run row36647Orientation.signs 8 0x91649154615454626452615265422150421050424051))).map Grid.toRows)
private def box36647_9_gram484_run8 : Option (Grid 11) := box36647_9_gram484_run8Rows.map Grid.ofRows
private theorem box36647_9_gram484_run8_eq : (box36647_9_gram484_run0.bind (run row36647Orientation.signs 8 0x91649154615454626452615265422150421050424051)) = box36647_9_gram484_run8 := by decide +kernel

private def box36647_9_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram484_run8.bind (run row36647Orientation.signs 3 0x916491546154))).map Grid.toRows)
private def box36647_9_gram484_run16 : Option (Grid 11) := box36647_9_gram484_run16Rows.map Grid.ofRows
private theorem box36647_9_gram484_run16_eq : (box36647_9_gram484_run8.bind (run row36647Orientation.signs 3 0x916491546154)) = box36647_9_gram484_run16 := by decide +kernel

private theorem box36647_9_gram484_run : box36647_9_gram483_left.bind (run row36647Orientation.signs 19 0x9164915461545462645261526542215042105042405121545042405142655062605242515041) = box36647_9_gram484_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9164915461545462645261526542215042105042405121545042405142655062605242515041 box36647_9_gram484_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x91649154615454626452615265422150421050424051 box36647_9_gram484_run8_eq (box36647_9_gram484_run16_eq))

def box36647_9_gram484 : Tree 11 := .close 19 0x9164915461545462645261526542215042105042405121545042405142655062605242515041
private theorem box36647_9_gram484_checked : box36647_9_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram483_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram484_run (by decide +kernel)

private def box36647_9_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram483_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram485_run0 : Option (Grid 11) := box36647_9_gram485_run0Rows.map Grid.ofRows
private theorem box36647_9_gram485_run0_eq : (box36647_9_gram483_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram485_run0 := by decide +kernel

private theorem box36647_9_gram485_run : box36647_9_gram483_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram485_run0 :=
  box36647_9_gram485_run0_eq

def box36647_9_gram485 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram485_checked : box36647_9_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram483_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram485_run (by decide +kernel)

def box36647_9_gram483 : Tree 11 := .split 6 0x427621a57495a26595647652 4 5 (22478031068008) box36647_9_gram484 box36647_9_gram485
private theorem box36647_9_gram483_checked : box36647_9_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram479_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram483_run box36647_9_gram483_left_eq box36647_9_gram483_right_eq box36647_9_gram484_checked box36647_9_gram485_checked

def box36647_9_gram479 : Tree 11 := .split 1 0x4296 5 6 (173368048372834) box36647_9_gram480 box36647_9_gram483
private theorem box36647_9_gram479_checked : box36647_9_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram455_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram479_run box36647_9_gram479_left_eq box36647_9_gram479_right_eq box36647_9_gram480_checked box36647_9_gram483_checked

def box36647_9_gram455 : Tree 11 := .split 0 0x0 4 6 (-123071375937893) box36647_9_gram456 box36647_9_gram479
theorem box36647_9_gram455_checked : box36647_9_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram355_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram455_run box36647_9_gram455_left_eq box36647_9_gram455_right_eq box36647_9_gram456_checked box36647_9_gram479_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
