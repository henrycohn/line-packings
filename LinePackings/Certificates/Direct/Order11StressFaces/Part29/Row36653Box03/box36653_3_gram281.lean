module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram280_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram281_run0 : Option (Grid 11) := box36653_3_gram281_run0Rows.map Grid.ofRows
private theorem box36653_3_gram281_run0_eq : (box36653_3_gram280_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram281_run0 := by decide +kernel

private theorem box36653_3_gram281_run : box36653_3_gram280_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram281_run0 :=
  box36653_3_gram281_run0_eq

private def box36653_3_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram281_run0 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram281_left : Option (Grid 11) := box36653_3_gram281_leftRows.map Grid.ofRows
private theorem box36653_3_gram281_left_eq : splitChild? row36653Orientation.signs box36653_3_gram281_run0 0 0 0 8 (144482044541165) false = box36653_3_gram281_left := by decide +kernel

private def box36653_3_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram281_run0 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram281_right : Option (Grid 11) := box36653_3_gram281_rightRows.map Grid.ofRows
private theorem box36653_3_gram281_right_eq : splitChild? row36653Orientation.signs box36653_3_gram281_run0 0 0 0 8 (144482044541165) true = box36653_3_gram281_right := by decide +kernel

private def box36653_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram281_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_3_gram282_run0 : Option (Grid 11) := box36653_3_gram282_run0Rows.map Grid.ofRows
private theorem box36653_3_gram282_run0_eq : (box36653_3_gram281_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_3_gram282_run0 := by decide +kernel

private theorem box36653_3_gram282_run : box36653_3_gram281_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_3_gram282_run0 :=
  box36653_3_gram282_run0_eq

private def box36653_3_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram282_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram282_left : Option (Grid 11) := box36653_3_gram282_leftRows.map Grid.ofRows
private theorem box36653_3_gram282_left_eq : splitChild? row36653Orientation.signs box36653_3_gram282_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram282_left := by decide +kernel

private def box36653_3_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram282_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram282_right : Option (Grid 11) := box36653_3_gram282_rightRows.map Grid.ofRows
private theorem box36653_3_gram282_right_eq : splitChild? row36653Orientation.signs box36653_3_gram282_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram282_right := by decide +kernel

private def box36653_3_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram282_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram283_run0 : Option (Grid 11) := box36653_3_gram283_run0Rows.map Grid.ofRows
private theorem box36653_3_gram283_run0_eq : (box36653_3_gram282_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram283_run0 := by decide +kernel

private theorem box36653_3_gram283_run : box36653_3_gram282_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram283_run0 :=
  box36653_3_gram283_run0_eq

private def box36653_3_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram283_run0 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram283_left : Option (Grid 11) := box36653_3_gram283_leftRows.map Grid.ofRows
private theorem box36653_3_gram283_left_eq : splitChild? row36653Orientation.signs box36653_3_gram283_run0 0 0 0 5 (118754469714581) false = box36653_3_gram283_left := by decide +kernel

private def box36653_3_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram283_run0 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram283_right : Option (Grid 11) := box36653_3_gram283_rightRows.map Grid.ofRows
private theorem box36653_3_gram283_right_eq : splitChild? row36653Orientation.signs box36653_3_gram283_run0 0 0 0 5 (118754469714581) true = box36653_3_gram283_right := by decide +kernel

private theorem box36653_3_gram284_run : box36653_3_gram283_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram283_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram283_left

private def box36653_3_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram283_left 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram284_left : Option (Grid 11) := box36653_3_gram284_leftRows.map Grid.ofRows
private theorem box36653_3_gram284_left_eq : splitChild? row36653Orientation.signs box36653_3_gram283_left 0 0 0 8 (118754469714581) false = box36653_3_gram284_left := by decide +kernel

private def box36653_3_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram283_left 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram284_right : Option (Grid 11) := box36653_3_gram284_rightRows.map Grid.ofRows
private theorem box36653_3_gram284_right_eq : splitChild? row36653Orientation.signs box36653_3_gram283_left 0 0 0 8 (118754469714581) true = box36653_3_gram284_right := by decide +kernel

private def box36653_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram284_left.bind (run row36653Orientation.signs 8 0x853053a8a38443804051548053805310408131808150))).map Grid.toRows)
private def box36653_3_gram285_run0 : Option (Grid 11) := box36653_3_gram285_run0Rows.map Grid.ofRows
private theorem box36653_3_gram285_run0_eq : (box36653_3_gram284_left.bind (run row36653Orientation.signs 8 0x853053a8a38443804051548053805310408131808150)) = box36653_3_gram285_run0 := by decide +kernel

private def box36653_3_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram285_run0.bind (run row36653Orientation.signs 3 0x853053a8a384))).map Grid.toRows)
private def box36653_3_gram285_run8 : Option (Grid 11) := box36653_3_gram285_run8Rows.map Grid.ofRows
private theorem box36653_3_gram285_run8_eq : (box36653_3_gram285_run0.bind (run row36653Orientation.signs 3 0x853053a8a384)) = box36653_3_gram285_run8 := by decide +kernel

private theorem box36653_3_gram285_run : box36653_3_gram284_left.bind (run row36653Orientation.signs 11 0x853053a8a38443804051548053805310408131808150) = box36653_3_gram285_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a38443804051548053805310408131808150 box36653_3_gram285_run0_eq (box36653_3_gram285_run8_eq)

def box36653_3_gram285 : Tree 11 := .close 11 0x853053a8a38443804051548053805310408131808150
private theorem box36653_3_gram285_checked : box36653_3_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram284_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram285_run (by decide +kernel)

private def box36653_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram284_right.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a38450834081538043808150215050834051538053a8a384508353804380531040833180))).map Grid.toRows)
private def box36653_3_gram286_run0 : Option (Grid 11) := box36653_3_gram286_run0Rows.map Grid.ofRows
private theorem box36653_3_gram286_run0_eq : (box36653_3_gram284_right.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a38450834081538043808150215050834051538053a8a384508353804380531040833180)) = box36653_3_gram286_run0 := by decide +kernel

private def box36653_3_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram286_run0.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a384508340815380438081502150508340515380))).map Grid.toRows)
private def box36653_3_gram286_run8 : Option (Grid 11) := box36653_3_gram286_run8Rows.map Grid.ofRows
private theorem box36653_3_gram286_run8_eq : (box36653_3_gram286_run0.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a384508340815380438081502150508340515380)) = box36653_3_gram286_run8 := by decide +kernel

private def box36653_3_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram286_run8.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a3845083))).map Grid.toRows)
private def box36653_3_gram286_run16 : Option (Grid 11) := box36653_3_gram286_run16Rows.map Grid.ofRows
private theorem box36653_3_gram286_run16_eq : (box36653_3_gram286_run8.bind (run row36653Orientation.signs 8 0x63a5a685a385a384a64365825380438082508530821053a8a3845083)) = box36653_3_gram286_run16 := by decide +kernel

private def box36653_3_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram286_run16.bind (run row36653Orientation.signs 6 0x63a5a685a385a384a6436582))).map Grid.toRows)
private def box36653_3_gram286_run24 : Option (Grid 11) := box36653_3_gram286_run24Rows.map Grid.ofRows
private theorem box36653_3_gram286_run24_eq : (box36653_3_gram286_run16.bind (run row36653Orientation.signs 6 0x63a5a685a385a384a6436582)) = box36653_3_gram286_run24 := by decide +kernel

private theorem box36653_3_gram286_run : box36653_3_gram284_right.bind (run row36653Orientation.signs 30 0x63a5a685a385a384a64365825380438082508530821053a8a38450834081538043808150215050834051538053a8a384508353804380531040833180) = box36653_3_gram286_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x63a5a685a385a384a64365825380438082508530821053a8a38450834081538043808150215050834051538053a8a384508353804380531040833180 box36653_3_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x63a5a685a385a384a64365825380438082508530821053a8a384508340815380438081502150508340515380 box36653_3_gram286_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x63a5a685a385a384a64365825380438082508530821053a8a3845083 box36653_3_gram286_run16_eq (box36653_3_gram286_run24_eq)))

def box36653_3_gram286 : Tree 11 := .close 30 0x63a5a685a385a384a64365825380438082508530821053a8a38450834081538043808150215050834051538053a8a384508353804380531040833180
private theorem box36653_3_gram286_checked : box36653_3_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram284_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram286_run (by decide +kernel)

def box36653_3_gram284 : Tree 11 := .split 0 0x0 0 8 (118754469714581) box36653_3_gram285 box36653_3_gram286
private theorem box36653_3_gram284_checked : box36653_3_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram283_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram284_run box36653_3_gram284_left_eq box36653_3_gram284_right_eq box36653_3_gram285_checked box36653_3_gram286_checked

private def box36653_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram283_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_3_gram287_run0 : Option (Grid 11) := box36653_3_gram287_run0Rows.map Grid.ofRows
private theorem box36653_3_gram287_run0_eq : (box36653_3_gram283_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_3_gram287_run0 := by decide +kernel

private theorem box36653_3_gram287_run : box36653_3_gram283_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_3_gram287_run0 :=
  box36653_3_gram287_run0_eq

private def box36653_3_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram287_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram287_left : Option (Grid 11) := box36653_3_gram287_leftRows.map Grid.ofRows
private theorem box36653_3_gram287_left_eq : splitChild? row36653Orientation.signs box36653_3_gram287_run0 0 0 0 8 (118754469714581) false = box36653_3_gram287_left := by decide +kernel

private def box36653_3_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram287_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram287_right : Option (Grid 11) := box36653_3_gram287_rightRows.map Grid.ofRows
private theorem box36653_3_gram287_right_eq : splitChild? row36653Orientation.signs box36653_3_gram287_run0 0 0 0 8 (118754469714581) true = box36653_3_gram287_right := by decide +kernel

private def box36653_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram287_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180))).map Grid.toRows)
private def box36653_3_gram288_run0 : Option (Grid 11) := box36653_3_gram288_run0Rows.map Grid.ofRows
private theorem box36653_3_gram288_run0_eq : (box36653_3_gram287_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180)) = box36653_3_gram288_run0 := by decide +kernel

private theorem box36653_3_gram288_run : box36653_3_gram287_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180) = box36653_3_gram288_run0 :=
  box36653_3_gram288_run0_eq

private def box36653_3_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram288_run0 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram288_left : Option (Grid 11) := box36653_3_gram288_leftRows.map Grid.ofRows
private theorem box36653_3_gram288_left_eq : splitChild? row36653Orientation.signs box36653_3_gram288_run0 0 0 5 8 (-67299320061416) false = box36653_3_gram288_left := by decide +kernel

private def box36653_3_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram288_run0 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram288_right : Option (Grid 11) := box36653_3_gram288_rightRows.map Grid.ofRows
private theorem box36653_3_gram288_right_eq : splitChild? row36653Orientation.signs box36653_3_gram288_run0 0 0 5 8 (-67299320061416) true = box36653_3_gram288_right := by decide +kernel

private def box36653_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram288_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250))).map Grid.toRows)
private def box36653_3_gram289_run0 : Option (Grid 11) := box36653_3_gram289_run0Rows.map Grid.ofRows
private theorem box36653_3_gram289_run0_eq : (box36653_3_gram288_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250)) = box36653_3_gram289_run0 := by decide +kernel

private theorem box36653_3_gram289_run : box36653_3_gram288_left.bind (run row36653Orientation.signs 6 0xa083a340a085a052a2858250) = box36653_3_gram289_run0 :=
  box36653_3_gram289_run0_eq

def box36653_3_gram289 : Tree 11 := .close 6 0xa083a340a085a052a2858250
private theorem box36653_3_gram289_checked : box36653_3_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram288_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram289_run (by decide +kernel)

private def box36653_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram288_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_3_gram290_run0 : Option (Grid 11) := box36653_3_gram290_run0Rows.map Grid.ofRows
private theorem box36653_3_gram290_run0_eq : (box36653_3_gram288_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_3_gram290_run0 := by decide +kernel

private theorem box36653_3_gram290_run : box36653_3_gram288_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_3_gram290_run0 :=
  box36653_3_gram290_run0_eq

def box36653_3_gram290 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_3_gram290_checked : box36653_3_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram290_run (by decide +kernel)

def box36653_3_gram288 : Tree 11 := .split 5 0xa0835310a38443803180 5 8 (-67299320061416) box36653_3_gram289 box36653_3_gram290
private theorem box36653_3_gram288_checked : box36653_3_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram288_run box36653_3_gram288_left_eq box36653_3_gram288_right_eq box36653_3_gram289_checked box36653_3_gram290_checked

private def box36653_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram287_right.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180))).map Grid.toRows)
private def box36653_3_gram291_run0 : Option (Grid 11) := box36653_3_gram291_run0Rows.map Grid.ofRows
private theorem box36653_3_gram291_run0_eq : (box36653_3_gram287_right.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180)) = box36653_3_gram291_run0 := by decide +kernel

private theorem box36653_3_gram291_run : box36653_3_gram287_right.bind (run row36653Orientation.signs 6 0xa083a3844380531040833180) = box36653_3_gram291_run0 :=
  box36653_3_gram291_run0_eq

private def box36653_3_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram291_run0 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram291_left : Option (Grid 11) := box36653_3_gram291_leftRows.map Grid.ofRows
private theorem box36653_3_gram291_left_eq : splitChild? row36653Orientation.signs box36653_3_gram291_run0 0 0 5 8 (-67299320061416) false = box36653_3_gram291_left := by decide +kernel

private def box36653_3_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram291_run0 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram291_right : Option (Grid 11) := box36653_3_gram291_rightRows.map Grid.ofRows
private theorem box36653_3_gram291_right_eq : splitChild? row36653Orientation.signs box36653_3_gram291_run0 0 0 5 8 (-67299320061416) true = box36653_3_gram291_right := by decide +kernel

private def box36653_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram291_left.bind (run row36653Orientation.signs 3 0x53a8a2858250))).map Grid.toRows)
private def box36653_3_gram292_run0 : Option (Grid 11) := box36653_3_gram292_run0Rows.map Grid.ofRows
private theorem box36653_3_gram292_run0_eq : (box36653_3_gram291_left.bind (run row36653Orientation.signs 3 0x53a8a2858250)) = box36653_3_gram292_run0 := by decide +kernel

private theorem box36653_3_gram292_run : box36653_3_gram291_left.bind (run row36653Orientation.signs 3 0x53a8a2858250) = box36653_3_gram292_run0 :=
  box36653_3_gram292_run0_eq

private def box36653_3_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram292_run0 0 0 0 5 (131618257127873) false).map Grid.toRows)
private def box36653_3_gram292_left : Option (Grid 11) := box36653_3_gram292_leftRows.map Grid.ofRows
private theorem box36653_3_gram292_left_eq : splitChild? row36653Orientation.signs box36653_3_gram292_run0 0 0 0 5 (131618257127873) false = box36653_3_gram292_left := by decide +kernel

private def box36653_3_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram292_run0 0 0 0 5 (131618257127873) true).map Grid.toRows)
private def box36653_3_gram292_right : Option (Grid 11) := box36653_3_gram292_rightRows.map Grid.ofRows
private theorem box36653_3_gram292_right_eq : splitChild? row36653Orientation.signs box36653_3_gram292_run0 0 0 0 5 (131618257127873) true = box36653_3_gram292_right := by decide +kernel

private def box36653_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram292_left.bind (run row36653Orientation.signs 4 0x8053538053405410))).map Grid.toRows)
private def box36653_3_gram293_run0 : Option (Grid 11) := box36653_3_gram293_run0Rows.map Grid.ofRows
private theorem box36653_3_gram293_run0_eq : (box36653_3_gram292_left.bind (run row36653Orientation.signs 4 0x8053538053405410)) = box36653_3_gram293_run0 := by decide +kernel

private theorem box36653_3_gram293_run : box36653_3_gram292_left.bind (run row36653Orientation.signs 4 0x8053538053405410) = box36653_3_gram293_run0 :=
  box36653_3_gram293_run0_eq

def box36653_3_gram293 : Tree 11 := .close 4 0x8053538053405410
private theorem box36653_3_gram293_checked : box36653_3_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram292_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram293_run (by decide +kernel)

private def box36653_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram292_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a054a05240515431318081505410))).map Grid.toRows)
private def box36653_3_gram294_run0 : Option (Grid 11) := box36653_3_gram294_run0Rows.map Grid.ofRows
private theorem box36653_3_gram294_run0_eq : (box36653_3_gram292_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a054a05240515431318081505410)) = box36653_3_gram294_run0 := by decide +kernel

private def box36653_3_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram294_run0.bind (run row36653Orientation.signs 3 0x83a0a380a340))).map Grid.toRows)
private def box36653_3_gram294_run8 : Option (Grid 11) := box36653_3_gram294_run8Rows.map Grid.ofRows
private theorem box36653_3_gram294_run8_eq : (box36653_3_gram294_run0.bind (run row36653Orientation.signs 3 0x83a0a380a340)) = box36653_3_gram294_run8 := by decide +kernel

private theorem box36653_3_gram294_run : box36653_3_gram292_right.bind (run row36653Orientation.signs 11 0x83a0a380a340a085a054a05240515431318081505410) = box36653_3_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x83a0a380a340a085a054a05240515431318081505410 box36653_3_gram294_run0_eq (box36653_3_gram294_run8_eq)

def box36653_3_gram294 : Tree 11 := .close 11 0x83a0a380a340a085a054a05240515431318081505410
private theorem box36653_3_gram294_checked : box36653_3_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram292_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram294_run (by decide +kernel)

def box36653_3_gram292 : Tree 11 := .split 3 0x53a8a2858250 0 5 (131618257127873) box36653_3_gram293 box36653_3_gram294
private theorem box36653_3_gram292_checked : box36653_3_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram291_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram292_run box36653_3_gram292_left_eq box36653_3_gram292_right_eq box36653_3_gram293_checked box36653_3_gram294_checked

private def box36653_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram291_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_3_gram295_run0 : Option (Grid 11) := box36653_3_gram295_run0Rows.map Grid.ofRows
private theorem box36653_3_gram295_run0_eq : (box36653_3_gram291_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_3_gram295_run0 := by decide +kernel

private theorem box36653_3_gram295_run : box36653_3_gram291_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_3_gram295_run0 :=
  box36653_3_gram295_run0_eq

def box36653_3_gram295 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_3_gram295_checked : box36653_3_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram291_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram295_run (by decide +kernel)

def box36653_3_gram291 : Tree 11 := .split 6 0xa083a3844380531040833180 5 8 (-67299320061416) box36653_3_gram292 box36653_3_gram295
private theorem box36653_3_gram291_checked : box36653_3_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram291_run box36653_3_gram291_left_eq box36653_3_gram291_right_eq box36653_3_gram292_checked box36653_3_gram295_checked

def box36653_3_gram287 : Tree 11 := .split 1 0x4051 0 8 (118754469714581) box36653_3_gram288 box36653_3_gram291
private theorem box36653_3_gram287_checked : box36653_3_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram283_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram287_run box36653_3_gram287_left_eq box36653_3_gram287_right_eq box36653_3_gram288_checked box36653_3_gram291_checked

def box36653_3_gram283 : Tree 11 := .split 1 0x53a8 0 5 (118754469714581) box36653_3_gram284 box36653_3_gram287
private theorem box36653_3_gram283_checked : box36653_3_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram283_run box36653_3_gram283_left_eq box36653_3_gram283_right_eq box36653_3_gram284_checked box36653_3_gram287_checked

private def box36653_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram282_right.bind (run row36653Orientation.signs 1 0x54a8))).map Grid.toRows)
private def box36653_3_gram296_run0 : Option (Grid 11) := box36653_3_gram296_run0Rows.map Grid.ofRows
private theorem box36653_3_gram296_run0_eq : (box36653_3_gram282_right.bind (run row36653Orientation.signs 1 0x54a8)) = box36653_3_gram296_run0 := by decide +kernel

private theorem box36653_3_gram296_run : box36653_3_gram282_right.bind (run row36653Orientation.signs 1 0x54a8) = box36653_3_gram296_run0 :=
  box36653_3_gram296_run0_eq

private def box36653_3_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram296_run0 0 0 5 8 (-15844170408248) false).map Grid.toRows)
private def box36653_3_gram296_left : Option (Grid 11) := box36653_3_gram296_leftRows.map Grid.ofRows
private theorem box36653_3_gram296_left_eq : splitChild? row36653Orientation.signs box36653_3_gram296_run0 0 0 5 8 (-15844170408248) false = box36653_3_gram296_left := by decide +kernel

private def box36653_3_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram296_run0 0 0 5 8 (-15844170408248) true).map Grid.toRows)
private def box36653_3_gram296_right : Option (Grid 11) := box36653_3_gram296_rightRows.map Grid.ofRows
private theorem box36653_3_gram296_right_eq : splitChild? row36653Orientation.signs box36653_3_gram296_run0 0 0 5 8 (-15844170408248) true = box36653_3_gram296_right := by decide +kernel

private theorem box36653_3_gram297_run : box36653_3_gram296_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram296_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram296_left

private def box36653_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram296_left 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram297_left : Option (Grid 11) := box36653_3_gram297_leftRows.map Grid.ofRows
private theorem box36653_3_gram297_left_eq : splitChild? row36653Orientation.signs box36653_3_gram296_left 0 0 0 5 (118754469714581) false = box36653_3_gram297_left := by decide +kernel

private def box36653_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram296_left 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram297_right : Option (Grid 11) := box36653_3_gram297_rightRows.map Grid.ofRows
private theorem box36653_3_gram297_right_eq : splitChild? row36653Orientation.signs box36653_3_gram296_left 0 0 0 5 (118754469714581) true = box36653_3_gram297_right := by decide +kernel

private def box36653_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram297_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150))).map Grid.toRows)
private def box36653_3_gram298_run0 : Option (Grid 11) := box36653_3_gram298_run0Rows.map Grid.ofRows
private theorem box36653_3_gram298_run0_eq : (box36653_3_gram297_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150)) = box36653_3_gram298_run0 := by decide +kernel

private theorem box36653_3_gram298_run : box36653_3_gram297_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150) = box36653_3_gram298_run0 :=
  box36653_3_gram298_run0_eq

def box36653_3_gram298 : Tree 11 := .close 7 0x853053a8a3855380531031848150
private theorem box36653_3_gram298_checked : box36653_3_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram298_run (by decide +kernel)

private def box36653_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram297_right.bind (run row36653Orientation.signs 8 0x8053538053404051534154a053a8a083a340a083a384a0524380a28540518250))).map Grid.toRows)
private def box36653_3_gram299_run0 : Option (Grid 11) := box36653_3_gram299_run0Rows.map Grid.ofRows
private theorem box36653_3_gram299_run0_eq : (box36653_3_gram297_right.bind (run row36653Orientation.signs 8 0x8053538053404051534154a053a8a083a340a083a384a0524380a28540518250)) = box36653_3_gram299_run0 := by decide +kernel

private def box36653_3_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram299_run0.bind (run row36653Orientation.signs 8 0x8053538053404051534154a053a8a083))).map Grid.toRows)
private def box36653_3_gram299_run8 : Option (Grid 11) := box36653_3_gram299_run8Rows.map Grid.ofRows
private theorem box36653_3_gram299_run8_eq : (box36653_3_gram299_run0.bind (run row36653Orientation.signs 8 0x8053538053404051534154a053a8a083)) = box36653_3_gram299_run8 := by decide +kernel

private theorem box36653_3_gram299_run : box36653_3_gram297_right.bind (run row36653Orientation.signs 16 0x8053538053404051534154a053a8a083a340a083a384a0524380a28540518250) = box36653_3_gram299_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8053538053404051534154a053a8a083a340a083a384a0524380a28540518250 box36653_3_gram299_run0_eq (box36653_3_gram299_run8_eq)

def box36653_3_gram299 : Tree 11 := .close 16 0x8053538053404051534154a053a8a083a340a083a384a0524380a28540518250
private theorem box36653_3_gram299_checked : box36653_3_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram299_run (by decide +kernel)

def box36653_3_gram297 : Tree 11 := .split 0 0x0 0 5 (118754469714581) box36653_3_gram298 box36653_3_gram299
private theorem box36653_3_gram297_checked : box36653_3_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram297_run box36653_3_gram297_left_eq box36653_3_gram297_right_eq box36653_3_gram298_checked box36653_3_gram299_checked

private def box36653_3_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram296_right.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a0524051534143808150814054a853a8a285405154808250))).map Grid.toRows)
private def box36653_3_gram300_run0 : Option (Grid 11) := box36653_3_gram300_run0Rows.map Grid.ofRows
private theorem box36653_3_gram300_run0_eq : (box36653_3_gram296_right.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a0524051534143808150814054a853a8a285405154808250)) = box36653_3_gram300_run0 := by decide +kernel

private def box36653_3_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram300_run0.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a052405153414380))).map Grid.toRows)
private def box36653_3_gram300_run8 : Option (Grid 11) := box36653_3_gram300_run8Rows.map Grid.ofRows
private theorem box36653_3_gram300_run8_eq : (box36653_3_gram300_run0.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a052405153414380)) = box36653_3_gram300_run8 := by decide +kernel

private def box36653_3_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram300_run8.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a1))).map Grid.toRows)
private def box36653_3_gram300_run16 : Option (Grid 11) := box36653_3_gram300_run16Rows.map Grid.ofRows
private theorem box36653_3_gram300_run16_eq : (box36653_3_gram300_run8.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a1)) = box36653_3_gram300_run16 := by decide +kernel

private def box36653_3_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram300_run16.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251))).map Grid.toRows)
private def box36653_3_gram300_run24 : Option (Grid 11) := box36653_3_gram300_run24Rows.map Grid.ofRows
private theorem box36653_3_gram300_run24_eq : (box36653_3_gram300_run16.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251)) = box36653_3_gram300_run24 := by decide +kernel

private def box36653_3_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram300_run24.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a480))).map Grid.toRows)
private def box36653_3_gram300_run32 : Option (Grid 11) := box36653_3_gram300_run32Rows.map Grid.ofRows
private theorem box36653_3_gram300_run32_eq : (box36653_3_gram300_run24.bind (run row36653Orientation.signs 8 0x65323240438553a4658442636453425354a1405154a0a480)) = box36653_3_gram300_run32 := by decide +kernel

private def box36653_3_gram300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram300_run32.bind (run row36653Orientation.signs 4 0x65323240438553a4))).map Grid.toRows)
private def box36653_3_gram300_run40 : Option (Grid 11) := box36653_3_gram300_run40Rows.map Grid.ofRows
private theorem box36653_3_gram300_run40_eq : (box36653_3_gram300_run32.bind (run row36653Orientation.signs 4 0x65323240438553a4)) = box36653_3_gram300_run40 := by decide +kernel

private theorem box36653_3_gram300_run : box36653_3_gram296_right.bind (run row36653Orientation.signs 44 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a0524051534143808150814054a853a8a285405154808250) = box36653_3_gram300_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a0524051534143808150814054a853a8a285405154808250 box36653_3_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a052405153414380 box36653_3_gram300_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a1 box36653_3_gram300_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251 box36653_3_gram300_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x65323240438553a4658442636453425354a1405154a0a480 box36653_3_gram300_run32_eq (box36653_3_gram300_run40_eq)))))

def box36653_3_gram300 : Tree 11 := .close 44 0x65323240438553a4658442636453425354a1405154a0a4804380425032406520a083425360434251405154a03260a3404385a083604354a15380a340a185a384a0524051534143808150814054a853a8a285405154808250
private theorem box36653_3_gram300_checked : box36653_3_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram296_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram300_run (by decide +kernel)

def box36653_3_gram296 : Tree 11 := .split 1 0x54a8 5 8 (-15844170408248) box36653_3_gram297 box36653_3_gram300
private theorem box36653_3_gram296_checked : box36653_3_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram296_run box36653_3_gram296_left_eq box36653_3_gram296_right_eq box36653_3_gram297_checked box36653_3_gram300_checked

def box36653_3_gram282 : Tree 11 := .split 1 0x3180 5 8 (-41571745234832) box36653_3_gram283 box36653_3_gram296
private theorem box36653_3_gram282_checked : box36653_3_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram282_run box36653_3_gram282_left_eq box36653_3_gram282_right_eq box36653_3_gram283_checked box36653_3_gram296_checked

private def box36653_3_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram281_right.bind (run row36653Orientation.signs 5 0x40835320326060838130))).map Grid.toRows)
private def box36653_3_gram301_run0 : Option (Grid 11) := box36653_3_gram301_run0Rows.map Grid.ofRows
private theorem box36653_3_gram301_run0_eq : (box36653_3_gram281_right.bind (run row36653Orientation.signs 5 0x40835320326060838130)) = box36653_3_gram301_run0 := by decide +kernel

private theorem box36653_3_gram301_run : box36653_3_gram281_right.bind (run row36653Orientation.signs 5 0x40835320326060838130) = box36653_3_gram301_run0 :=
  box36653_3_gram301_run0_eq

private def box36653_3_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram301_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram301_left : Option (Grid 11) := box36653_3_gram301_leftRows.map Grid.ofRows
private theorem box36653_3_gram301_left_eq : splitChild? row36653Orientation.signs box36653_3_gram301_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram301_left := by decide +kernel

private def box36653_3_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram301_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram301_right : Option (Grid 11) := box36653_3_gram301_rightRows.map Grid.ofRows
private theorem box36653_3_gram301_right_eq : splitChild? row36653Orientation.signs box36653_3_gram301_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram301_right := by decide +kernel

private theorem box36653_3_gram302_run : box36653_3_gram301_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram301_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram301_left

private def box36653_3_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram301_left 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram302_left : Option (Grid 11) := box36653_3_gram302_leftRows.map Grid.ofRows
private theorem box36653_3_gram302_left_eq : splitChild? row36653Orientation.signs box36653_3_gram301_left 0 0 0 8 (170209619367749) false = box36653_3_gram302_left := by decide +kernel

private def box36653_3_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram301_left 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram302_right : Option (Grid 11) := box36653_3_gram302_rightRows.map Grid.ofRows
private theorem box36653_3_gram302_right_eq : splitChild? row36653Orientation.signs box36653_3_gram301_left 0 0 0 8 (170209619367749) true = box36653_3_gram302_right := by decide +kernel

private def box36653_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram302_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180))).map Grid.toRows)
private def box36653_3_gram303_run0 : Option (Grid 11) := box36653_3_gram303_run0Rows.map Grid.ofRows
private theorem box36653_3_gram303_run0_eq : (box36653_3_gram302_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180)) = box36653_3_gram303_run0 := by decide +kernel

private theorem box36653_3_gram303_run : box36653_3_gram302_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180) = box36653_3_gram303_run0 :=
  box36653_3_gram303_run0_eq

private def box36653_3_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram303_run0 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram303_left : Option (Grid 11) := box36653_3_gram303_leftRows.map Grid.ofRows
private theorem box36653_3_gram303_left_eq : splitChild? row36653Orientation.signs box36653_3_gram303_run0 0 0 0 5 (118754469714581) false = box36653_3_gram303_left := by decide +kernel

private def box36653_3_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram303_run0 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram303_right : Option (Grid 11) := box36653_3_gram303_rightRows.map Grid.ofRows
private theorem box36653_3_gram303_right_eq : splitChild? row36653Orientation.signs box36653_3_gram303_run0 0 0 0 5 (118754469714581) true = box36653_3_gram303_right := by decide +kernel

private def box36653_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram303_left.bind (run row36653Orientation.signs 5 0x83508530508353805310))).map Grid.toRows)
private def box36653_3_gram304_run0 : Option (Grid 11) := box36653_3_gram304_run0Rows.map Grid.ofRows
private theorem box36653_3_gram304_run0_eq : (box36653_3_gram303_left.bind (run row36653Orientation.signs 5 0x83508530508353805310)) = box36653_3_gram304_run0 := by decide +kernel

private theorem box36653_3_gram304_run : box36653_3_gram303_left.bind (run row36653Orientation.signs 5 0x83508530508353805310) = box36653_3_gram304_run0 :=
  box36653_3_gram304_run0_eq

def box36653_3_gram304 : Tree 11 := .close 5 0x83508530508353805310
private theorem box36653_3_gram304_checked : box36653_3_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram304_run (by decide +kernel)

private def box36653_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram303_right.bind (run row36653Orientation.signs 8 0x205332603250532060523251315053a8a35465434380534054104051))).map Grid.toRows)
private def box36653_3_gram305_run0 : Option (Grid 11) := box36653_3_gram305_run0Rows.map Grid.ofRows
private theorem box36653_3_gram305_run0_eq : (box36653_3_gram303_right.bind (run row36653Orientation.signs 8 0x205332603250532060523251315053a8a35465434380534054104051)) = box36653_3_gram305_run0 := by decide +kernel

private def box36653_3_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram305_run0.bind (run row36653Orientation.signs 6 0x205332603250532060523251))).map Grid.toRows)
private def box36653_3_gram305_run8 : Option (Grid 11) := box36653_3_gram305_run8Rows.map Grid.ofRows
private theorem box36653_3_gram305_run8_eq : (box36653_3_gram305_run0.bind (run row36653Orientation.signs 6 0x205332603250532060523251)) = box36653_3_gram305_run8 := by decide +kernel

private theorem box36653_3_gram305_run : box36653_3_gram303_right.bind (run row36653Orientation.signs 14 0x205332603250532060523251315053a8a35465434380534054104051) = box36653_3_gram305_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x205332603250532060523251315053a8a35465434380534054104051 box36653_3_gram305_run0_eq (box36653_3_gram305_run8_eq)

def box36653_3_gram305 : Tree 11 := .close 14 0x205332603250532060523251315053a8a35465434380534054104051
private theorem box36653_3_gram305_checked : box36653_3_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram303_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram305_run (by decide +kernel)

def box36653_3_gram303 : Tree 11 := .split 5 0x53a8a384408343803180 0 5 (118754469714581) box36653_3_gram304 box36653_3_gram305
private theorem box36653_3_gram303_checked : box36653_3_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram302_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram303_run box36653_3_gram303_left_eq box36653_3_gram303_right_eq box36653_3_gram304_checked box36653_3_gram305_checked

private def box36653_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram302_right.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a384438054105310a285608340834380318081308210))).map Grid.toRows)
private def box36653_3_gram306_run0 : Option (Grid 11) := box36653_3_gram306_run0Rows.map Grid.ofRows
private theorem box36653_3_gram306_run0_eq : (box36653_3_gram302_right.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a384438054105310a285608340834380318081308210)) = box36653_3_gram306_run0 := by decide +kernel

private def box36653_3_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram306_run0.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a38443805410))).map Grid.toRows)
private def box36653_3_gram306_run8 : Option (Grid 11) := box36653_3_gram306_run8Rows.map Grid.ofRows
private theorem box36653_3_gram306_run8_eq : (box36653_3_gram306_run0.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a38443805410)) = box36653_3_gram306_run8 := by decide +kernel

private def box36653_3_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram306_run8.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a8))).map Grid.toRows)
private def box36653_3_gram306_run16 : Option (Grid 11) := box36653_3_gram306_run16Rows.map Grid.ofRows
private theorem box36653_3_gram306_run16_eq : (box36653_3_gram306_run8.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a8)) = box36653_3_gram306_run16 := by decide +kernel

private def box36653_3_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram306_run16.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184))).map Grid.toRows)
private def box36653_3_gram306_run24 : Option (Grid 11) := box36653_3_gram306_run24Rows.map Grid.ofRows
private theorem box36653_3_gram306_run24_eq : (box36653_3_gram306_run16.bind (run row36653Orientation.signs 8 0x643131606120438521536143605254313260316065305320612053a832a86184)) = box36653_3_gram306_run24 := by decide +kernel

private def box36653_3_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram306_run24.bind (run row36653Orientation.signs 8 0x64313160612043852153614360525431))).map Grid.toRows)
private def box36653_3_gram306_run32 : Option (Grid 11) := box36653_3_gram306_run32Rows.map Grid.ofRows
private theorem box36653_3_gram306_run32_eq : (box36653_3_gram306_run24.bind (run row36653Orientation.signs 8 0x64313160612043852153614360525431)) = box36653_3_gram306_run32 := by decide +kernel

private theorem box36653_3_gram306_run : box36653_3_gram302_right.bind (run row36653Orientation.signs 40 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a384438054105310a285608340834380318081308210) = box36653_3_gram306_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a384438054105310a285608340834380318081308210 box36653_3_gram306_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a38443805410 box36653_3_gram306_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a8 box36653_3_gram306_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x643131606120438521536143605254313260316065305320612053a832a86184 box36653_3_gram306_run24_eq (box36653_3_gram306_run32_eq))))

def box36653_3_gram306 : Tree 11 := .close 40 0x643131606120438521536143605254313260316065305320612053a832a86184a35464536052543131506530532053a832a8a3546543543153a8a384438054105310a285608340834380318081308210
private theorem box36653_3_gram306_checked : box36653_3_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram302_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram306_run (by decide +kernel)

def box36653_3_gram302 : Tree 11 := .split 0 0x0 0 8 (170209619367749) box36653_3_gram303 box36653_3_gram306
private theorem box36653_3_gram302_checked : box36653_3_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram301_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram302_run box36653_3_gram302_left_eq box36653_3_gram302_right_eq box36653_3_gram303_checked box36653_3_gram306_checked

private def box36653_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram301_right.bind (run row36653Orientation.signs 8 0x4385534054104385a384408353404385534054104083438040834380a052405154a853a8a285))).map Grid.toRows)
private def box36653_3_gram307_run0 : Option (Grid 11) := box36653_3_gram307_run0Rows.map Grid.ofRows
private theorem box36653_3_gram307_run0_eq : (box36653_3_gram301_right.bind (run row36653Orientation.signs 8 0x4385534054104385a384408353404385534054104083438040834380a052405154a853a8a285)) = box36653_3_gram307_run0 := by decide +kernel

private def box36653_3_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram307_run0.bind (run row36653Orientation.signs 8 0x4385534054104385a384408353404385534054104083))).map Grid.toRows)
private def box36653_3_gram307_run8 : Option (Grid 11) := box36653_3_gram307_run8Rows.map Grid.ofRows
private theorem box36653_3_gram307_run8_eq : (box36653_3_gram307_run0.bind (run row36653Orientation.signs 8 0x4385534054104385a384408353404385534054104083)) = box36653_3_gram307_run8 := by decide +kernel

private def box36653_3_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram307_run8.bind (run row36653Orientation.signs 3 0x438553405410))).map Grid.toRows)
private def box36653_3_gram307_run16 : Option (Grid 11) := box36653_3_gram307_run16Rows.map Grid.ofRows
private theorem box36653_3_gram307_run16_eq : (box36653_3_gram307_run8.bind (run row36653Orientation.signs 3 0x438553405410)) = box36653_3_gram307_run16 := by decide +kernel

private theorem box36653_3_gram307_run : box36653_3_gram301_right.bind (run row36653Orientation.signs 19 0x4385534054104385a384408353404385534054104083438040834380a052405154a853a8a285) = box36653_3_gram307_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4385534054104385a384408353404385534054104083438040834380a052405154a853a8a285 box36653_3_gram307_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4385534054104385a384408353404385534054104083 box36653_3_gram307_run8_eq (box36653_3_gram307_run16_eq))

private def box36653_3_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram307_run16 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram307_left : Option (Grid 11) := box36653_3_gram307_leftRows.map Grid.ofRows
private theorem box36653_3_gram307_left_eq : splitChild? row36653Orientation.signs box36653_3_gram307_run16 0 0 0 8 (170209619367749) false = box36653_3_gram307_left := by decide +kernel

private def box36653_3_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram307_run16 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram307_right : Option (Grid 11) := box36653_3_gram307_rightRows.map Grid.ofRows
private theorem box36653_3_gram307_right_eq : splitChild? row36653Orientation.signs box36653_3_gram307_run16 0 0 0 8 (170209619367749) true = box36653_3_gram307_right := by decide +kernel

private def box36653_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram307_left.bind (run row36653Orientation.signs 8 0x504154a0a054a08340515480a3405410a054a083408340515480))).map Grid.toRows)
private def box36653_3_gram308_run0 : Option (Grid 11) := box36653_3_gram308_run0Rows.map Grid.ofRows
private theorem box36653_3_gram308_run0_eq : (box36653_3_gram307_left.bind (run row36653Orientation.signs 8 0x504154a0a054a08340515480a3405410a054a083408340515480)) = box36653_3_gram308_run0 := by decide +kernel

private def box36653_3_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram308_run0.bind (run row36653Orientation.signs 5 0x504154a0a054a0834051))).map Grid.toRows)
private def box36653_3_gram308_run8 : Option (Grid 11) := box36653_3_gram308_run8Rows.map Grid.ofRows
private theorem box36653_3_gram308_run8_eq : (box36653_3_gram308_run0.bind (run row36653Orientation.signs 5 0x504154a0a054a0834051)) = box36653_3_gram308_run8 := by decide +kernel

private theorem box36653_3_gram308_run : box36653_3_gram307_left.bind (run row36653Orientation.signs 13 0x504154a0a054a08340515480a3405410a054a083408340515480) = box36653_3_gram308_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x504154a0a054a08340515480a3405410a054a083408340515480 box36653_3_gram308_run0_eq (box36653_3_gram308_run8_eq)

def box36653_3_gram308 : Tree 11 := .close 13 0x504154a0a054a08340515480a3405410a054a083408340515480
private theorem box36653_3_gram308_checked : box36653_3_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram307_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram308_run (by decide +kernel)

private def box36653_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram307_right.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483a0836083408365825380318081308210))).map Grid.toRows)
private def box36653_3_gram309_run0 : Option (Grid 11) := box36653_3_gram309_run0Rows.map Grid.ofRows
private theorem box36653_3_gram309_run0_eq : (box36653_3_gram307_right.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483a0836083408365825380318081308210)) = box36653_3_gram309_run0 := by decide +kernel

private def box36653_3_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram309_run0.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483))).map Grid.toRows)
private def box36653_3_gram309_run8 : Option (Grid 11) := box36653_3_gram309_run8Rows.map Grid.ofRows
private theorem box36653_3_gram309_run8_eq : (box36653_3_gram309_run0.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483)) = box36653_3_gram309_run8 := by decide +kernel

private def box36653_3_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram309_run8.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a3546143))).map Grid.toRows)
private def box36653_3_gram309_run16 : Option (Grid 11) := box36653_3_gram309_run16Rows.map Grid.ofRows
private theorem box36653_3_gram309_run16_eq : (box36653_3_gram309_run8.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a3546143)) = box36653_3_gram309_run16 := by decide +kernel

private def box36653_3_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram309_run16.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a04365826052653154315380))).map Grid.toRows)
private def box36653_3_gram309_run24 : Option (Grid 11) := box36653_3_gram309_run24Rows.map Grid.ofRows
private theorem box36653_3_gram309_run24_eq : (box36653_3_gram309_run16.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a05450835463426340636453a04365826052653154315380)) = box36653_3_gram309_run24 := by decide +kernel

private def box36653_3_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram309_run24.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a054508354634263))).map Grid.toRows)
private def box36653_3_gram309_run32 : Option (Grid 11) := box36653_3_gram309_run32Rows.map Grid.ofRows
private theorem box36653_3_gram309_run32_eq : (box36653_3_gram309_run24.bind (run row36653Orientation.signs 8 0x20a5a28585a45084a254a054508354634263)) = box36653_3_gram309_run32 := by decide +kernel

private def box36653_3_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram309_run32.bind (run row36653Orientation.signs 1 0x20a5))).map Grid.toRows)
private def box36653_3_gram309_run40 : Option (Grid 11) := box36653_3_gram309_run40Rows.map Grid.ofRows
private theorem box36653_3_gram309_run40_eq : (box36653_3_gram309_run32.bind (run row36653Orientation.signs 1 0x20a5)) = box36653_3_gram309_run40 := by decide +kernel

private theorem box36653_3_gram309_run : box36653_3_gram307_right.bind (run row36653Orientation.signs 41 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483a0836083408365825380318081308210) = box36653_3_gram309_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483a0836083408365825380318081308210 box36653_3_gram309_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483 box36653_3_gram309_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a3546143 box36653_3_gram309_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x20a5a28585a45084a254a05450835463426340636453a04365826052653154315380 box36653_3_gram309_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x20a5a28585a45084a254a054508354634263 box36653_3_gram309_run32_eq (box36653_3_gram309_run40_eq)))))

def box36653_3_gram309 : Tree 11 := .close 41 0x20a5a28585a45084a254a05450835463426340636453a043658260526531543153803160853082304385328553a4a354614343803260643061205410428661846483a0836083408365825380318081308210
private theorem box36653_3_gram309_checked : box36653_3_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram309_run (by decide +kernel)

def box36653_3_gram307 : Tree 11 := .split 19 0x4385534054104385a384408353404385534054104083438040834380a052405154a853a8a285 0 8 (170209619367749) box36653_3_gram308 box36653_3_gram309
private theorem box36653_3_gram307_checked : box36653_3_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram301_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram307_run box36653_3_gram307_left_eq box36653_3_gram307_right_eq box36653_3_gram308_checked box36653_3_gram309_checked

def box36653_3_gram301 : Tree 11 := .split 5 0x40835320326060838130 5 8 (-41571745234832) box36653_3_gram302 box36653_3_gram307
private theorem box36653_3_gram301_checked : box36653_3_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram301_run box36653_3_gram301_left_eq box36653_3_gram301_right_eq box36653_3_gram302_checked box36653_3_gram307_checked

def box36653_3_gram281 : Tree 11 := .split 1 0x2150 0 8 (144482044541165) box36653_3_gram282 box36653_3_gram301
theorem box36653_3_gram281_checked : box36653_3_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram280_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram281_run box36653_3_gram281_left_eq box36653_3_gram281_right_eq box36653_3_gram282_checked box36653_3_gram301_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
