module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_4_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram247_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram285_run0 : Option (Grid 11) := box36653_4_gram285_run0Rows.map Grid.ofRows
private theorem box36653_4_gram285_run0_eq : (box36653_4_gram247_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram285_run0 := by decide +kernel

private theorem box36653_4_gram285_run : box36653_4_gram247_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram285_run0 :=
  box36653_4_gram285_run0_eq

private def box36653_4_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram285_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram285_left : Option (Grid 11) := box36653_4_gram285_leftRows.map Grid.ofRows
private theorem box36653_4_gram285_left_eq : splitChild? row36653Orientation.signs box36653_4_gram285_run0 0 0 0 8 (145103347932143) false = box36653_4_gram285_left := by decide +kernel

private def box36653_4_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram285_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram285_right : Option (Grid 11) := box36653_4_gram285_rightRows.map Grid.ofRows
private theorem box36653_4_gram285_right_eq : splitChild? row36653Orientation.signs box36653_4_gram285_run0 0 0 0 8 (145103347932143) true = box36653_4_gram285_right := by decide +kernel

private theorem box36653_4_gram286_run : box36653_4_gram285_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram285_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram285_left

private def box36653_4_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram285_left 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram286_left : Option (Grid 11) := box36653_4_gram286_leftRows.map Grid.ofRows
private theorem box36653_4_gram286_left_eq : splitChild? row36653Orientation.signs box36653_4_gram285_left 0 0 5 8 (-145103347932144) false = box36653_4_gram286_left := by decide +kernel

private def box36653_4_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram285_left 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram286_right : Option (Grid 11) := box36653_4_gram286_rightRows.map Grid.ofRows
private theorem box36653_4_gram286_right_eq : splitChild? row36653Orientation.signs box36653_4_gram285_left 0 0 5 8 (-145103347932144) true = box36653_4_gram286_right := by decide +kernel

private def box36653_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram286_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_4_gram287_run0 : Option (Grid 11) := box36653_4_gram287_run0Rows.map Grid.ofRows
private theorem box36653_4_gram287_run0_eq : (box36653_4_gram286_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480)) = box36653_4_gram287_run0 := by decide +kernel

private def box36653_4_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram287_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643))).map Grid.toRows)
private def box36653_4_gram287_run8 : Option (Grid 11) := box36653_4_gram287_run8Rows.map Grid.ofRows
private theorem box36653_4_gram287_run8_eq : (box36653_4_gram287_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643)) = box36653_4_gram287_run8 := by decide +kernel

private def box36653_4_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram287_run8.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_4_gram287_run16 : Option (Grid 11) := box36653_4_gram287_run16Rows.map Grid.ofRows
private theorem box36653_4_gram287_run16_eq : (box36653_4_gram287_run8.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_4_gram287_run16 := by decide +kernel

private theorem box36653_4_gram287_run : box36653_4_gram286_left.bind (run row36653Orientation.signs 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480) = box36653_4_gram287_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480 box36653_4_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086506260526430652065a8a643 box36653_4_gram287_run8_eq (box36653_4_gram287_run16_eq))

def box36653_4_gram287 : Tree 11 := .close 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480
private theorem box36653_4_gram287_checked : box36653_4_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram287_run (by decide +kernel)

private theorem box36653_4_gram288_run : box36653_4_gram286_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram286_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram286_right

private def box36653_4_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram286_right 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram288_left : Option (Grid 11) := box36653_4_gram288_leftRows.map Grid.ofRows
private theorem box36653_4_gram288_left_eq : splitChild? row36653Orientation.signs box36653_4_gram286_right 0 0 0 5 (170735203596235) false = box36653_4_gram288_left := by decide +kernel

private def box36653_4_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram286_right 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram288_right : Option (Grid 11) := box36653_4_gram288_rightRows.map Grid.ofRows
private theorem box36653_4_gram288_right_eq : splitChild? row36653Orientation.signs box36653_4_gram286_right 0 0 0 5 (170735203596235) true = box36653_4_gram288_right := by decide +kernel

private def box36653_4_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram288_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram289_run0 : Option (Grid 11) := box36653_4_gram289_run0Rows.map Grid.ofRows
private theorem box36653_4_gram289_run0_eq : (box36653_4_gram288_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram289_run0 := by decide +kernel

private theorem box36653_4_gram289_run : box36653_4_gram288_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram289_run0 :=
  box36653_4_gram289_run0_eq

private def box36653_4_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram289_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram289_left : Option (Grid 11) := box36653_4_gram289_leftRows.map Grid.ofRows
private theorem box36653_4_gram289_left_eq : splitChild? row36653Orientation.signs box36653_4_gram289_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram289_left := by decide +kernel

private def box36653_4_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram289_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram289_right : Option (Grid 11) := box36653_4_gram289_rightRows.map Grid.ofRows
private theorem box36653_4_gram289_right_eq : splitChild? row36653Orientation.signs box36653_4_gram289_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram289_right := by decide +kernel

private def box36653_4_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram289_left.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a2856052405154804380652053208210321065a840856052658031808150))).map Grid.toRows)
private def box36653_4_gram290_run0 : Option (Grid 11) := box36653_4_gram290_run0Rows.map Grid.ofRows
private theorem box36653_4_gram290_run0_eq : (box36653_4_gram289_left.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a2856052405154804380652053208210321065a840856052658031808150)) = box36653_4_gram290_run0 := by decide +kernel

private def box36653_4_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram290_run0.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a285605240515480438065205320))).map Grid.toRows)
private def box36653_4_gram290_run8 : Option (Grid 11) := box36653_4_gram290_run8Rows.map Grid.ofRows
private theorem box36653_4_gram290_run8_eq : (box36653_4_gram290_run0.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a285605240515480438065205320)) = box36653_4_gram290_run8 := by decide +kernel

private def box36653_4_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram290_run8.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520))).map Grid.toRows)
private def box36653_4_gram290_run16 : Option (Grid 11) := box36653_4_gram290_run16Rows.map Grid.ofRows
private theorem box36653_4_gram290_run16_eq : (box36653_4_gram290_run8.bind (run row36653Orientation.signs 8 0x53a8a685a083a36053606520a685a0836052a364a0526520)) = box36653_4_gram290_run16 := by decide +kernel

private def box36653_4_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram290_run16.bind (run row36653Orientation.signs 4 0x53a8a685a083a360))).map Grid.toRows)
private def box36653_4_gram290_run24 : Option (Grid 11) := box36653_4_gram290_run24Rows.map Grid.ofRows
private theorem box36653_4_gram290_run24_eq : (box36653_4_gram290_run16.bind (run row36653Orientation.signs 4 0x53a8a685a083a360)) = box36653_4_gram290_run24 := by decide +kernel

private theorem box36653_4_gram290_run : box36653_4_gram289_left.bind (run row36653Orientation.signs 28 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a2856052405154804380652053208210321065a840856052658031808150) = box36653_4_gram290_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a2856052405154804380652053208210321065a840856052658031808150 box36653_4_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a285605240515480438065205320 box36653_4_gram290_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x53a8a685a083a36053606520a685a0836052a364a0526520 box36653_4_gram290_run16_eq (box36653_4_gram290_run24_eq)))

private def box36653_4_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram290_run24 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram290_left : Option (Grid 11) := box36653_4_gram290_leftRows.map Grid.ofRows
private theorem box36653_4_gram290_left_eq : splitChild? row36653Orientation.signs box36653_4_gram290_run24 0 0 0 8 (119471492268051) false = box36653_4_gram290_left := by decide +kernel

private def box36653_4_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram290_run24 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram290_right : Option (Grid 11) := box36653_4_gram290_rightRows.map Grid.ofRows
private theorem box36653_4_gram290_right_eq : splitChild? row36653Orientation.signs box36653_4_gram290_run24 0 0 0 8 (119471492268051) true = box36653_4_gram290_right := by decide +kernel

private def box36653_4_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram290_left.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a043803150534065a853a8a685a354a0834063a643654340515431438031808150))).map Grid.toRows)
private def box36653_4_gram291_run0 : Option (Grid 11) := box36653_4_gram291_run0Rows.map Grid.ofRows
private theorem box36653_4_gram291_run0_eq : (box36653_4_gram290_left.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a043803150534065a853a8a685a354a0834063a643654340515431438031808150)) = box36653_4_gram291_run0 := by decide +kernel

private def box36653_4_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram291_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a043803150534065a853a8a685a354a083))).map Grid.toRows)
private def box36653_4_gram291_run8 : Option (Grid 11) := box36653_4_gram291_run8Rows.map Grid.ofRows
private theorem box36653_4_gram291_run8_eq : (box36653_4_gram291_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a043803150534065a853a8a685a354a083)) = box36653_4_gram291_run8 := by decide +kernel

private def box36653_4_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram291_run8.bind (run row36653Orientation.signs 7 0xa064a054a08360524051543164a0))).map Grid.toRows)
private def box36653_4_gram291_run16 : Option (Grid 11) := box36653_4_gram291_run16Rows.map Grid.ofRows
private theorem box36653_4_gram291_run16_eq : (box36653_4_gram291_run8.bind (run row36653Orientation.signs 7 0xa064a054a08360524051543164a0)) = box36653_4_gram291_run16 := by decide +kernel

private theorem box36653_4_gram291_run : box36653_4_gram290_left.bind (run row36653Orientation.signs 23 0xa064a054a08360524051543164a043803150534065a853a8a685a354a0834063a643654340515431438031808150) = box36653_4_gram291_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa064a054a08360524051543164a043803150534065a853a8a685a354a0834063a643654340515431438031808150 box36653_4_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa064a054a08360524051543164a043803150534065a853a8a685a354a083 box36653_4_gram291_run8_eq (box36653_4_gram291_run16_eq))

def box36653_4_gram291 : Tree 11 := .close 23 0xa064a054a08360524051543164a043803150534065a853a8a685a354a0834063a643654340515431438031808150
private theorem box36653_4_gram291_checked : box36653_4_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram290_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram291_run (by decide +kernel)

private def box36653_4_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram290_right.bind (run row36653Orientation.signs 8 0x4160614064306120408660a46184a064a054a06340636453a643605240516580548043808150))).map Grid.toRows)
private def box36653_4_gram292_run0 : Option (Grid 11) := box36653_4_gram292_run0Rows.map Grid.ofRows
private theorem box36653_4_gram292_run0_eq : (box36653_4_gram290_right.bind (run row36653Orientation.signs 8 0x4160614064306120408660a46184a064a054a06340636453a643605240516580548043808150)) = box36653_4_gram292_run0 := by decide +kernel

private def box36653_4_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram292_run0.bind (run row36653Orientation.signs 8 0x4160614064306120408660a46184a064a054a0634063))).map Grid.toRows)
private def box36653_4_gram292_run8 : Option (Grid 11) := box36653_4_gram292_run8Rows.map Grid.ofRows
private theorem box36653_4_gram292_run8_eq : (box36653_4_gram292_run0.bind (run row36653Orientation.signs 8 0x4160614064306120408660a46184a064a054a0634063)) = box36653_4_gram292_run8 := by decide +kernel

private def box36653_4_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram292_run8.bind (run row36653Orientation.signs 3 0x416061406430))).map Grid.toRows)
private def box36653_4_gram292_run16 : Option (Grid 11) := box36653_4_gram292_run16Rows.map Grid.ofRows
private theorem box36653_4_gram292_run16_eq : (box36653_4_gram292_run8.bind (run row36653Orientation.signs 3 0x416061406430)) = box36653_4_gram292_run16 := by decide +kernel

private theorem box36653_4_gram292_run : box36653_4_gram290_right.bind (run row36653Orientation.signs 19 0x4160614064306120408660a46184a064a054a06340636453a643605240516580548043808150) = box36653_4_gram292_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4160614064306120408660a46184a064a054a06340636453a643605240516580548043808150 box36653_4_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4160614064306120408660a46184a064a054a0634063 box36653_4_gram292_run8_eq (box36653_4_gram292_run16_eq))

def box36653_4_gram292 : Tree 11 := .close 19 0x4160614064306120408660a46184a064a054a06340636453a643605240516580548043808150
private theorem box36653_4_gram292_checked : box36653_4_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram290_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram292_run (by decide +kernel)

def box36653_4_gram290 : Tree 11 := .split 28 0x53a8a685a083a36053606520a685a0836052a364a0526520a685a2856052405154804380652053208210321065a840856052658031808150 0 8 (119471492268051) box36653_4_gram291 box36653_4_gram292
private theorem box36653_4_gram290_checked : box36653_4_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram289_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram290_run box36653_4_gram290_left_eq box36653_4_gram290_right_eq box36653_4_gram291_checked box36653_4_gram292_checked

private theorem box36653_4_gram293_run : box36653_4_gram289_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram289_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram289_right

private def box36653_4_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram289_right 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram293_left : Option (Grid 11) := box36653_4_gram293_leftRows.map Grid.ofRows
private theorem box36653_4_gram293_left_eq : splitChild? row36653Orientation.signs box36653_4_gram289_right 0 0 0 8 (119471492268051) false = box36653_4_gram293_left := by decide +kernel

private def box36653_4_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram289_right 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram293_right : Option (Grid 11) := box36653_4_gram293_rightRows.map Grid.ofRows
private theorem box36653_4_gram293_right_eq : splitChild? row36653Orientation.signs box36653_4_gram289_right 0 0 0 8 (119471492268051) true = box36653_4_gram293_right := by decide +kernel

private def box36653_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram293_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480438065a8a285a6434051548043808250))).map Grid.toRows)
private def box36653_4_gram294_run0 : Option (Grid 11) := box36653_4_gram294_run0Rows.map Grid.ofRows
private theorem box36653_4_gram294_run0_eq : (box36653_4_gram293_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480438065a8a285a6434051548043808250)) = box36653_4_gram294_run0 := by decide +kernel

private def box36653_4_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480))).map Grid.toRows)
private def box36653_4_gram294_run8 : Option (Grid 11) := box36653_4_gram294_run8Rows.map Grid.ofRows
private theorem box36653_4_gram294_run8_eq : (box36653_4_gram294_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480)) = box36653_4_gram294_run8 := by decide +kernel

private def box36653_4_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a643605240515480))).map Grid.toRows)
private def box36653_4_gram294_run16 : Option (Grid 11) := box36653_4_gram294_run16Rows.map Grid.ofRows
private theorem box36653_4_gram294_run16_eq : (box36653_4_gram294_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a643605240515480)) = box36653_4_gram294_run16 := by decide +kernel

private def box36653_4_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a6436052))).map Grid.toRows)
private def box36653_4_gram294_run24 : Option (Grid 11) := box36653_4_gram294_run24Rows.map Grid.ofRows
private theorem box36653_4_gram294_run24_eq : (box36653_4_gram294_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a6436052)) = box36653_4_gram294_run24 := by decide +kernel

private def box36653_4_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run24.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685))).map Grid.toRows)
private def box36653_4_gram294_run32 : Option (Grid 11) := box36653_4_gram294_run32Rows.map Grid.ofRows
private theorem box36653_4_gram294_run32_eq : (box36653_4_gram294_run24.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685)) = box36653_4_gram294_run32 := by decide +kernel

private def box36653_4_gram294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run32.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685))).map Grid.toRows)
private def box36653_4_gram294_run40 : Option (Grid 11) := box36653_4_gram294_run40Rows.map Grid.ofRows
private theorem box36653_4_gram294_run40_eq : (box36653_4_gram294_run32.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685)) = box36653_4_gram294_run40 := by decide +kernel

private def box36653_4_gram294_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run40.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6))).map Grid.toRows)
private def box36653_4_gram294_run48 : Option (Grid 11) := box36653_4_gram294_run48Rows.map Grid.ofRows
private theorem box36653_4_gram294_run48_eq : (box36653_4_gram294_run40.bind (run row36653Orientation.signs 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6)) = box36653_4_gram294_run48 := by decide +kernel

private def box36653_4_gram294_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram294_run48.bind (run row36653Orientation.signs 8 0x40866084406360524051648064305410))).map Grid.toRows)
private def box36653_4_gram294_run56 : Option (Grid 11) := box36653_4_gram294_run56Rows.map Grid.ofRows
private theorem box36653_4_gram294_run56_eq : (box36653_4_gram294_run48.bind (run row36653Orientation.signs 8 0x40866084406360524051648064305410)) = box36653_4_gram294_run56 := by decide +kernel

private theorem box36653_4_gram294_run : box36653_4_gram293_left.bind (run row36653Orientation.signs 64 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480438065a8a285a6434051548043808250) = box36653_4_gram294_run56 :=
  run_from_eq row36653Orientation.signs 8 56 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480438065a8a285a6434051548043808250 box36653_4_gram294_run0_eq (run_from_eq row36653Orientation.signs 8 48 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480 box36653_4_gram294_run8_eq (run_from_eq row36653Orientation.signs 8 40 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a643605240515480 box36653_4_gram294_run16_eq (run_from_eq row36653Orientation.signs 8 32 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a6436052 box36653_4_gram294_run24_eq (run_from_eq row36653Orientation.signs 8 24 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685 box36653_4_gram294_run32_eq (run_from_eq row36653Orientation.signs 8 16 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685 box36653_4_gram294_run40_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608440636052405164806430541065a84063a64360524380652065a840a6 box36653_4_gram294_run48_eq (box36653_4_gram294_run56_eq)))))))

def box36653_4_gram294 : Tree 11 := .close 64 0x4086608440636052405164806430541065a84063a64360524380652065a840a6a685a64360524380652065a840a6a685a6436052405154804380652040a6a685a08360524051652065a8a384a643605254804380652065a8a6436052405154804380652065a8a643a052605240515480438065a8a285a6434051548043808250
private theorem box36653_4_gram294_checked : box36653_4_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram293_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram294_run (by decide +kernel)

private def box36653_4_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram293_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a6436052405154804380652040836052405165805480))).map Grid.toRows)
private def box36653_4_gram295_run0 : Option (Grid 11) := box36653_4_gram295_run0Rows.map Grid.ofRows
private theorem box36653_4_gram295_run0_eq : (box36653_4_gram293_right.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a6436052405154804380652040836052405165805480)) = box36653_4_gram295_run0 := by decide +kernel

private def box36653_4_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram295_run0.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a64360524051))).map Grid.toRows)
private def box36653_4_gram295_run8 : Option (Grid 11) := box36653_4_gram295_run8Rows.map Grid.ofRows
private theorem box36653_4_gram295_run8_eq : (box36653_4_gram295_run0.bind (run row36653Orientation.signs 8 0x4086406360526430652065a8a64360524051)) = box36653_4_gram295_run8 := by decide +kernel

private def box36653_4_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram295_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_4_gram295_run16 : Option (Grid 11) := box36653_4_gram295_run16Rows.map Grid.ofRows
private theorem box36653_4_gram295_run16_eq : (box36653_4_gram295_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_4_gram295_run16 := by decide +kernel

private theorem box36653_4_gram295_run : box36653_4_gram293_right.bind (run row36653Orientation.signs 17 0x4086406360526430652065a8a6436052405154804380652040836052405165805480) = box36653_4_gram295_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x4086406360526430652065a8a6436052405154804380652040836052405165805480 box36653_4_gram295_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x4086406360526430652065a8a64360524051 box36653_4_gram295_run8_eq (box36653_4_gram295_run16_eq))

def box36653_4_gram295 : Tree 11 := .close 17 0x4086406360526430652065a8a6436052405154804380652040836052405165805480
private theorem box36653_4_gram295_checked : box36653_4_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram293_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram295_run (by decide +kernel)

def box36653_4_gram293 : Tree 11 := .split 0 0x0 0 8 (119471492268051) box36653_4_gram294 box36653_4_gram295
private theorem box36653_4_gram293_checked : box36653_4_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram289_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram293_run box36653_4_gram293_left_eq box36653_4_gram293_right_eq box36653_4_gram294_checked box36653_4_gram295_checked

def box36653_4_gram289 : Tree 11 := .split 2 0x40512150 5 8 (-119471492268052) box36653_4_gram290 box36653_4_gram293
private theorem box36653_4_gram289_checked : box36653_4_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram289_run box36653_4_gram289_left_eq box36653_4_gram289_right_eq box36653_4_gram290_checked box36653_4_gram293_checked

private def box36653_4_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram288_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065802150))).map Grid.toRows)
private def box36653_4_gram296_run0 : Option (Grid 11) := box36653_4_gram296_run0Rows.map Grid.ofRows
private theorem box36653_4_gram296_run0_eq : (box36653_4_gram288_right.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065802150)) = box36653_4_gram296_run0 := by decide +kernel

private def box36653_4_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram296_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_4_gram296_run8 : Option (Grid 11) := box36653_4_gram296_run8Rows.map Grid.ofRows
private theorem box36653_4_gram296_run8_eq : (box36653_4_gram296_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_4_gram296_run8 := by decide +kernel

private theorem box36653_4_gram296_run : box36653_4_gram288_right.bind (run row36653Orientation.signs 9 0x605240515480652060524051548065802150) = box36653_4_gram296_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605240515480652060524051548065802150 box36653_4_gram296_run0_eq (box36653_4_gram296_run8_eq)

private def box36653_4_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram296_run8 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram296_left : Option (Grid 11) := box36653_4_gram296_leftRows.map Grid.ofRows
private theorem box36653_4_gram296_left_eq : splitChild? row36653Orientation.signs box36653_4_gram296_run8 0 0 5 8 (-119471492268052) false = box36653_4_gram296_left := by decide +kernel

private def box36653_4_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram296_run8 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram296_right : Option (Grid 11) := box36653_4_gram296_rightRows.map Grid.ofRows
private theorem box36653_4_gram296_right_eq : splitChild? row36653Orientation.signs box36653_4_gram296_run8 0 0 5 8 (-119471492268052) true = box36653_4_gram296_right := by decide +kernel

private def box36653_4_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram296_left.bind (run row36653Orientation.signs 8 0x8460643043a640a6a685a054605240514380652054104085a0846052405165805480))).map Grid.toRows)
private def box36653_4_gram297_run0 : Option (Grid 11) := box36653_4_gram297_run0Rows.map Grid.ofRows
private theorem box36653_4_gram297_run0_eq : (box36653_4_gram296_left.bind (run row36653Orientation.signs 8 0x8460643043a640a6a685a054605240514380652054104085a0846052405165805480)) = box36653_4_gram297_run0 := by decide +kernel

private def box36653_4_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram297_run0.bind (run row36653Orientation.signs 8 0x8460643043a640a6a685a054605240514380))).map Grid.toRows)
private def box36653_4_gram297_run8 : Option (Grid 11) := box36653_4_gram297_run8Rows.map Grid.ofRows
private theorem box36653_4_gram297_run8_eq : (box36653_4_gram297_run0.bind (run row36653Orientation.signs 8 0x8460643043a640a6a685a054605240514380)) = box36653_4_gram297_run8 := by decide +kernel

private def box36653_4_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram297_run8.bind (run row36653Orientation.signs 1 0x8460))).map Grid.toRows)
private def box36653_4_gram297_run16 : Option (Grid 11) := box36653_4_gram297_run16Rows.map Grid.ofRows
private theorem box36653_4_gram297_run16_eq : (box36653_4_gram297_run8.bind (run row36653Orientation.signs 1 0x8460)) = box36653_4_gram297_run16 := by decide +kernel

private theorem box36653_4_gram297_run : box36653_4_gram296_left.bind (run row36653Orientation.signs 17 0x8460643043a640a6a685a054605240514380652054104085a0846052405165805480) = box36653_4_gram297_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8460643043a640a6a685a054605240514380652054104085a0846052405165805480 box36653_4_gram297_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8460643043a640a6a685a054605240514380 box36653_4_gram297_run8_eq (box36653_4_gram297_run16_eq))

def box36653_4_gram297 : Tree 11 := .close 17 0x8460643043a640a6a685a054605240514380652054104085a0846052405165805480
private theorem box36653_4_gram297_checked : box36653_4_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram296_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram297_run (by decide +kernel)

private def box36653_4_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram296_right.bind (run row36653Orientation.signs 8 0x4051548040515480405154804051548040515480652040856052405154806520))).map Grid.toRows)
private def box36653_4_gram298_run0 : Option (Grid 11) := box36653_4_gram298_run0Rows.map Grid.ofRows
private theorem box36653_4_gram298_run0_eq : (box36653_4_gram296_right.bind (run row36653Orientation.signs 8 0x4051548040515480405154804051548040515480652040856052405154806520)) = box36653_4_gram298_run0 := by decide +kernel

private def box36653_4_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram298_run0.bind (run row36653Orientation.signs 8 0x40515480405154804051548040515480))).map Grid.toRows)
private def box36653_4_gram298_run8 : Option (Grid 11) := box36653_4_gram298_run8Rows.map Grid.ofRows
private theorem box36653_4_gram298_run8_eq : (box36653_4_gram298_run0.bind (run row36653Orientation.signs 8 0x40515480405154804051548040515480)) = box36653_4_gram298_run8 := by decide +kernel

private theorem box36653_4_gram298_run : box36653_4_gram296_right.bind (run row36653Orientation.signs 16 0x4051548040515480405154804051548040515480652040856052405154806520) = box36653_4_gram298_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4051548040515480405154804051548040515480652040856052405154806520 box36653_4_gram298_run0_eq (box36653_4_gram298_run8_eq)

private def box36653_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram298_run8 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram298_left : Option (Grid 11) := box36653_4_gram298_leftRows.map Grid.ofRows
private theorem box36653_4_gram298_left_eq : splitChild? row36653Orientation.signs box36653_4_gram298_run8 0 0 0 8 (119471492268051) false = box36653_4_gram298_left := by decide +kernel

private def box36653_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram298_run8 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram298_right : Option (Grid 11) := box36653_4_gram298_rightRows.map Grid.ofRows
private theorem box36653_4_gram298_right_eq : splitChild? row36653Orientation.signs box36653_4_gram298_run8 0 0 0 8 (119471492268051) true = box36653_4_gram298_right := by decide +kernel

private def box36653_4_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram298_left.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384a6436052405165805480438031808150))).map Grid.toRows)
private def box36653_4_gram299_run0 : Option (Grid 11) := box36653_4_gram299_run0Rows.map Grid.ofRows
private theorem box36653_4_gram299_run0_eq : (box36653_4_gram298_left.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384a6436052405165805480438031808150)) = box36653_4_gram299_run0 := by decide +kernel

private def box36653_4_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram299_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384))).map Grid.toRows)
private def box36653_4_gram299_run8 : Option (Grid 11) := box36653_4_gram299_run8Rows.map Grid.ofRows
private theorem box36653_4_gram299_run8_eq : (box36653_4_gram299_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384)) = box36653_4_gram299_run8 := by decide +kernel

private def box36653_4_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram299_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a643605240515431))).map Grid.toRows)
private def box36653_4_gram299_run16 : Option (Grid 11) := box36653_4_gram299_run16Rows.map Grid.ofRows
private theorem box36653_4_gram299_run16_eq : (box36653_4_gram299_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051438053606520541065a853a8a3844063a643605240515431)) = box36653_4_gram299_run16 := by decide +kernel

private def box36653_4_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram299_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380536065205410))).map Grid.toRows)
private def box36653_4_gram299_run24 : Option (Grid 11) := box36653_4_gram299_run24Rows.map Grid.ofRows
private theorem box36653_4_gram299_run24_eq : (box36653_4_gram299_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240514380536065205410)) = box36653_4_gram299_run24 := by decide +kernel

private def box36653_4_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram299_run24.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_4_gram299_run32 : Option (Grid 11) := box36653_4_gram299_run32Rows.map Grid.ofRows
private theorem box36653_4_gram299_run32_eq : (box36653_4_gram299_run24.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_4_gram299_run32 := by decide +kernel

private theorem box36653_4_gram299_run : box36653_4_gram298_left.bind (run row36653Orientation.signs 34 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384a6436052405165805480438031808150) = box36653_4_gram299_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384a6436052405165805480438031808150 box36653_4_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384 box36653_4_gram299_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x408660844063645360524051438053606520541065a853a8a3844063a643605240515431 box36653_4_gram299_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x4086608440636453605240514380536065205410 box36653_4_gram299_run24_eq (box36653_4_gram299_run32_eq))))

def box36653_4_gram299 : Tree 11 := .close 34 0x408660844063645360524051438053606520541065a853a8a3844063a6436052405154315480438065205320321065a853a8a384a6436052405165805480438031808150
private theorem box36653_4_gram299_checked : box36653_4_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram298_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram299_run (by decide +kernel)

private def box36653_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram298_right.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a384618460524051658054804380318082508150))).map Grid.toRows)
private def box36653_4_gram300_run0 : Option (Grid 11) := box36653_4_gram300_run0Rows.map Grid.ofRows
private theorem box36653_4_gram300_run0_eq : (box36653_4_gram298_right.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a384618460524051658054804380318082508150)) = box36653_4_gram300_run0 := by decide +kernel

private def box36653_4_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram300_run0.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a3846184))).map Grid.toRows)
private def box36653_4_gram300_run8 : Option (Grid 11) := box36653_4_gram300_run8Rows.map Grid.ofRows
private theorem box36653_4_gram300_run8_eq : (box36653_4_gram300_run0.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a3846184)) = box36653_4_gram300_run8 := by decide +kernel

private def box36653_4_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram300_run8.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520))).map Grid.toRows)
private def box36653_4_gram300_run16 : Option (Grid 11) := box36653_4_gram300_run16Rows.map Grid.ofRows
private theorem box36653_4_gram300_run16_eq : (box36653_4_gram300_run8.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520)) = box36653_4_gram300_run16 := by decide +kernel

private def box36653_4_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram300_run16.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453))).map Grid.toRows)
private def box36653_4_gram300_run24 : Option (Grid 11) := box36653_4_gram300_run24Rows.map Grid.ofRows
private theorem box36653_4_gram300_run24_eq : (box36653_4_gram300_run16.bind (run row36653Orientation.signs 8 0x421042a621a642864086a685a285a15454636453)) = box36653_4_gram300_run24 := by decide +kernel

private def box36653_4_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram300_run24.bind (run row36653Orientation.signs 2 0x421042a6))).map Grid.toRows)
private def box36653_4_gram300_run32 : Option (Grid 11) := box36653_4_gram300_run32Rows.map Grid.ofRows
private theorem box36653_4_gram300_run32_eq : (box36653_4_gram300_run24.bind (run row36653Orientation.signs 2 0x421042a6)) = box36653_4_gram300_run32 := by decide +kernel

private theorem box36653_4_gram300_run : box36653_4_gram298_right.bind (run row36653Orientation.signs 34 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a384618460524051658054804380318082508150) = box36653_4_gram300_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a384618460524051658054804380318082508150 box36653_4_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a3846184 box36653_4_gram300_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520 box36653_4_gram300_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x421042a621a642864086a685a285a15454636453 box36653_4_gram300_run24_eq (box36653_4_gram300_run32_eq))))

def box36653_4_gram300 : Tree 11 := .close 34 0x421042a621a642864086a685a285a15454636453a6436543614360524051438064306520532061205410321053a84085a384618460524051658054804380318082508150
private theorem box36653_4_gram300_checked : box36653_4_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram298_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram300_run (by decide +kernel)

def box36653_4_gram298 : Tree 11 := .split 16 0x4051548040515480405154804051548040515480652040856052405154806520 0 8 (119471492268051) box36653_4_gram299 box36653_4_gram300
private theorem box36653_4_gram298_checked : box36653_4_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram298_run box36653_4_gram298_left_eq box36653_4_gram298_right_eq box36653_4_gram299_checked box36653_4_gram300_checked

def box36653_4_gram296 : Tree 11 := .split 9 0x605240515480652060524051548065802150 5 8 (-119471492268052) box36653_4_gram297 box36653_4_gram298
private theorem box36653_4_gram296_checked : box36653_4_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram288_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram296_run box36653_4_gram296_left_eq box36653_4_gram296_right_eq box36653_4_gram297_checked box36653_4_gram298_checked

def box36653_4_gram288 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram289 box36653_4_gram296
private theorem box36653_4_gram288_checked : box36653_4_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram286_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram288_run box36653_4_gram288_left_eq box36653_4_gram288_right_eq box36653_4_gram289_checked box36653_4_gram296_checked

def box36653_4_gram286 : Tree 11 := .split 0 0x0 5 8 (-145103347932144) box36653_4_gram287 box36653_4_gram288
private theorem box36653_4_gram286_checked : box36653_4_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram285_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram286_run box36653_4_gram286_left_eq box36653_4_gram286_right_eq box36653_4_gram287_checked box36653_4_gram288_checked

private def box36653_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram285_right.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a0544063605240514380652054104085536260524051658054808130))).map Grid.toRows)
private def box36653_4_gram301_run0 : Option (Grid 11) := box36653_4_gram301_run0Rows.map Grid.ofRows
private theorem box36653_4_gram301_run0_eq : (box36653_4_gram285_right.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a0544063605240514380652054104085536260524051658054808130)) = box36653_4_gram301_run0 := by decide +kernel

private def box36653_4_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run0.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a05440636052405143806520))).map Grid.toRows)
private def box36653_4_gram301_run8 : Option (Grid 11) := box36653_4_gram301_run8Rows.map Grid.ofRows
private theorem box36653_4_gram301_run8_eq : (box36653_4_gram301_run0.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a05440636052405143806520)) = box36653_4_gram301_run8 := by decide +kernel

private def box36653_4_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run8.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520))).map Grid.toRows)
private def box36653_4_gram301_run16 : Option (Grid 11) := box36653_4_gram301_run16Rows.map Grid.ofRows
private theorem box36653_4_gram301_run16_eq : (box36653_4_gram301_run8.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520)) = box36653_4_gram301_run16 := by decide +kernel

private def box36653_4_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run16.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a35440638152))).map Grid.toRows)
private def box36653_4_gram301_run24 : Option (Grid 11) := box36653_4_gram301_run24Rows.map Grid.ofRows
private theorem box36653_4_gram301_run24_eq : (box36653_4_gram301_run16.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a35440638152)) = box36653_4_gram301_run24 := by decide +kernel

private def box36653_4_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run24.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a6436543614354318560536043603260))).map Grid.toRows)
private def box36653_4_gram301_run32 : Option (Grid 11) := box36653_4_gram301_run32Rows.map Grid.ofRows
private theorem box36653_4_gram301_run32_eq : (box36653_4_gram301_run24.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163a6436543614354318560536043603260)) = box36653_4_gram301_run32 := by decide +kernel

private def box36653_4_gram301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run32.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163))).map Grid.toRows)
private def box36653_4_gram301_run40 : Option (Grid 11) := box36653_4_gram301_run40Rows.map Grid.ofRows
private theorem box36653_4_gram301_run40_eq : (box36653_4_gram301_run32.bind (run row36653Orientation.signs 8 0x5431532143603260316063a8a68553a4a35454632163)) = box36653_4_gram301_run40 := by decide +kernel

private def box36653_4_gram301_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram301_run40.bind (run row36653Orientation.signs 3 0x543153214360))).map Grid.toRows)
private def box36653_4_gram301_run48 : Option (Grid 11) := box36653_4_gram301_run48Rows.map Grid.ofRows
private theorem box36653_4_gram301_run48_eq : (box36653_4_gram301_run40.bind (run row36653Orientation.signs 3 0x543153214360)) = box36653_4_gram301_run48 := by decide +kernel

private theorem box36653_4_gram301_run : box36653_4_gram285_right.bind (run row36653Orientation.signs 51 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a0544063605240514380652054104085536260524051658054808130) = box36653_4_gram301_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a0544063605240514380652054104085536260524051658054808130 box36653_4_gram301_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a05440636052405143806520 box36653_4_gram301_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520 box36653_4_gram301_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a35440638152 box36653_4_gram301_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x5431532143603260316063a8a68553a4a35454632163a6436543614354318560536043603260 box36653_4_gram301_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x5431532143603260316063a8a68553a4a35454632163 box36653_4_gram301_run40_eq (box36653_4_gram301_run48_eq))))))

def box36653_4_gram301 : Tree 11 := .close 51 0x5431532143603260316063a8a68553a4a35454632163a643654361435431856053604360326031606520612053a86184a3544063815260524380856053608260a34064306520a384a084a0544063605240514380652054104085536260524051658054808130
private theorem box36653_4_gram301_checked : box36653_4_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram285_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram301_run (by decide +kernel)

def box36653_4_gram285 : Tree 11 := .split 2 0x40512150 0 8 (145103347932143) box36653_4_gram286 box36653_4_gram301
theorem box36653_4_gram285_checked : box36653_4_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram247_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram285_run box36653_4_gram285_left_eq box36653_4_gram285_right_eq box36653_4_gram286_checked box36653_4_gram301_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
