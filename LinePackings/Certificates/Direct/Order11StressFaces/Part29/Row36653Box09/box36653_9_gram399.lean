module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram399_run : box36653_9_gram351_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram351_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram351_right

private def box36653_9_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram351_right 0 0 0 8 (148219712155363) false).map Grid.toRows)
private def box36653_9_gram399_left : Option (Grid 11) := box36653_9_gram399_leftRows.map Grid.ofRows
private theorem box36653_9_gram399_left_eq : splitChild? row36653Orientation.signs box36653_9_gram351_right 0 0 0 8 (148219712155363) false = box36653_9_gram399_left := by decide +kernel

private def box36653_9_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram351_right 0 0 0 8 (148219712155363) true).map Grid.toRows)
private def box36653_9_gram399_right : Option (Grid 11) := box36653_9_gram399_rightRows.map Grid.ofRows
private theorem box36653_9_gram399_right_eq : splitChild? row36653Orientation.signs box36653_9_gram351_right 0 0 0 8 (148219712155363) true = box36653_9_gram399_right := by decide +kernel

private theorem box36653_9_gram400_run : box36653_9_gram399_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram399_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram399_left

private def box36653_9_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram399_left 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram400_left : Option (Grid 11) := box36653_9_gram400_leftRows.map Grid.ofRows
private theorem box36653_9_gram400_left_eq : splitChild? row36653Orientation.signs box36653_9_gram399_left 0 0 5 8 (-148219712155364) false = box36653_9_gram400_left := by decide +kernel

private def box36653_9_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram399_left 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram400_right : Option (Grid 11) := box36653_9_gram400_rightRows.map Grid.ofRows
private theorem box36653_9_gram400_right_eq : splitChild? row36653Orientation.signs box36653_9_gram399_left 0 0 5 8 (-148219712155364) true = box36653_9_gram400_right := by decide +kernel

private def box36653_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram400_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a68560524051504143806430652054104085605240516580))).map Grid.toRows)
private def box36653_9_gram401_run0 : Option (Grid 11) := box36653_9_gram401_run0Rows.map Grid.ofRows
private theorem box36653_9_gram401_run0_eq : (box36653_9_gram400_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a68560524051504143806430652054104085605240516580)) = box36653_9_gram401_run0 := by decide +kernel

private def box36653_9_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram401_run0.bind (run row36653Orientation.signs 8 0x8460643043a64086a685605240515041))).map Grid.toRows)
private def box36653_9_gram401_run8 : Option (Grid 11) := box36653_9_gram401_run8Rows.map Grid.ofRows
private theorem box36653_9_gram401_run8_eq : (box36653_9_gram401_run0.bind (run row36653Orientation.signs 8 0x8460643043a64086a685605240515041)) = box36653_9_gram401_run8 := by decide +kernel

private theorem box36653_9_gram401_run : box36653_9_gram400_left.bind (run row36653Orientation.signs 16 0x8460643043a64086a68560524051504143806430652054104085605240516580) = box36653_9_gram401_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8460643043a64086a68560524051504143806430652054104085605240516580 box36653_9_gram401_run0_eq (box36653_9_gram401_run8_eq)

def box36653_9_gram401 : Tree 11 := .close 16 0x8460643043a64086a68560524051504143806430652054104085605240516580
private theorem box36653_9_gram401_checked : box36653_9_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram400_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram401_run (by decide +kernel)

private theorem box36653_9_gram402_run : box36653_9_gram400_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram400_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram400_right

private def box36653_9_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram400_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram402_left : Option (Grid 11) := box36653_9_gram402_leftRows.map Grid.ofRows
private theorem box36653_9_gram402_left_eq : splitChild? row36653Orientation.signs box36653_9_gram400_right 0 0 0 5 (173368048372834) false = box36653_9_gram402_left := by decide +kernel

private def box36653_9_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram400_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram402_right : Option (Grid 11) := box36653_9_gram402_rightRows.map Grid.ofRows
private theorem box36653_9_gram402_right_eq : splitChild? row36653Orientation.signs box36653_9_gram400_right 0 0 0 5 (173368048372834) true = box36653_9_gram402_right := by decide +kernel

private def box36653_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram402_left.bind (run row36653Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36653_9_gram403_run0 : Option (Grid 11) := box36653_9_gram403_run0Rows.map Grid.ofRows
private theorem box36653_9_gram403_run0_eq : (box36653_9_gram402_left.bind (run row36653Orientation.signs 1 0x4085)) = box36653_9_gram403_run0 := by decide +kernel

private theorem box36653_9_gram403_run : box36653_9_gram402_left.bind (run row36653Orientation.signs 1 0x4085) = box36653_9_gram403_run0 :=
  box36653_9_gram403_run0_eq

private def box36653_9_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram403_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram403_left : Option (Grid 11) := box36653_9_gram403_leftRows.map Grid.ofRows
private theorem box36653_9_gram403_left_eq : splitChild? row36653Orientation.signs box36653_9_gram403_run0 0 0 0 8 (123071375937892) false = box36653_9_gram403_left := by decide +kernel

private def box36653_9_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram403_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram403_right : Option (Grid 11) := box36653_9_gram403_rightRows.map Grid.ofRows
private theorem box36653_9_gram403_right_eq : splitChild? row36653Orientation.signs box36653_9_gram403_run0 0 0 0 8 (123071375937892) true = box36653_9_gram403_right := by decide +kernel

private def box36653_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram403_left.bind (run row36653Orientation.signs 8 0x6520a64360524380652065a8a643605240515480438065a8a6434051548043804051))).map Grid.toRows)
private def box36653_9_gram404_run0 : Option (Grid 11) := box36653_9_gram404_run0Rows.map Grid.ofRows
private theorem box36653_9_gram404_run0_eq : (box36653_9_gram403_left.bind (run row36653Orientation.signs 8 0x6520a64360524380652065a8a643605240515480438065a8a6434051548043804051)) = box36653_9_gram404_run0 := by decide +kernel

private def box36653_9_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram404_run0.bind (run row36653Orientation.signs 8 0x6520a64360524380652065a8a64360524051))).map Grid.toRows)
private def box36653_9_gram404_run8 : Option (Grid 11) := box36653_9_gram404_run8Rows.map Grid.ofRows
private theorem box36653_9_gram404_run8_eq : (box36653_9_gram404_run0.bind (run row36653Orientation.signs 8 0x6520a64360524380652065a8a64360524051)) = box36653_9_gram404_run8 := by decide +kernel

private def box36653_9_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram404_run8.bind (run row36653Orientation.signs 1 0x6520))).map Grid.toRows)
private def box36653_9_gram404_run16 : Option (Grid 11) := box36653_9_gram404_run16Rows.map Grid.ofRows
private theorem box36653_9_gram404_run16_eq : (box36653_9_gram404_run8.bind (run row36653Orientation.signs 1 0x6520)) = box36653_9_gram404_run16 := by decide +kernel

private theorem box36653_9_gram404_run : box36653_9_gram403_left.bind (run row36653Orientation.signs 17 0x6520a64360524380652065a8a643605240515480438065a8a6434051548043804051) = box36653_9_gram404_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6520a64360524380652065a8a643605240515480438065a8a6434051548043804051 box36653_9_gram404_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6520a64360524380652065a8a64360524051 box36653_9_gram404_run8_eq (box36653_9_gram404_run16_eq))

private def box36653_9_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram404_run16 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram404_left : Option (Grid 11) := box36653_9_gram404_leftRows.map Grid.ofRows
private theorem box36653_9_gram404_left_eq : splitChild? row36653Orientation.signs box36653_9_gram404_run16 0 0 5 8 (-123071375937893) false = box36653_9_gram404_left := by decide +kernel

private def box36653_9_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram404_run16 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram404_right : Option (Grid 11) := box36653_9_gram404_rightRows.map Grid.ofRows
private theorem box36653_9_gram404_right_eq : splitChild? row36653Orientation.signs box36653_9_gram404_run16 0 0 5 8 (-123071375937893) true = box36653_9_gram404_right := by decide +kernel

private def box36653_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram404_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a685a64360524051548043806430652065a840856052405165805480))).map Grid.toRows)
private def box36653_9_gram405_run0 : Option (Grid 11) := box36653_9_gram405_run0Rows.map Grid.ofRows
private theorem box36653_9_gram405_run0_eq : (box36653_9_gram404_left.bind (run row36653Orientation.signs 8 0x8460643043a64086a685a64360524051548043806430652065a840856052405165805480)) = box36653_9_gram405_run0 := by decide +kernel

private def box36653_9_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram405_run0.bind (run row36653Orientation.signs 8 0x8460643043a64086a685a6436052405154804380))).map Grid.toRows)
private def box36653_9_gram405_run8 : Option (Grid 11) := box36653_9_gram405_run8Rows.map Grid.ofRows
private theorem box36653_9_gram405_run8_eq : (box36653_9_gram405_run0.bind (run row36653Orientation.signs 8 0x8460643043a64086a685a6436052405154804380)) = box36653_9_gram405_run8 := by decide +kernel

private def box36653_9_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram405_run8.bind (run row36653Orientation.signs 2 0x84606430))).map Grid.toRows)
private def box36653_9_gram405_run16 : Option (Grid 11) := box36653_9_gram405_run16Rows.map Grid.ofRows
private theorem box36653_9_gram405_run16_eq : (box36653_9_gram405_run8.bind (run row36653Orientation.signs 2 0x84606430)) = box36653_9_gram405_run16 := by decide +kernel

private theorem box36653_9_gram405_run : box36653_9_gram404_left.bind (run row36653Orientation.signs 18 0x8460643043a64086a685a64360524051548043806430652065a840856052405165805480) = box36653_9_gram405_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8460643043a64086a685a64360524051548043806430652065a840856052405165805480 box36653_9_gram405_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8460643043a64086a685a6436052405154804380 box36653_9_gram405_run8_eq (box36653_9_gram405_run16_eq))

def box36653_9_gram405 : Tree 11 := .close 18 0x8460643043a64086a685a64360524051548043806430652065a840856052405165805480
private theorem box36653_9_gram405_checked : box36653_9_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram404_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram405_run (by decide +kernel)

private def box36653_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram404_right.bind (run row36653Orientation.signs 7 0x605265a8a384a643438064304085))).map Grid.toRows)
private def box36653_9_gram406_run0 : Option (Grid 11) := box36653_9_gram406_run0Rows.map Grid.ofRows
private theorem box36653_9_gram406_run0_eq : (box36653_9_gram404_right.bind (run row36653Orientation.signs 7 0x605265a8a384a643438064304085)) = box36653_9_gram406_run0 := by decide +kernel

private theorem box36653_9_gram406_run : box36653_9_gram404_right.bind (run row36653Orientation.signs 7 0x605265a8a384a643438064304085) = box36653_9_gram406_run0 :=
  box36653_9_gram406_run0_eq

private def box36653_9_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram406_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram406_left : Option (Grid 11) := box36653_9_gram406_leftRows.map Grid.ofRows
private theorem box36653_9_gram406_left_eq : splitChild? row36653Orientation.signs box36653_9_gram406_run0 0 0 0 5 (160793880264098) false = box36653_9_gram406_left := by decide +kernel

private def box36653_9_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram406_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram406_right : Option (Grid 11) := box36653_9_gram406_rightRows.map Grid.ofRows
private theorem box36653_9_gram406_right_eq : splitChild? row36653Orientation.signs box36653_9_gram406_run0 0 0 0 5 (160793880264098) true = box36653_9_gram406_right := by decide +kernel

private def box36653_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram406_left.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a84286618460524051643165205320612031203210618454803180825081502150))).map Grid.toRows)
private def box36653_9_gram407_run0 : Option (Grid 11) := box36653_9_gram407_run0Rows.map Grid.ofRows
private theorem box36653_9_gram407_run0_eq : (box36653_9_gram406_left.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a84286618460524051643165205320612031203210618454803180825081502150)) = box36653_9_gram407_run0 := by decide +kernel

private def box36653_9_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram407_run0.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a842866184605240516431652053206120))).map Grid.toRows)
private def box36653_9_gram407_run8 : Option (Grid 11) := box36653_9_gram407_run8Rows.map Grid.ofRows
private theorem box36653_9_gram407_run8_eq : (box36653_9_gram407_run0.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a842866184605240516431652053206120)) = box36653_9_gram407_run8 := by decide +kernel

private def box36653_9_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram407_run8.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a8))).map Grid.toRows)
private def box36653_9_gram407_run16 : Option (Grid 11) := box36653_9_gram407_run16Rows.map Grid.ofRows
private theorem box36653_9_gram407_run16_eq : (box36653_9_gram407_run8.bind (run row36653Orientation.signs 8 0x4086605240526431543143216510421053a8)) = box36653_9_gram407_run16 := by decide +kernel

private def box36653_9_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram407_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_9_gram407_run24 : Option (Grid 11) := box36653_9_gram407_run24Rows.map Grid.ofRows
private theorem box36653_9_gram407_run24_eq : (box36653_9_gram407_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_9_gram407_run24 := by decide +kernel

private theorem box36653_9_gram407_run : box36653_9_gram406_left.bind (run row36653Orientation.signs 25 0x4086605240526431543143216510421053a84286618460524051643165205320612031203210618454803180825081502150) = box36653_9_gram407_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4086605240526431543143216510421053a84286618460524051643165205320612031203210618454803180825081502150 box36653_9_gram407_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x4086605240526431543143216510421053a842866184605240516431652053206120 box36653_9_gram407_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x4086605240526431543143216510421053a8 box36653_9_gram407_run16_eq (box36653_9_gram407_run24_eq)))

def box36653_9_gram407 : Tree 11 := .close 25 0x4086605240526431543143216510421053a84286618460524051643165205320612031203210618454803180825081502150
private theorem box36653_9_gram407_checked : box36653_9_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram406_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram407_run (by decide +kernel)

private def box36653_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram406_right.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a685408561846052405154803180815021506520))).map Grid.toRows)
private def box36653_9_gram408_run0 : Option (Grid 11) := box36653_9_gram408_run0Rows.map Grid.ofRows
private theorem box36653_9_gram408_run0_eq : (box36653_9_gram406_right.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a685408561846052405154803180815021506520)) = box36653_9_gram408_run0 := by decide +kernel

private def box36653_9_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram408_run0.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a6854085))).map Grid.toRows)
private def box36653_9_gram408_run8 : Option (Grid 11) := box36653_9_gram408_run8Rows.map Grid.ofRows
private theorem box36653_9_gram408_run8_eq : (box36653_9_gram408_run0.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a6854085)) = box36653_9_gram408_run8 := by decide +kernel

private def box36653_9_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram408_run8.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431))).map Grid.toRows)
private def box36653_9_gram408_run16 : Option (Grid 11) := box36653_9_gram408_run16Rows.map Grid.ofRows
private theorem box36653_9_gram408_run16_eq : (box36653_9_gram408_run8.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431)) = box36653_9_gram408_run16 := by decide +kernel

private def box36653_9_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram408_run16.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380))).map Grid.toRows)
private def box36653_9_gram408_run24 : Option (Grid 11) := box36653_9_gram408_run24Rows.map Grid.ofRows
private theorem box36653_9_gram408_run24_eq : (box36653_9_gram408_run16.bind (run row36653Orientation.signs 8 0x8460645065406430652054104310408640636052405154314380)) = box36653_9_gram408_run24 := by decide +kernel

private def box36653_9_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram408_run24.bind (run row36653Orientation.signs 5 0x84606450654064306520))).map Grid.toRows)
private def box36653_9_gram408_run32 : Option (Grid 11) := box36653_9_gram408_run32Rows.map Grid.ofRows
private theorem box36653_9_gram408_run32_eq : (box36653_9_gram408_run24.bind (run row36653Orientation.signs 5 0x84606450654064306520)) = box36653_9_gram408_run32 := by decide +kernel

private theorem box36653_9_gram408_run : box36653_9_gram406_right.bind (run row36653Orientation.signs 37 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a685408561846052405154803180815021506520) = box36653_9_gram408_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a685408561846052405154803180815021506520 box36653_9_gram408_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a6854085 box36653_9_gram408_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431 box36653_9_gram408_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x8460645065406430652054104310408640636052405154314380 box36653_9_gram408_run24_eq (box36653_9_gram408_run32_eq))))

def box36653_9_gram408 : Tree 11 := .close 37 0x8460645065406430652054104310408640636052405154314380652065a853a8a3644063a64360526431438065205320612031203210a685408561846052405154803180815021506520
private theorem box36653_9_gram408_checked : box36653_9_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram406_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram408_run (by decide +kernel)

def box36653_9_gram406 : Tree 11 := .split 7 0x605265a8a384a643438064304085 0 5 (160793880264098) box36653_9_gram407 box36653_9_gram408
private theorem box36653_9_gram406_checked : box36653_9_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram404_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram406_run box36653_9_gram406_left_eq box36653_9_gram406_right_eq box36653_9_gram407_checked box36653_9_gram408_checked

def box36653_9_gram404 : Tree 11 := .split 17 0x6520a64360524380652065a8a643605240515480438065a8a6434051548043804051 5 8 (-123071375937893) box36653_9_gram405 box36653_9_gram406
private theorem box36653_9_gram404_checked : box36653_9_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram403_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram404_run box36653_9_gram404_left_eq box36653_9_gram404_right_eq box36653_9_gram405_checked box36653_9_gram406_checked

private def box36653_9_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram403_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a64360524380408540516580))).map Grid.toRows)
private def box36653_9_gram409_run0 : Option (Grid 11) := box36653_9_gram409_run0Rows.map Grid.ofRows
private theorem box36653_9_gram409_run0_eq : (box36653_9_gram403_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a64360524380408540516580)) = box36653_9_gram409_run0 := by decide +kernel

private def box36653_9_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram409_run0.bind (run row36653Orientation.signs 6 0x408640636052405164306520))).map Grid.toRows)
private def box36653_9_gram409_run8 : Option (Grid 11) := box36653_9_gram409_run8Rows.map Grid.ofRows
private theorem box36653_9_gram409_run8_eq : (box36653_9_gram409_run0.bind (run row36653Orientation.signs 6 0x408640636052405164306520)) = box36653_9_gram409_run8 := by decide +kernel

private theorem box36653_9_gram409_run : box36653_9_gram403_right.bind (run row36653Orientation.signs 14 0x408640636052405164306520541065a8a64360524380408540516580) = box36653_9_gram409_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408640636052405164306520541065a8a64360524380408540516580 box36653_9_gram409_run0_eq (box36653_9_gram409_run8_eq)

def box36653_9_gram409 : Tree 11 := .close 14 0x408640636052405164306520541065a8a64360524380408540516580
private theorem box36653_9_gram409_checked : box36653_9_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram403_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram409_run (by decide +kernel)

def box36653_9_gram403 : Tree 11 := .split 1 0x4085 0 8 (123071375937892) box36653_9_gram404 box36653_9_gram409
private theorem box36653_9_gram403_checked : box36653_9_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram402_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram403_run box36653_9_gram403_left_eq box36653_9_gram403_right_eq box36653_9_gram404_checked box36653_9_gram409_checked

private def box36653_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram402_right.bind (run row36653Orientation.signs 8 0x60524051652053203120541060523260652032104085605240516580318081502150))).map Grid.toRows)
private def box36653_9_gram410_run0 : Option (Grid 11) := box36653_9_gram410_run0Rows.map Grid.ofRows
private theorem box36653_9_gram410_run0_eq : (box36653_9_gram402_right.bind (run row36653Orientation.signs 8 0x60524051652053203120541060523260652032104085605240516580318081502150)) = box36653_9_gram410_run0 := by decide +kernel

private def box36653_9_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram410_run0.bind (run row36653Orientation.signs 8 0x605240516520532031205410605232606520))).map Grid.toRows)
private def box36653_9_gram410_run8 : Option (Grid 11) := box36653_9_gram410_run8Rows.map Grid.ofRows
private theorem box36653_9_gram410_run8_eq : (box36653_9_gram410_run0.bind (run row36653Orientation.signs 8 0x605240516520532031205410605232606520)) = box36653_9_gram410_run8 := by decide +kernel

private def box36653_9_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram410_run8.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_9_gram410_run16 : Option (Grid 11) := box36653_9_gram410_run16Rows.map Grid.ofRows
private theorem box36653_9_gram410_run16_eq : (box36653_9_gram410_run8.bind (run row36653Orientation.signs 1 0x6052)) = box36653_9_gram410_run16 := by decide +kernel

private theorem box36653_9_gram410_run : box36653_9_gram402_right.bind (run row36653Orientation.signs 17 0x60524051652053203120541060523260652032104085605240516580318081502150) = box36653_9_gram410_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60524051652053203120541060523260652032104085605240516580318081502150 box36653_9_gram410_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x605240516520532031205410605232606520 box36653_9_gram410_run8_eq (box36653_9_gram410_run16_eq))

private def box36653_9_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram410_run16 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram410_left : Option (Grid 11) := box36653_9_gram410_leftRows.map Grid.ofRows
private theorem box36653_9_gram410_left_eq : splitChild? row36653Orientation.signs box36653_9_gram410_run16 0 0 0 8 (123071375937892) false = box36653_9_gram410_left := by decide +kernel

private def box36653_9_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram410_run16 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram410_right : Option (Grid 11) := box36653_9_gram410_rightRows.map Grid.ofRows
private theorem box36653_9_gram410_right_eq : splitChild? row36653Orientation.signs box36653_9_gram410_run16 0 0 0 8 (123071375937892) true = box36653_9_gram410_right := by decide +kernel

private def box36653_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram410_left.bind (run row36653Orientation.signs 8 0x546065406430652054104310408640636052405154806430652065a8a64360524051548043806520))).map Grid.toRows)
private def box36653_9_gram411_run0 : Option (Grid 11) := box36653_9_gram411_run0Rows.map Grid.ofRows
private theorem box36653_9_gram411_run0_eq : (box36653_9_gram410_left.bind (run row36653Orientation.signs 8 0x546065406430652054104310408640636052405154806430652065a8a64360524051548043806520)) = box36653_9_gram411_run0 := by decide +kernel

private def box36653_9_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram411_run0.bind (run row36653Orientation.signs 8 0x546065406430652054104310408640636052405154806430))).map Grid.toRows)
private def box36653_9_gram411_run8 : Option (Grid 11) := box36653_9_gram411_run8Rows.map Grid.ofRows
private theorem box36653_9_gram411_run8_eq : (box36653_9_gram411_run0.bind (run row36653Orientation.signs 8 0x546065406430652054104310408640636052405154806430)) = box36653_9_gram411_run8 := by decide +kernel

private def box36653_9_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram411_run8.bind (run row36653Orientation.signs 4 0x5460654064306520))).map Grid.toRows)
private def box36653_9_gram411_run16 : Option (Grid 11) := box36653_9_gram411_run16Rows.map Grid.ofRows
private theorem box36653_9_gram411_run16_eq : (box36653_9_gram411_run8.bind (run row36653Orientation.signs 4 0x5460654064306520)) = box36653_9_gram411_run16 := by decide +kernel

private theorem box36653_9_gram411_run : box36653_9_gram410_left.bind (run row36653Orientation.signs 20 0x546065406430652054104310408640636052405154806430652065a8a64360524051548043806520) = box36653_9_gram411_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x546065406430652054104310408640636052405154806430652065a8a64360524051548043806520 box36653_9_gram411_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x546065406430652054104310408640636052405154806430 box36653_9_gram411_run8_eq (box36653_9_gram411_run16_eq))

def box36653_9_gram411 : Tree 11 := .close 20 0x546065406430652054104310408640636052405154806430652065a8a64360524051548043806520
private theorem box36653_9_gram411_checked : box36653_9_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram410_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram411_run (by decide +kernel)

private def box36653_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram410_right.bind (run row36653Orientation.signs 8 0x6140643061204086408561846453605240516580548043805360815081306520))).map Grid.toRows)
private def box36653_9_gram412_run0 : Option (Grid 11) := box36653_9_gram412_run0Rows.map Grid.ofRows
private theorem box36653_9_gram412_run0_eq : (box36653_9_gram410_right.bind (run row36653Orientation.signs 8 0x6140643061204086408561846453605240516580548043805360815081306520)) = box36653_9_gram412_run0 := by decide +kernel

private def box36653_9_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram412_run0.bind (run row36653Orientation.signs 8 0x61406430612040864085618464536052))).map Grid.toRows)
private def box36653_9_gram412_run8 : Option (Grid 11) := box36653_9_gram412_run8Rows.map Grid.ofRows
private theorem box36653_9_gram412_run8_eq : (box36653_9_gram412_run0.bind (run row36653Orientation.signs 8 0x61406430612040864085618464536052)) = box36653_9_gram412_run8 := by decide +kernel

private theorem box36653_9_gram412_run : box36653_9_gram410_right.bind (run row36653Orientation.signs 16 0x6140643061204086408561846453605240516580548043805360815081306520) = box36653_9_gram412_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6140643061204086408561846453605240516580548043805360815081306520 box36653_9_gram412_run0_eq (box36653_9_gram412_run8_eq)

def box36653_9_gram412 : Tree 11 := .close 16 0x6140643061204086408561846453605240516580548043805360815081306520
private theorem box36653_9_gram412_checked : box36653_9_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram410_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram412_run (by decide +kernel)

def box36653_9_gram410 : Tree 11 := .split 17 0x60524051652053203120541060523260652032104085605240516580318081502150 0 8 (123071375937892) box36653_9_gram411 box36653_9_gram412
private theorem box36653_9_gram410_checked : box36653_9_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram402_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram410_run box36653_9_gram410_left_eq box36653_9_gram410_right_eq box36653_9_gram411_checked box36653_9_gram412_checked

def box36653_9_gram402 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram403 box36653_9_gram410
private theorem box36653_9_gram402_checked : box36653_9_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram400_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram402_run box36653_9_gram402_left_eq box36653_9_gram402_right_eq box36653_9_gram403_checked box36653_9_gram410_checked

def box36653_9_gram400 : Tree 11 := .split 0 0x0 5 8 (-148219712155364) box36653_9_gram401 box36653_9_gram402
private theorem box36653_9_gram400_checked : box36653_9_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram399_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram400_run box36653_9_gram400_left_eq box36653_9_gram400_right_eq box36653_9_gram401_checked box36653_9_gram402_checked

private def box36653_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram399_right.bind (run row36653Orientation.signs 8 0x504154606430652060524051652054104085506260526580))).map Grid.toRows)
private def box36653_9_gram413_run0 : Option (Grid 11) := box36653_9_gram413_run0Rows.map Grid.ofRows
private theorem box36653_9_gram413_run0_eq : (box36653_9_gram399_right.bind (run row36653Orientation.signs 8 0x504154606430652060524051652054104085506260526580)) = box36653_9_gram413_run0 := by decide +kernel

private def box36653_9_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram413_run0.bind (run row36653Orientation.signs 4 0x5041546064306520))).map Grid.toRows)
private def box36653_9_gram413_run8 : Option (Grid 11) := box36653_9_gram413_run8Rows.map Grid.ofRows
private theorem box36653_9_gram413_run8_eq : (box36653_9_gram413_run0.bind (run row36653Orientation.signs 4 0x5041546064306520)) = box36653_9_gram413_run8 := by decide +kernel

private theorem box36653_9_gram413_run : box36653_9_gram399_right.bind (run row36653Orientation.signs 12 0x504154606430652060524051652054104085506260526580) = box36653_9_gram413_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x504154606430652060524051652054104085506260526580 box36653_9_gram413_run0_eq (box36653_9_gram413_run8_eq)

def box36653_9_gram413 : Tree 11 := .close 12 0x504154606430652060524051652054104085506260526580
private theorem box36653_9_gram413_checked : box36653_9_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram399_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram413_run (by decide +kernel)

def box36653_9_gram399 : Tree 11 := .split 0 0x0 0 8 (148219712155363) box36653_9_gram400 box36653_9_gram413
theorem box36653_9_gram399_checked : box36653_9_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram351_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram399_run box36653_9_gram399_left_eq box36653_9_gram399_right_eq box36653_9_gram400_checked box36653_9_gram413_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
