module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_10_gram341_run : box36653_10_gram323_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram323_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram323_right

private def box36653_10_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram323_right 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram341_left : Option (Grid 11) := box36653_10_gram341_leftRows.map Grid.ofRows
private theorem box36653_10_gram341_left_eq : splitChild? row36653Orientation.signs box36653_10_gram323_right 0 0 5 8 (-48642364048421) false = box36653_10_gram341_left := by decide +kernel

private def box36653_10_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram323_right 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram341_right : Option (Grid 11) := box36653_10_gram341_rightRows.map Grid.ofRows
private theorem box36653_10_gram341_right_eq : splitChild? row36653Orientation.signs box36653_10_gram323_right 0 0 5 8 (-48642364048421) true = box36653_10_gram341_right := by decide +kernel

private theorem box36653_10_gram342_run : box36653_10_gram341_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram341_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram341_left

private def box36653_10_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram341_left 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram342_left : Option (Grid 11) := box36653_10_gram342_leftRows.map Grid.ofRows
private theorem box36653_10_gram342_left_eq : splitChild? row36653Orientation.signs box36653_10_gram341_left 0 0 0 5 (173895602054986) false = box36653_10_gram342_left := by decide +kernel

private def box36653_10_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram341_left 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram342_right : Option (Grid 11) := box36653_10_gram342_rightRows.map Grid.ofRows
private theorem box36653_10_gram342_right_eq : splitChild? row36653Orientation.signs box36653_10_gram341_left 0 0 0 5 (173895602054986) true = box36653_10_gram342_right := by decide +kernel

private def box36653_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram342_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram343_run0 : Option (Grid 11) := box36653_10_gram343_run0Rows.map Grid.ofRows
private theorem box36653_10_gram343_run0_eq : (box36653_10_gram342_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram343_run0 := by decide +kernel

private theorem box36653_10_gram343_run : box36653_10_gram342_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram343_run0 :=
  box36653_10_gram343_run0_eq

private def box36653_10_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram343_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram343_left : Option (Grid 11) := box36653_10_gram343_leftRows.map Grid.ofRows
private theorem box36653_10_gram343_left_eq : splitChild? row36653Orientation.signs box36653_10_gram343_run0 0 0 0 8 (73693011649733) false = box36653_10_gram343_left := by decide +kernel

private def box36653_10_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram343_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram343_right : Option (Grid 11) := box36653_10_gram343_rightRows.map Grid.ofRows
private theorem box36653_10_gram343_right_eq : splitChild? row36653Orientation.signs box36653_10_gram343_run0 0 0 0 8 (73693011649733) true = box36653_10_gram343_right := by decide +kernel

private def box36653_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram343_left.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_10_gram344_run0 : Option (Grid 11) := box36653_10_gram344_run0Rows.map Grid.ofRows
private theorem box36653_10_gram344_run0_eq : (box36653_10_gram343_left.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_10_gram344_run0 := by decide +kernel

private theorem box36653_10_gram344_run : box36653_10_gram343_left.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_10_gram344_run0 :=
  box36653_10_gram344_run0_eq

private def box36653_10_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram344_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram344_left : Option (Grid 11) := box36653_10_gram344_leftRows.map Grid.ofRows
private theorem box36653_10_gram344_left_eq : splitChild? row36653Orientation.signs box36653_10_gram344_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram344_left := by decide +kernel

private def box36653_10_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram344_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram344_right : Option (Grid 11) := box36653_10_gram344_rightRows.map Grid.ofRows
private theorem box36653_10_gram344_right_eq : splitChild? row36653Orientation.signs box36653_10_gram344_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram344_right := by decide +kernel

private theorem box36653_10_gram345_run : box36653_10_gram344_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram344_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram344_left

private def box36653_10_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram344_left 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram345_left : Option (Grid 11) := box36653_10_gram345_leftRows.map Grid.ofRows
private theorem box36653_10_gram345_left_eq : splitChild? row36653Orientation.signs box36653_10_gram344_left 0 0 0 5 (161370278254329) false = box36653_10_gram345_left := by decide +kernel

private def box36653_10_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram344_left 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram345_right : Option (Grid 11) := box36653_10_gram345_rightRows.map Grid.ofRows
private theorem box36653_10_gram345_right_eq : splitChild? row36653Orientation.signs box36653_10_gram344_left 0 0 0 5 (161370278254329) true = box36653_10_gram345_right := by decide +kernel

private def box36653_10_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram345_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_10_gram346_run0 : Option (Grid 11) := box36653_10_gram346_run0Rows.map Grid.ofRows
private theorem box36653_10_gram346_run0_eq : (box36653_10_gram345_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_10_gram346_run0 := by decide +kernel

private theorem box36653_10_gram346_run : box36653_10_gram345_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_10_gram346_run0 :=
  box36653_10_gram346_run0_eq

def box36653_10_gram346 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_10_gram346_checked : box36653_10_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram345_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram346_run (by decide +kernel)

private def box36653_10_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram345_right.bind (run row36653Orientation.signs 8 0x61846453653261323250612053a8a36543803210a6856582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram347_run0 : Option (Grid 11) := box36653_10_gram347_run0Rows.map Grid.ofRows
private theorem box36653_10_gram347_run0_eq : (box36653_10_gram345_right.bind (run row36653Orientation.signs 8 0x61846453653261323250612053a8a36543803210a6856582408153803180825081502150)) = box36653_10_gram347_run0 := by decide +kernel

private def box36653_10_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram347_run0.bind (run row36653Orientation.signs 8 0x61846453653261323250612053a8a36543803210))).map Grid.toRows)
private def box36653_10_gram347_run8 : Option (Grid 11) := box36653_10_gram347_run8Rows.map Grid.ofRows
private theorem box36653_10_gram347_run8_eq : (box36653_10_gram347_run0.bind (run row36653Orientation.signs 8 0x61846453653261323250612053a8a36543803210)) = box36653_10_gram347_run8 := by decide +kernel

private def box36653_10_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram347_run8.bind (run row36653Orientation.signs 2 0x61846453))).map Grid.toRows)
private def box36653_10_gram347_run16 : Option (Grid 11) := box36653_10_gram347_run16Rows.map Grid.ofRows
private theorem box36653_10_gram347_run16_eq : (box36653_10_gram347_run8.bind (run row36653Orientation.signs 2 0x61846453)) = box36653_10_gram347_run16 := by decide +kernel

private theorem box36653_10_gram347_run : box36653_10_gram345_right.bind (run row36653Orientation.signs 18 0x61846453653261323250612053a8a36543803210a6856582408153803180825081502150) = box36653_10_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x61846453653261323250612053a8a36543803210a6856582408153803180825081502150 box36653_10_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x61846453653261323250612053a8a36543803210 box36653_10_gram347_run8_eq (box36653_10_gram347_run16_eq))

def box36653_10_gram347 : Tree 11 := .close 18 0x61846453653261323250612053a8a36543803210a6856582408153803180825081502150
private theorem box36653_10_gram347_checked : box36653_10_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram345_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram347_run (by decide +kernel)

def box36653_10_gram345 : Tree 11 := .split 0 0x0 0 5 (161370278254329) box36653_10_gram346 box36653_10_gram347
private theorem box36653_10_gram345_checked : box36653_10_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram344_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram345_run box36653_10_gram345_left_eq box36653_10_gram345_right_eq box36653_10_gram346_checked box36653_10_gram347_checked

private def box36653_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram344_right.bind (run row36653Orientation.signs 8 0x5042405154204263645343803240421053a84286a384645340515480438065824051548053808250))).map Grid.toRows)
private def box36653_10_gram348_run0 : Option (Grid 11) := box36653_10_gram348_run0Rows.map Grid.ofRows
private theorem box36653_10_gram348_run0_eq : (box36653_10_gram344_right.bind (run row36653Orientation.signs 8 0x5042405154204263645343803240421053a84286a384645340515480438065824051548053808250)) = box36653_10_gram348_run0 := by decide +kernel

private def box36653_10_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram348_run0.bind (run row36653Orientation.signs 8 0x5042405154204263645343803240421053a84286a3846453))).map Grid.toRows)
private def box36653_10_gram348_run8 : Option (Grid 11) := box36653_10_gram348_run8Rows.map Grid.ofRows
private theorem box36653_10_gram348_run8_eq : (box36653_10_gram348_run0.bind (run row36653Orientation.signs 8 0x5042405154204263645343803240421053a84286a3846453)) = box36653_10_gram348_run8 := by decide +kernel

private def box36653_10_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram348_run8.bind (run row36653Orientation.signs 4 0x5042405154204263))).map Grid.toRows)
private def box36653_10_gram348_run16 : Option (Grid 11) := box36653_10_gram348_run16Rows.map Grid.ofRows
private theorem box36653_10_gram348_run16_eq : (box36653_10_gram348_run8.bind (run row36653Orientation.signs 4 0x5042405154204263)) = box36653_10_gram348_run16 := by decide +kernel

private theorem box36653_10_gram348_run : box36653_10_gram344_right.bind (run row36653Orientation.signs 20 0x5042405154204263645343803240421053a84286a384645340515480438065824051548053808250) = box36653_10_gram348_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5042405154204263645343803240421053a84286a384645340515480438065824051548053808250 box36653_10_gram348_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5042405154204263645343803240421053a84286a3846453 box36653_10_gram348_run8_eq (box36653_10_gram348_run16_eq))

def box36653_10_gram348 : Tree 11 := .close 20 0x5042405154204263645343803240421053a84286a384645340515480438065824051548053808250
private theorem box36653_10_gram348_checked : box36653_10_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram344_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram348_run (by decide +kernel)

def box36653_10_gram344 : Tree 11 := .split 4 0x4051531031808150 5 8 (-73693011649734) box36653_10_gram345 box36653_10_gram348
private theorem box36653_10_gram344_checked : box36653_10_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram343_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram344_run box36653_10_gram344_left_eq box36653_10_gram344_right_eq box36653_10_gram345_checked box36653_10_gram348_checked

private def box36653_10_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram343_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_10_gram349_run0 : Option (Grid 11) := box36653_10_gram349_run0Rows.map Grid.ofRows
private theorem box36653_10_gram349_run0_eq : (box36653_10_gram343_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_10_gram349_run0 := by decide +kernel

private theorem box36653_10_gram349_run : box36653_10_gram343_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_10_gram349_run0 :=
  box36653_10_gram349_run0_eq

private def box36653_10_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram349_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram349_left : Option (Grid 11) := box36653_10_gram349_leftRows.map Grid.ofRows
private theorem box36653_10_gram349_left_eq : splitChild? row36653Orientation.signs box36653_10_gram349_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram349_left := by decide +kernel

private def box36653_10_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram349_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram349_right : Option (Grid 11) := box36653_10_gram349_rightRows.map Grid.ofRows
private theorem box36653_10_gram349_right_eq : splitChild? row36653Orientation.signs box36653_10_gram349_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram349_right := by decide +kernel

private def box36653_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram349_left.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram350_run0 : Option (Grid 11) := box36653_10_gram350_run0Rows.map Grid.ofRows
private theorem box36653_10_gram350_run0_eq : (box36653_10_gram349_left.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram350_run0 := by decide +kernel

private theorem box36653_10_gram350_run : box36653_10_gram349_left.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram350_run0 :=
  box36653_10_gram350_run0_eq

private def box36653_10_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram350_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram350_left : Option (Grid 11) := box36653_10_gram350_leftRows.map Grid.ofRows
private theorem box36653_10_gram350_left_eq : splitChild? row36653Orientation.signs box36653_10_gram350_run0 0 0 0 8 (86218335450390) false = box36653_10_gram350_left := by decide +kernel

private def box36653_10_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram350_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram350_right : Option (Grid 11) := box36653_10_gram350_rightRows.map Grid.ofRows
private theorem box36653_10_gram350_right_eq : splitChild? row36653Orientation.signs box36653_10_gram350_run0 0 0 0 8 (86218335450390) true = box36653_10_gram350_right := by decide +kernel

private def box36653_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram350_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a28543808250))).map Grid.toRows)
private def box36653_10_gram351_run0 : Option (Grid 11) := box36653_10_gram351_run0Rows.map Grid.ofRows
private theorem box36653_10_gram351_run0_eq : (box36653_10_gram350_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a28543808250)) = box36653_10_gram351_run0 := by decide +kernel

private def box36653_10_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram351_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_10_gram351_run8 : Option (Grid 11) := box36653_10_gram351_run8Rows.map Grid.ofRows
private theorem box36653_10_gram351_run8_eq : (box36653_10_gram351_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_10_gram351_run8 := by decide +kernel

private theorem box36653_10_gram351_run : box36653_10_gram350_left.bind (run row36653Orientation.signs 9 0x80a5a083a340a085a083a052a28543808250) = box36653_10_gram351_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a083a340a085a083a052a28543808250 box36653_10_gram351_run0_eq (box36653_10_gram351_run8_eq)

def box36653_10_gram351 : Tree 11 := .close 9 0x80a5a083a340a085a083a052a28543808250
private theorem box36653_10_gram351_checked : box36653_10_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram350_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram351_run (by decide +kernel)

private def box36653_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram350_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210))).map Grid.toRows)
private def box36653_10_gram352_run0 : Option (Grid 11) := box36653_10_gram352_run0Rows.map Grid.ofRows
private theorem box36653_10_gram352_run0_eq : (box36653_10_gram350_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210)) = box36653_10_gram352_run0 := by decide +kernel

private theorem box36653_10_gram352_run : box36653_10_gram350_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210) = box36653_10_gram352_run0 :=
  box36653_10_gram352_run0_eq

private def box36653_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram352_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram352_left : Option (Grid 11) := box36653_10_gram352_leftRows.map Grid.ofRows
private theorem box36653_10_gram352_left_eq : splitChild? row36653Orientation.signs box36653_10_gram352_run0 0 0 0 5 (161370278254329) false = box36653_10_gram352_left := by decide +kernel

private def box36653_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram352_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram352_right : Option (Grid 11) := box36653_10_gram352_rightRows.map Grid.ofRows
private theorem box36653_10_gram352_right_eq : splitChild? row36653Orientation.signs box36653_10_gram352_run0 0 0 0 5 (161370278254329) true = box36653_10_gram352_right := by decide +kernel

private def box36653_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram352_left.bind (run row36653Orientation.signs 8 0x3241432143803210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram353_run0 : Option (Grid 11) := box36653_10_gram353_run0Rows.map Grid.ofRows
private theorem box36653_10_gram353_run0_eq : (box36653_10_gram352_left.bind (run row36653Orientation.signs 8 0x3241432143803210428664536582408153803180825081502150)) = box36653_10_gram353_run0 := by decide +kernel

private def box36653_10_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram353_run0.bind (run row36653Orientation.signs 5 0x32414321438032104286))).map Grid.toRows)
private def box36653_10_gram353_run8 : Option (Grid 11) := box36653_10_gram353_run8Rows.map Grid.ofRows
private theorem box36653_10_gram353_run8_eq : (box36653_10_gram353_run0.bind (run row36653Orientation.signs 5 0x32414321438032104286)) = box36653_10_gram353_run8 := by decide +kernel

private theorem box36653_10_gram353_run : box36653_10_gram352_left.bind (run row36653Orientation.signs 13 0x3241432143803210428664536582408153803180825081502150) = box36653_10_gram353_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3241432143803210428664536582408153803180825081502150 box36653_10_gram353_run0_eq (box36653_10_gram353_run8_eq)

def box36653_10_gram353 : Tree 11 := .close 13 0x3241432143803210428664536582408153803180825081502150
private theorem box36653_10_gram353_checked : box36653_10_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram352_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram353_run (by decide +kernel)

private def box36653_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram352_right.bind (run row36653Orientation.signs 8 0x81438162314261323241432143806120321042866184645365824081423153803180825081502150))).map Grid.toRows)
private def box36653_10_gram354_run0 : Option (Grid 11) := box36653_10_gram354_run0Rows.map Grid.ofRows
private theorem box36653_10_gram354_run0_eq : (box36653_10_gram352_right.bind (run row36653Orientation.signs 8 0x81438162314261323241432143806120321042866184645365824081423153803180825081502150)) = box36653_10_gram354_run0 := by decide +kernel

private def box36653_10_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram354_run0.bind (run row36653Orientation.signs 8 0x814381623142613232414321438061203210428661846453))).map Grid.toRows)
private def box36653_10_gram354_run8 : Option (Grid 11) := box36653_10_gram354_run8Rows.map Grid.ofRows
private theorem box36653_10_gram354_run8_eq : (box36653_10_gram354_run0.bind (run row36653Orientation.signs 8 0x814381623142613232414321438061203210428661846453)) = box36653_10_gram354_run8 := by decide +kernel

private def box36653_10_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram354_run8.bind (run row36653Orientation.signs 4 0x8143816231426132))).map Grid.toRows)
private def box36653_10_gram354_run16 : Option (Grid 11) := box36653_10_gram354_run16Rows.map Grid.ofRows
private theorem box36653_10_gram354_run16_eq : (box36653_10_gram354_run8.bind (run row36653Orientation.signs 4 0x8143816231426132)) = box36653_10_gram354_run16 := by decide +kernel

private theorem box36653_10_gram354_run : box36653_10_gram352_right.bind (run row36653Orientation.signs 20 0x81438162314261323241432143806120321042866184645365824081423153803180825081502150) = box36653_10_gram354_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x81438162314261323241432143806120321042866184645365824081423153803180825081502150 box36653_10_gram354_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x814381623142613232414321438061203210428661846453 box36653_10_gram354_run8_eq (box36653_10_gram354_run16_eq))

def box36653_10_gram354 : Tree 11 := .close 20 0x81438162314261323241432143806120321042866184645365824081423153803180825081502150
private theorem box36653_10_gram354_checked : box36653_10_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram352_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram354_run (by decide +kernel)

def box36653_10_gram352 : Tree 11 := .split 4 0x53a8a38443804210 0 5 (161370278254329) box36653_10_gram353 box36653_10_gram354
private theorem box36653_10_gram352_checked : box36653_10_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram350_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram352_run box36653_10_gram352_left_eq box36653_10_gram352_right_eq box36653_10_gram353_checked box36653_10_gram354_checked

def box36653_10_gram350 : Tree 11 := .split 1 0x4051 0 8 (86218335450390) box36653_10_gram351 box36653_10_gram352
private theorem box36653_10_gram350_checked : box36653_10_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram349_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram350_run box36653_10_gram350_left_eq box36653_10_gram350_right_eq box36653_10_gram351_checked box36653_10_gram352_checked

private def box36653_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram349_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_10_gram355_run0 : Option (Grid 11) := box36653_10_gram355_run0Rows.map Grid.ofRows
private theorem box36653_10_gram355_run0_eq : (box36653_10_gram349_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_10_gram355_run0 := by decide +kernel

private theorem box36653_10_gram355_run : box36653_10_gram349_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_10_gram355_run0 :=
  box36653_10_gram355_run0_eq

private def box36653_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram355_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram355_left : Option (Grid 11) := box36653_10_gram355_leftRows.map Grid.ofRows
private theorem box36653_10_gram355_left_eq : splitChild? row36653Orientation.signs box36653_10_gram355_run0 0 0 0 8 (86218335450390) false = box36653_10_gram355_left := by decide +kernel

private def box36653_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram355_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram355_right : Option (Grid 11) := box36653_10_gram355_rightRows.map Grid.ofRows
private theorem box36653_10_gram355_right_eq : splitChild? row36653Orientation.signs box36653_10_gram355_run0 0 0 0 8 (86218335450390) true = box36653_10_gram355_right := by decide +kernel

private def box36653_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram355_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380))).map Grid.toRows)
private def box36653_10_gram356_run0 : Option (Grid 11) := box36653_10_gram356_run0Rows.map Grid.ofRows
private theorem box36653_10_gram356_run0_eq : (box36653_10_gram355_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380)) = box36653_10_gram356_run0 := by decide +kernel

private theorem box36653_10_gram356_run : box36653_10_gram355_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380) = box36653_10_gram356_run0 :=
  box36653_10_gram356_run0_eq

def box36653_10_gram356 : Tree 11 := .close 7 0x80a5a083a340a085405154804380
private theorem box36653_10_gram356_checked : box36653_10_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram355_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram356_run (by decide +kernel)

private def box36653_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram355_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150))).map Grid.toRows)
private def box36653_10_gram357_run0 : Option (Grid 11) := box36653_10_gram357_run0Rows.map Grid.ofRows
private theorem box36653_10_gram357_run0_eq : (box36653_10_gram355_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150)) = box36653_10_gram357_run0 := by decide +kernel

private theorem box36653_10_gram357_run : box36653_10_gram355_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150) = box36653_10_gram357_run0 :=
  box36653_10_gram357_run0_eq

private def box36653_10_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram357_run0 0 0 0 5 (161370278254329) false).map Grid.toRows)
private def box36653_10_gram357_left : Option (Grid 11) := box36653_10_gram357_leftRows.map Grid.ofRows
private theorem box36653_10_gram357_left_eq : splitChild? row36653Orientation.signs box36653_10_gram357_run0 0 0 0 5 (161370278254329) false = box36653_10_gram357_left := by decide +kernel

private def box36653_10_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram357_run0 0 0 0 5 (161370278254329) true).map Grid.toRows)
private def box36653_10_gram357_right : Option (Grid 11) := box36653_10_gram357_rightRows.map Grid.ofRows
private theorem box36653_10_gram357_right_eq : splitChild? row36653Orientation.signs box36653_10_gram357_run0 0 0 0 5 (161370278254329) true = box36653_10_gram357_right := by decide +kernel

private def box36653_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram357_left.bind (run row36653Orientation.signs 8 0x432132104286645365823180825081502150))).map Grid.toRows)
private def box36653_10_gram358_run0 : Option (Grid 11) := box36653_10_gram358_run0Rows.map Grid.ofRows
private theorem box36653_10_gram358_run0_eq : (box36653_10_gram357_left.bind (run row36653Orientation.signs 8 0x432132104286645365823180825081502150)) = box36653_10_gram358_run0 := by decide +kernel

private def box36653_10_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram358_run0.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_10_gram358_run8 : Option (Grid 11) := box36653_10_gram358_run8Rows.map Grid.ofRows
private theorem box36653_10_gram358_run8_eq : (box36653_10_gram358_run0.bind (run row36653Orientation.signs 1 0x4321)) = box36653_10_gram358_run8 := by decide +kernel

private theorem box36653_10_gram358_run : box36653_10_gram357_left.bind (run row36653Orientation.signs 9 0x432132104286645365823180825081502150) = box36653_10_gram358_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x432132104286645365823180825081502150 box36653_10_gram358_run0_eq (box36653_10_gram358_run8_eq)

def box36653_10_gram358 : Tree 11 := .close 9 0x432132104286645365823180825081502150
private theorem box36653_10_gram358_checked : box36653_10_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram357_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram358_run (by decide +kernel)

private def box36653_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram357_right.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram359_run0 : Option (Grid 11) := box36653_10_gram359_run0Rows.map Grid.ofRows
private theorem box36653_10_gram359_run0_eq : (box36653_10_gram357_right.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153803180825081502150)) = box36653_10_gram359_run0 := by decide +kernel

private def box36653_10_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram359_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286))).map Grid.toRows)
private def box36653_10_gram359_run8 : Option (Grid 11) := box36653_10_gram359_run8Rows.map Grid.ofRows
private theorem box36653_10_gram359_run8_eq : (box36653_10_gram359_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286)) = box36653_10_gram359_run8 := by decide +kernel

private theorem box36653_10_gram359_run : box36653_10_gram357_right.bind (run row36653Orientation.signs 13 0x4321438032403210428664536582408153803180825081502150) = box36653_10_gram359_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032403210428664536582408153803180825081502150 box36653_10_gram359_run0_eq (box36653_10_gram359_run8_eq)

def box36653_10_gram359 : Tree 11 := .close 13 0x4321438032403210428664536582408153803180825081502150
private theorem box36653_10_gram359_checked : box36653_10_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram357_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram359_run (by decide +kernel)

def box36653_10_gram357 : Tree 11 := .split 6 0x53a8a3844380421040818150 0 5 (161370278254329) box36653_10_gram358 box36653_10_gram359
private theorem box36653_10_gram357_checked : box36653_10_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram355_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram357_run box36653_10_gram357_left_eq box36653_10_gram357_right_eq box36653_10_gram358_checked box36653_10_gram359_checked

def box36653_10_gram355 : Tree 11 := .split 4 0x4051a052a2858250 0 8 (86218335450390) box36653_10_gram356 box36653_10_gram357
private theorem box36653_10_gram355_checked : box36653_10_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram349_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram355_run box36653_10_gram355_left_eq box36653_10_gram355_right_eq box36653_10_gram356_checked box36653_10_gram357_checked

def box36653_10_gram349 : Tree 11 := .split 3 0x531031808150 5 8 (-73693011649734) box36653_10_gram350 box36653_10_gram355
private theorem box36653_10_gram349_checked : box36653_10_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram343_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram349_run box36653_10_gram349_left_eq box36653_10_gram349_right_eq box36653_10_gram350_checked box36653_10_gram355_checked

def box36653_10_gram343 : Tree 11 := .split 1 0x2150 0 8 (73693011649733) box36653_10_gram344 box36653_10_gram349
private theorem box36653_10_gram343_checked : box36653_10_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram343_run box36653_10_gram343_left_eq box36653_10_gram343_right_eq box36653_10_gram344_checked box36653_10_gram349_checked

private theorem box36653_10_gram360_run : box36653_10_gram342_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram342_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram342_right

private def box36653_10_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram342_right 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram360_left : Option (Grid 11) := box36653_10_gram360_leftRows.map Grid.ofRows
private theorem box36653_10_gram360_left_eq : splitChild? row36653Orientation.signs box36653_10_gram342_right 0 0 0 8 (73693011649733) false = box36653_10_gram360_left := by decide +kernel

private def box36653_10_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram342_right 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram360_right : Option (Grid 11) := box36653_10_gram360_rightRows.map Grid.ofRows
private theorem box36653_10_gram360_right_eq : splitChild? row36653Orientation.signs box36653_10_gram342_right 0 0 0 8 (73693011649733) true = box36653_10_gram360_right := by decide +kernel

private def box36653_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram360_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_10_gram361_run0 : Option (Grid 11) := box36653_10_gram361_run0Rows.map Grid.ofRows
private theorem box36653_10_gram361_run0_eq : (box36653_10_gram360_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_10_gram361_run0 := by decide +kernel

private theorem box36653_10_gram361_run : box36653_10_gram360_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_10_gram361_run0 :=
  box36653_10_gram361_run0_eq

private def box36653_10_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram361_run0 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram361_left : Option (Grid 11) := box36653_10_gram361_leftRows.map Grid.ofRows
private theorem box36653_10_gram361_left_eq : splitChild? row36653Orientation.signs box36653_10_gram361_run0 0 0 5 8 (-73693011649734) false = box36653_10_gram361_left := by decide +kernel

private def box36653_10_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram361_run0 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram361_right : Option (Grid 11) := box36653_10_gram361_rightRows.map Grid.ofRows
private theorem box36653_10_gram361_right_eq : splitChild? row36653Orientation.signs box36653_10_gram361_run0 0 0 5 8 (-73693011649734) true = box36653_10_gram361_right := by decide +kernel

private theorem box36653_10_gram362_run : box36653_10_gram361_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram361_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram361_left

private def box36653_10_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram361_left 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram362_left : Option (Grid 11) := box36653_10_gram362_leftRows.map Grid.ofRows
private theorem box36653_10_gram362_left_eq : splitChild? row36653Orientation.signs box36653_10_gram361_left 0 0 0 5 (186420925855643) false = box36653_10_gram362_left := by decide +kernel

private def box36653_10_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram361_left 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram362_right : Option (Grid 11) := box36653_10_gram362_rightRows.map Grid.ofRows
private theorem box36653_10_gram362_right_eq : splitChild? row36653Orientation.signs box36653_10_gram361_left 0 0 0 5 (186420925855643) true = box36653_10_gram362_right := by decide +kernel

private def box36653_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram362_left.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a28565824081538031808250815021505310))).map Grid.toRows)
private def box36653_10_gram363_run0 : Option (Grid 11) := box36653_10_gram363_run0Rows.map Grid.ofRows
private theorem box36653_10_gram363_run0_eq : (box36653_10_gram362_left.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a28565824081538031808250815021505310)) = box36653_10_gram363_run0 := by decide +kernel

private def box36653_10_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram363_run0.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a285))).map Grid.toRows)
private def box36653_10_gram363_run8 : Option (Grid 11) := box36653_10_gram363_run8Rows.map Grid.ofRows
private theorem box36653_10_gram363_run8_eq : (box36653_10_gram363_run0.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a285)) = box36653_10_gram363_run8 := by decide +kernel

private def box36653_10_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram363_run8.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0))).map Grid.toRows)
private def box36653_10_gram363_run16 : Option (Grid 11) := box36653_10_gram363_run16Rows.map Grid.ofRows
private theorem box36653_10_gram363_run16_eq : (box36653_10_gram363_run8.bind (run row36653Orientation.signs 8 0x50212130312031623261612060a4618464a0)) = box36653_10_gram363_run16 := by decide +kernel

private def box36653_10_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram363_run16.bind (run row36653Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36653_10_gram363_run24 : Option (Grid 11) := box36653_10_gram363_run24Rows.map Grid.ofRows
private theorem box36653_10_gram363_run24_eq : (box36653_10_gram363_run16.bind (run row36653Orientation.signs 1 0x5021)) = box36653_10_gram363_run24 := by decide +kernel

private theorem box36653_10_gram363_run : box36653_10_gram362_left.bind (run row36653Orientation.signs 25 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a28565824081538031808250815021505310) = box36653_10_gram363_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a28565824081538031808250815021505310 box36653_10_gram363_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a285 box36653_10_gram363_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x50212130312031623261612060a4618464a0 box36653_10_gram363_run16_eq (box36653_10_gram363_run24_eq)))

def box36653_10_gram363 : Tree 11 := .close 25 0x50212130312031623261612060a4618464a0a083a085a365a05260523210a685a28565824081538031808250815021505310
private theorem box36653_10_gram363_checked : box36653_10_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram362_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram363_run (by decide +kernel)

private def box36653_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram362_right.bind (run row36653Orientation.signs 5 0x4051a052a28582502150))).map Grid.toRows)
private def box36653_10_gram364_run0 : Option (Grid 11) := box36653_10_gram364_run0Rows.map Grid.ofRows
private theorem box36653_10_gram364_run0_eq : (box36653_10_gram362_right.bind (run row36653Orientation.signs 5 0x4051a052a28582502150)) = box36653_10_gram364_run0 := by decide +kernel

private theorem box36653_10_gram364_run : box36653_10_gram362_right.bind (run row36653Orientation.signs 5 0x4051a052a28582502150) = box36653_10_gram364_run0 :=
  box36653_10_gram364_run0_eq

private def box36653_10_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram364_run0 0 0 0 8 (61167687849076) false).map Grid.toRows)
private def box36653_10_gram364_left : Option (Grid 11) := box36653_10_gram364_leftRows.map Grid.ofRows
private theorem box36653_10_gram364_left_eq : splitChild? row36653Orientation.signs box36653_10_gram364_run0 0 0 0 8 (61167687849076) false = box36653_10_gram364_left := by decide +kernel

private def box36653_10_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram364_run0 0 0 0 8 (61167687849076) true).map Grid.toRows)
private def box36653_10_gram364_right : Option (Grid 11) := box36653_10_gram364_rightRows.map Grid.ofRows
private theorem box36653_10_gram364_right_eq : splitChild? row36653Orientation.signs box36653_10_gram364_run0 0 0 0 8 (61167687849076) true = box36653_10_gram364_right := by decide +kernel

private def box36653_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram364_left.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0438061203210a685a08561846453658260324081538043803280318082508150))).map Grid.toRows)
private def box36653_10_gram365_run0 : Option (Grid 11) := box36653_10_gram365_run0Rows.map Grid.ofRows
private theorem box36653_10_gram365_run0_eq : (box36653_10_gram364_left.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0438061203210a685a08561846453658260324081538043803280318082508150)) = box36653_10_gram365_run0 := by decide +kernel

private def box36653_10_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram365_run0.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0438061203210a685a085618464536582))).map Grid.toRows)
private def box36653_10_gram365_run8 : Option (Grid 11) := box36653_10_gram365_run8Rows.map Grid.ofRows
private theorem box36653_10_gram365_run8_eq : (box36653_10_gram365_run0.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0438061203210a685a085618464536582)) = box36653_10_gram365_run8 := by decide +kernel

private def box36653_10_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram365_run8.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0))).map Grid.toRows)
private def box36653_10_gram365_run16 : Option (Grid 11) := box36653_10_gram365_run16Rows.map Grid.ofRows
private theorem box36653_10_gram365_run16_eq : (box36653_10_gram365_run8.bind (run row36653Orientation.signs 8 0x4310408660a4316261526032326164a0)) = box36653_10_gram365_run16 := by decide +kernel

private theorem box36653_10_gram365_run : box36653_10_gram364_left.bind (run row36653Orientation.signs 24 0x4310408660a4316261526032326164a0438061203210a685a08561846453658260324081538043803280318082508150) = box36653_10_gram365_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4310408660a4316261526032326164a0438061203210a685a08561846453658260324081538043803280318082508150 box36653_10_gram365_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4310408660a4316261526032326164a0438061203210a685a085618464536582 box36653_10_gram365_run8_eq (box36653_10_gram365_run16_eq))

def box36653_10_gram365 : Tree 11 := .close 24 0x4310408660a4316261526032326164a0438061203210a685a08561846453658260324081538043803280318082508150
private theorem box36653_10_gram365_checked : box36653_10_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram364_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram365_run (by decide +kernel)

private def box36653_10_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram364_right.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866184603232616431823061203120603232616120618464536032326154804380612042103210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram366_run0 : Option (Grid 11) := box36653_10_gram366_run0Rows.map Grid.ofRows
private theorem box36653_10_gram366_run0_eq : (box36653_10_gram364_right.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866184603232616431823061203120603232616120618464536032326154804380612042103210618464536582408153804380318082508150)) = box36653_10_gram366_run0 := by decide +kernel

private def box36653_10_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram366_run0.bind (run row36653Orientation.signs 8 0x803282618241324142314321813061203120428661846032326164318230612031206032326161206184645360323261548043806120421032106184))).map Grid.toRows)
private def box36653_10_gram366_run8 : Option (Grid 11) := box36653_10_gram366_run8Rows.map Grid.ofRows
private theorem box36653_10_gram366_run8_eq : (box36653_10_gram366_run0.bind (run row36653Orientation.signs 8 0x803282618241324142314321813061203120428661846032326164318230612031206032326161206184645360323261548043806120421032106184)) = box36653_10_gram366_run8 := by decide +kernel

private def box36653_10_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram366_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143218130612031204286618460323261643182306120312060323261612061846453))).map Grid.toRows)
private def box36653_10_gram366_run16 : Option (Grid 11) := box36653_10_gram366_run16Rows.map Grid.ofRows
private theorem box36653_10_gram366_run16_eq : (box36653_10_gram366_run8.bind (run row36653Orientation.signs 8 0x8032826182413241423143218130612031204286618460323261643182306120312060323261612061846453)) = box36653_10_gram366_run16 := by decide +kernel

private def box36653_10_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram366_run16.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866184603232616431))).map Grid.toRows)
private def box36653_10_gram366_run24 : Option (Grid 11) := box36653_10_gram366_run24Rows.map Grid.ofRows
private theorem box36653_10_gram366_run24_eq : (box36653_10_gram366_run16.bind (run row36653Orientation.signs 8 0x80328261824132414231432181306120312042866184603232616431)) = box36653_10_gram366_run24 := by decide +kernel

private def box36653_10_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram366_run24.bind (run row36653Orientation.signs 6 0x803282618241324142314321))).map Grid.toRows)
private def box36653_10_gram366_run32 : Option (Grid 11) := box36653_10_gram366_run32Rows.map Grid.ofRows
private theorem box36653_10_gram366_run32_eq : (box36653_10_gram366_run24.bind (run row36653Orientation.signs 6 0x803282618241324142314321)) = box36653_10_gram366_run32 := by decide +kernel

private theorem box36653_10_gram366_run : box36653_10_gram364_right.bind (run row36653Orientation.signs 38 0x80328261824132414231432181306120312042866184603232616431823061203120603232616120618464536032326154804380612042103210618464536582408153804380318082508150) = box36653_10_gram366_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x80328261824132414231432181306120312042866184603232616431823061203120603232616120618464536032326154804380612042103210618464536582408153804380318082508150 box36653_10_gram366_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x803282618241324142314321813061203120428661846032326164318230612031206032326161206184645360323261548043806120421032106184 box36653_10_gram366_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x8032826182413241423143218130612031204286618460323261643182306120312060323261612061846453 box36653_10_gram366_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x80328261824132414231432181306120312042866184603232616431 box36653_10_gram366_run24_eq (box36653_10_gram366_run32_eq))))

def box36653_10_gram366 : Tree 11 := .close 38 0x80328261824132414231432181306120312042866184603232616431823061203120603232616120618464536032326154804380612042103210618464536582408153804380318082508150
private theorem box36653_10_gram366_checked : box36653_10_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram364_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram366_run (by decide +kernel)

def box36653_10_gram364 : Tree 11 := .split 5 0x4051a052a28582502150 0 8 (61167687849076) box36653_10_gram365 box36653_10_gram366
private theorem box36653_10_gram364_checked : box36653_10_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram362_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram364_run box36653_10_gram364_left_eq box36653_10_gram364_right_eq box36653_10_gram365_checked box36653_10_gram366_checked

def box36653_10_gram362 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram363 box36653_10_gram364
private theorem box36653_10_gram362_checked : box36653_10_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram361_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram362_run box36653_10_gram362_left_eq box36653_10_gram362_right_eq box36653_10_gram363_checked box36653_10_gram364_checked

private def box36653_10_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_10_gram367_run0 : Option (Grid 11) := box36653_10_gram367_run0Rows.map Grid.ofRows
private theorem box36653_10_gram367_run0_eq : (box36653_10_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_10_gram367_run0 := by decide +kernel

private theorem box36653_10_gram367_run : box36653_10_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_10_gram367_run0 :=
  box36653_10_gram367_run0_eq

private def box36653_10_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram367_run0 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram367_left : Option (Grid 11) := box36653_10_gram367_leftRows.map Grid.ofRows
private theorem box36653_10_gram367_left_eq : splitChild? row36653Orientation.signs box36653_10_gram367_run0 0 0 0 5 (186420925855643) false = box36653_10_gram367_left := by decide +kernel

private def box36653_10_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram367_run0 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram367_right : Option (Grid 11) := box36653_10_gram367_rightRows.map Grid.ofRows
private theorem box36653_10_gram367_right_eq : splitChild? row36653Orientation.signs box36653_10_gram367_run0 0 0 0 5 (186420925855643) true = box36653_10_gram367_right := by decide +kernel

private def box36653_10_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram367_left.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582a0524051548053803180825081502150))).map Grid.toRows)
private def box36653_10_gram368_run0 : Option (Grid 11) := box36653_10_gram368_run0Rows.map Grid.ofRows
private theorem box36653_10_gram368_run0_eq : (box36653_10_gram367_left.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582a0524051548053803180825081502150)) = box36653_10_gram368_run0 := by decide +kernel

private def box36653_10_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram368_run0.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582))).map Grid.toRows)
private def box36653_10_gram368_run8 : Option (Grid 11) := box36653_10_gram368_run8Rows.map Grid.ofRows
private theorem box36653_10_gram368_run8_eq : (box36653_10_gram368_run0.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582)) = box36653_10_gram368_run8 := by decide +kernel

private def box36653_10_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram368_run8.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380))).map Grid.toRows)
private def box36653_10_gram368_run16 : Option (Grid 11) := box36653_10_gram368_run16Rows.map Grid.ofRows
private theorem box36653_10_gram368_run16_eq : (box36653_10_gram368_run8.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380)) = box36653_10_gram368_run16 := by decide +kernel

private def box36653_10_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram368_run16.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a365))).map Grid.toRows)
private def box36653_10_gram368_run24 : Option (Grid 11) := box36653_10_gram368_run24Rows.map Grid.ofRows
private theorem box36653_10_gram368_run24_eq : (box36653_10_gram368_run16.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a365)) = box36653_10_gram368_run24 := by decide +kernel

private def box36653_10_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram368_run24.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a0836453316260524051))).map Grid.toRows)
private def box36653_10_gram368_run32 : Option (Grid 11) := box36653_10_gram368_run32Rows.map Grid.ofRows
private theorem box36653_10_gram368_run32_eq : (box36653_10_gram368_run24.bind (run row36653Orientation.signs 8 0xa621a180a640a240813061204286a6856184a0836453316260524051)) = box36653_10_gram368_run32 := by decide +kernel

private def box36653_10_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram368_run32.bind (run row36653Orientation.signs 6 0xa621a180a640a24081306120))).map Grid.toRows)
private def box36653_10_gram368_run40 : Option (Grid 11) := box36653_10_gram368_run40Rows.map Grid.ofRows
private theorem box36653_10_gram368_run40_eq : (box36653_10_gram368_run32.bind (run row36653Orientation.signs 6 0xa621a180a640a24081306120)) = box36653_10_gram368_run40 := by decide +kernel

private theorem box36653_10_gram368_run : box36653_10_gram367_left.bind (run row36653Orientation.signs 46 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582a0524051548053803180825081502150) = box36653_10_gram368_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582a0524051548053803180825081502150 box36653_10_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 30 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582 box36653_10_gram368_run8_eq (run_from_eq row36653Orientation.signs 8 22 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380 box36653_10_gram368_run16_eq (run_from_eq row36653Orientation.signs 8 14 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a365 box36653_10_gram368_run24_eq (run_from_eq row36653Orientation.signs 8 6 0xa621a180a640a240813061204286a6856184a0836453316260524051 box36653_10_gram368_run32_eq (box36653_10_gram368_run40_eq)))))

def box36653_10_gram368 : Tree 11 := .close 46 0xa621a180a640a240813061204286a6856184a08364533162605240514380a34065205420421053a84286a36560a461846453605254a1405154804380a180612053103210a685a08560856582a0524051548053803180825081502150
private theorem box36653_10_gram368_checked : box36653_10_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram367_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram368_run (by decide +kernel)

private def box36653_10_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram367_right.bind (run row36653Orientation.signs 8 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185a0856582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram369_run0 : Option (Grid 11) := box36653_10_gram369_run0Rows.map Grid.ofRows
private theorem box36653_10_gram369_run0_eq : (box36653_10_gram367_right.bind (run row36653Orientation.signs 8 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185a0856582408153803180825081502150)) = box36653_10_gram369_run0 := by decide +kernel

private def box36653_10_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram369_run0.bind (run row36653Orientation.signs 8 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185))).map Grid.toRows)
private def box36653_10_gram369_run8 : Option (Grid 11) := box36653_10_gram369_run8Rows.map Grid.ofRows
private theorem box36653_10_gram369_run8_eq : (box36653_10_gram369_run0.bind (run row36653Orientation.signs 8 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185)) = box36653_10_gram369_run8 := by decide +kernel

private def box36653_10_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram369_run8.bind (run row36653Orientation.signs 8 0x421040a64286a68521636453605265324051531032106184546364533162615265325310321031626184))).map Grid.toRows)
private def box36653_10_gram369_run16 : Option (Grid 11) := box36653_10_gram369_run16Rows.map Grid.ofRows
private theorem box36653_10_gram369_run16_eq : (box36653_10_gram369_run8.bind (run row36653Orientation.signs 8 0x421040a64286a68521636453605265324051531032106184546364533162615265325310321031626184)) = box36653_10_gram369_run16 := by decide +kernel

private def box36653_10_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram369_run16.bind (run row36653Orientation.signs 8 0x421040a64286a685216364536052653240515310321061845463))).map Grid.toRows)
private def box36653_10_gram369_run24 : Option (Grid 11) := box36653_10_gram369_run24Rows.map Grid.ofRows
private theorem box36653_10_gram369_run24_eq : (box36653_10_gram369_run16.bind (run row36653Orientation.signs 8 0x421040a64286a685216364536052653240515310321061845463)) = box36653_10_gram369_run24 := by decide +kernel

private def box36653_10_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram369_run24.bind (run row36653Orientation.signs 5 0x421040a64286a6852163))).map Grid.toRows)
private def box36653_10_gram369_run32 : Option (Grid 11) := box36653_10_gram369_run32Rows.map Grid.ofRows
private theorem box36653_10_gram369_run32_eq : (box36653_10_gram369_run24.bind (run row36653Orientation.signs 5 0x421040a64286a6852163)) = box36653_10_gram369_run32 := by decide +kernel

private theorem box36653_10_gram369_run : box36653_10_gram367_right.bind (run row36653Orientation.signs 37 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185a0856582408153803180825081502150) = box36653_10_gram369_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185a0856582408153803180825081502150 box36653_10_gram369_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185 box36653_10_gram369_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x421040a64286a68521636453605265324051531032106184546364533162615265325310321031626184 box36653_10_gram369_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x421040a64286a685216364536052653240515310321061845463 box36653_10_gram369_run24_eq (box36653_10_gram369_run32_eq))))

def box36653_10_gram369 : Tree 11 := .close 37 0x421040a64286a6852163645360526532405153103210618454636453316261526532531032103162618464a06152605254a143803210a685a185a0856582408153803180825081502150
private theorem box36653_10_gram369_checked : box36653_10_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram367_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram369_run (by decide +kernel)

def box36653_10_gram367 : Tree 11 := .split 4 0x4051a052a2858250 0 5 (186420925855643) box36653_10_gram368 box36653_10_gram369
private theorem box36653_10_gram367_checked : box36653_10_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram361_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram367_run box36653_10_gram367_left_eq box36653_10_gram367_right_eq box36653_10_gram368_checked box36653_10_gram369_checked

def box36653_10_gram361 : Tree 11 := .split 3 0x531031808150 5 8 (-73693011649734) box36653_10_gram362 box36653_10_gram367
private theorem box36653_10_gram361_checked : box36653_10_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram360_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram361_run box36653_10_gram361_left_eq box36653_10_gram361_right_eq box36653_10_gram362_checked box36653_10_gram367_checked

private theorem box36653_10_gram370_run : box36653_10_gram360_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram360_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram360_right

private def box36653_10_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram360_right 0 0 5 8 (-73693011649734) false).map Grid.toRows)
private def box36653_10_gram370_left : Option (Grid 11) := box36653_10_gram370_leftRows.map Grid.ofRows
private theorem box36653_10_gram370_left_eq : splitChild? row36653Orientation.signs box36653_10_gram360_right 0 0 5 8 (-73693011649734) false = box36653_10_gram370_left := by decide +kernel

private def box36653_10_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram360_right 0 0 5 8 (-73693011649734) true).map Grid.toRows)
private def box36653_10_gram370_right : Option (Grid 11) := box36653_10_gram370_rightRows.map Grid.ofRows
private theorem box36653_10_gram370_right_eq : splitChild? row36653Orientation.signs box36653_10_gram360_right 0 0 5 8 (-73693011649734) true = box36653_10_gram370_right := by decide +kernel

private theorem box36653_10_gram371_run : box36653_10_gram370_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram370_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram370_left

private def box36653_10_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram370_left 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram371_left : Option (Grid 11) := box36653_10_gram371_leftRows.map Grid.ofRows
private theorem box36653_10_gram371_left_eq : splitChild? row36653Orientation.signs box36653_10_gram370_left 0 0 0 5 (186420925855643) false = box36653_10_gram371_left := by decide +kernel

private def box36653_10_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram370_left 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram371_right : Option (Grid 11) := box36653_10_gram371_rightRows.map Grid.ofRows
private theorem box36653_10_gram371_right_eq : splitChild? row36653Orientation.signs box36653_10_gram370_left 0 0 0 5 (186420925855643) true = box36653_10_gram371_right := by decide +kernel

private def box36653_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram371_left.bind (run row36653Orientation.signs 8 0x54a161205310a18542514051318081502150))).map Grid.toRows)
private def box36653_10_gram372_run0 : Option (Grid 11) := box36653_10_gram372_run0Rows.map Grid.ofRows
private theorem box36653_10_gram372_run0_eq : (box36653_10_gram371_left.bind (run row36653Orientation.signs 8 0x54a161205310a18542514051318081502150)) = box36653_10_gram372_run0 := by decide +kernel

private def box36653_10_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram372_run0.bind (run row36653Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box36653_10_gram372_run8 : Option (Grid 11) := box36653_10_gram372_run8Rows.map Grid.ofRows
private theorem box36653_10_gram372_run8_eq : (box36653_10_gram372_run0.bind (run row36653Orientation.signs 1 0x54a1)) = box36653_10_gram372_run8 := by decide +kernel

private theorem box36653_10_gram372_run : box36653_10_gram371_left.bind (run row36653Orientation.signs 9 0x54a161205310a18542514051318081502150) = box36653_10_gram372_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x54a161205310a18542514051318081502150 box36653_10_gram372_run0_eq (box36653_10_gram372_run8_eq)

private def box36653_10_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram372_run8 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram372_left : Option (Grid 11) := box36653_10_gram372_leftRows.map Grid.ofRows
private theorem box36653_10_gram372_left_eq : splitChild? row36653Orientation.signs box36653_10_gram372_run8 0 0 0 8 (86218335450390) false = box36653_10_gram372_left := by decide +kernel

private def box36653_10_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram372_run8 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram372_right : Option (Grid 11) := box36653_10_gram372_rightRows.map Grid.ofRows
private theorem box36653_10_gram372_right_eq : splitChild? row36653Orientation.signs box36653_10_gram372_run8 0 0 0 8 (86218335450390) true = box36653_10_gram372_right := by decide +kernel

private def box36653_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram372_left.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram373_run0 : Option (Grid 11) := box36653_10_gram373_run0Rows.map Grid.ofRows
private theorem box36653_10_gram373_run0_eq : (box36653_10_gram372_left.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a685618464536582408153804380318082508150)) = box36653_10_gram373_run0 := by decide +kernel

private def box36653_10_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram373_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a6856184))).map Grid.toRows)
private def box36653_10_gram373_run8 : Option (Grid 11) := box36653_10_gram373_run8Rows.map Grid.ofRows
private theorem box36653_10_gram373_run8_eq : (box36653_10_gram373_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a6856184)) = box36653_10_gram373_run8 := by decide +kernel

private def box36653_10_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram373_run8.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261))).map Grid.toRows)
private def box36653_10_gram373_run16 : Option (Grid 11) := box36653_10_gram373_run16Rows.map Grid.ofRows
private theorem box36653_10_gram373_run16_eq : (box36653_10_gram373_run8.bind (run row36653Orientation.signs 8 0x403242514051324154314321312053a84286a3655463645365823261)) = box36653_10_gram373_run16 := by decide +kernel

private def box36653_10_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram373_run16.bind (run row36653Orientation.signs 6 0x403242514051324154314321))).map Grid.toRows)
private def box36653_10_gram373_run24 : Option (Grid 11) := box36653_10_gram373_run24Rows.map Grid.ofRows
private theorem box36653_10_gram373_run24_eq : (box36653_10_gram373_run16.bind (run row36653Orientation.signs 6 0x403242514051324154314321)) = box36653_10_gram373_run24 := by decide +kernel

private theorem box36653_10_gram373_run : box36653_10_gram372_left.bind (run row36653Orientation.signs 30 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a685618464536582408153804380318082508150) = box36653_10_gram373_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a685618464536582408153804380318082508150 box36653_10_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a6856184 box36653_10_gram373_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x403242514051324154314321312053a84286a3655463645365823261 box36653_10_gram373_run16_eq (box36653_10_gram373_run24_eq)))

def box36653_10_gram373 : Tree 11 := .close 30 0x403242514051324154314321312053a84286a3655463645365823261824142315480438032104286a685618464536582408153804380318082508150
private theorem box36653_10_gram373_checked : box36653_10_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram372_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram373_run (by decide +kernel)

private def box36653_10_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram372_right.bind (run row36653Orientation.signs 8 0x218661846453615381436582314232618241423143213260428661846431423143803210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram374_run0 : Option (Grid 11) := box36653_10_gram374_run0Rows.map Grid.ofRows
private theorem box36653_10_gram374_run0_eq : (box36653_10_gram372_right.bind (run row36653Orientation.signs 8 0x218661846453615381436582314232618241423143213260428661846431423143803210618464536582408153804380318082508150)) = box36653_10_gram374_run0 := by decide +kernel

private def box36653_10_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram374_run0.bind (run row36653Orientation.signs 8 0x2186618464536153814365823142326182414231432132604286618464314231438032106184))).map Grid.toRows)
private def box36653_10_gram374_run8 : Option (Grid 11) := box36653_10_gram374_run8Rows.map Grid.ofRows
private theorem box36653_10_gram374_run8_eq : (box36653_10_gram374_run0.bind (run row36653Orientation.signs 8 0x2186618464536153814365823142326182414231432132604286618464314231438032106184)) = box36653_10_gram374_run8 := by decide +kernel

private def box36653_10_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram374_run8.bind (run row36653Orientation.signs 8 0x21866184645361538143658231423261824142314321))).map Grid.toRows)
private def box36653_10_gram374_run16 : Option (Grid 11) := box36653_10_gram374_run16Rows.map Grid.ofRows
private theorem box36653_10_gram374_run16_eq : (box36653_10_gram374_run8.bind (run row36653Orientation.signs 8 0x21866184645361538143658231423261824142314321)) = box36653_10_gram374_run16 := by decide +kernel

private def box36653_10_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram374_run16.bind (run row36653Orientation.signs 3 0x218661846453))).map Grid.toRows)
private def box36653_10_gram374_run24 : Option (Grid 11) := box36653_10_gram374_run24Rows.map Grid.ofRows
private theorem box36653_10_gram374_run24_eq : (box36653_10_gram374_run16.bind (run row36653Orientation.signs 3 0x218661846453)) = box36653_10_gram374_run24 := by decide +kernel

private theorem box36653_10_gram374_run : box36653_10_gram372_right.bind (run row36653Orientation.signs 27 0x218661846453615381436582314232618241423143213260428661846431423143803210618464536582408153804380318082508150) = box36653_10_gram374_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x218661846453615381436582314232618241423143213260428661846431423143803210618464536582408153804380318082508150 box36653_10_gram374_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x2186618464536153814365823142326182414231432132604286618464314231438032106184 box36653_10_gram374_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x21866184645361538143658231423261824142314321 box36653_10_gram374_run16_eq (box36653_10_gram374_run24_eq)))

def box36653_10_gram374 : Tree 11 := .close 27 0x218661846453615381436582314232618241423143213260428661846431423143803210618464536582408153804380318082508150
private theorem box36653_10_gram374_checked : box36653_10_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram372_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram374_run (by decide +kernel)

def box36653_10_gram372 : Tree 11 := .split 9 0x54a161205310a18542514051318081502150 0 8 (86218335450390) box36653_10_gram373 box36653_10_gram374
private theorem box36653_10_gram372_checked : box36653_10_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram371_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram372_run box36653_10_gram372_left_eq box36653_10_gram372_right_eq box36653_10_gram373_checked box36653_10_gram374_checked

private def box36653_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram371_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150))).map Grid.toRows)
private def box36653_10_gram375_run0 : Option (Grid 11) := box36653_10_gram375_run0Rows.map Grid.ofRows
private theorem box36653_10_gram375_run0_eq : (box36653_10_gram371_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150)) = box36653_10_gram375_run0 := by decide +kernel

private theorem box36653_10_gram375_run : box36653_10_gram371_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150) = box36653_10_gram375_run0 :=
  box36653_10_gram375_run0_eq

private def box36653_10_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram375_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram375_left : Option (Grid 11) := box36653_10_gram375_leftRows.map Grid.ofRows
private theorem box36653_10_gram375_left_eq : splitChild? row36653Orientation.signs box36653_10_gram375_run0 0 0 0 8 (86218335450390) false = box36653_10_gram375_left := by decide +kernel

private def box36653_10_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram375_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram375_right : Option (Grid 11) := box36653_10_gram375_rightRows.map Grid.ofRows
private theorem box36653_10_gram375_right_eq : splitChild? row36653Orientation.signs box36653_10_gram375_run0 0 0 0 8 (86218335450390) true = box36653_10_gram375_right := by decide +kernel

private def box36653_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram375_left.bind (run row36653Orientation.signs 7 0x4380405154a15310a18531808150))).map Grid.toRows)
private def box36653_10_gram376_run0 : Option (Grid 11) := box36653_10_gram376_run0Rows.map Grid.ofRows
private theorem box36653_10_gram376_run0_eq : (box36653_10_gram375_left.bind (run row36653Orientation.signs 7 0x4380405154a15310a18531808150)) = box36653_10_gram376_run0 := by decide +kernel

private theorem box36653_10_gram376_run : box36653_10_gram375_left.bind (run row36653Orientation.signs 7 0x4380405154a15310a18531808150) = box36653_10_gram376_run0 :=
  box36653_10_gram376_run0_eq

private def box36653_10_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram376_run0 0 0 5 8 (-86218335450391) false).map Grid.toRows)
private def box36653_10_gram376_left : Option (Grid 11) := box36653_10_gram376_leftRows.map Grid.ofRows
private theorem box36653_10_gram376_left_eq : splitChild? row36653Orientation.signs box36653_10_gram376_run0 0 0 5 8 (-86218335450391) false = box36653_10_gram376_left := by decide +kernel

private def box36653_10_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram376_run0 0 0 5 8 (-86218335450391) true).map Grid.toRows)
private def box36653_10_gram376_right : Option (Grid 11) := box36653_10_gram376_rightRows.map Grid.ofRows
private theorem box36653_10_gram376_right_eq : splitChild? row36653Orientation.signs box36653_10_gram376_run0 0 0 5 8 (-86218335450391) true = box36653_10_gram376_right := by decide +kernel

private def box36653_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram376_left.bind (run row36653Orientation.signs 8 0x8032826182413241423143214286618464536153658254315380318082508150))).map Grid.toRows)
private def box36653_10_gram377_run0 : Option (Grid 11) := box36653_10_gram377_run0Rows.map Grid.ofRows
private theorem box36653_10_gram377_run0_eq : (box36653_10_gram376_left.bind (run row36653Orientation.signs 8 0x8032826182413241423143214286618464536153658254315380318082508150)) = box36653_10_gram377_run0 := by decide +kernel

private def box36653_10_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram377_run0.bind (run row36653Orientation.signs 8 0x80328261824132414231432142866184))).map Grid.toRows)
private def box36653_10_gram377_run8 : Option (Grid 11) := box36653_10_gram377_run8Rows.map Grid.ofRows
private theorem box36653_10_gram377_run8_eq : (box36653_10_gram377_run0.bind (run row36653Orientation.signs 8 0x80328261824132414231432142866184)) = box36653_10_gram377_run8 := by decide +kernel

private theorem box36653_10_gram377_run : box36653_10_gram376_left.bind (run row36653Orientation.signs 16 0x8032826182413241423143214286618464536153658254315380318082508150) = box36653_10_gram377_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8032826182413241423143214286618464536153658254315380318082508150 box36653_10_gram377_run0_eq (box36653_10_gram377_run8_eq)

def box36653_10_gram377 : Tree 11 := .close 16 0x8032826182413241423143214286618464536153658254315380318082508150
private theorem box36653_10_gram377_checked : box36653_10_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram376_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram377_run (by decide +kernel)

private def box36653_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram376_right.bind (run row36653Orientation.signs 8 0x4251543143214380542043a64286a68531656184546364536582408154315380318082508150))).map Grid.toRows)
private def box36653_10_gram378_run0 : Option (Grid 11) := box36653_10_gram378_run0Rows.map Grid.ofRows
private theorem box36653_10_gram378_run0_eq : (box36653_10_gram376_right.bind (run row36653Orientation.signs 8 0x4251543143214380542043a64286a68531656184546364536582408154315380318082508150)) = box36653_10_gram378_run0 := by decide +kernel

private def box36653_10_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram378_run0.bind (run row36653Orientation.signs 8 0x4251543143214380542043a64286a685316561845463))).map Grid.toRows)
private def box36653_10_gram378_run8 : Option (Grid 11) := box36653_10_gram378_run8Rows.map Grid.ofRows
private theorem box36653_10_gram378_run8_eq : (box36653_10_gram378_run0.bind (run row36653Orientation.signs 8 0x4251543143214380542043a64286a685316561845463)) = box36653_10_gram378_run8 := by decide +kernel

private def box36653_10_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram378_run8.bind (run row36653Orientation.signs 3 0x425154314321))).map Grid.toRows)
private def box36653_10_gram378_run16 : Option (Grid 11) := box36653_10_gram378_run16Rows.map Grid.ofRows
private theorem box36653_10_gram378_run16_eq : (box36653_10_gram378_run8.bind (run row36653Orientation.signs 3 0x425154314321)) = box36653_10_gram378_run16 := by decide +kernel

private theorem box36653_10_gram378_run : box36653_10_gram376_right.bind (run row36653Orientation.signs 19 0x4251543143214380542043a64286a68531656184546364536582408154315380318082508150) = box36653_10_gram378_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4251543143214380542043a64286a68531656184546364536582408154315380318082508150 box36653_10_gram378_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4251543143214380542043a64286a685316561845463 box36653_10_gram378_run8_eq (box36653_10_gram378_run16_eq))

def box36653_10_gram378 : Tree 11 := .close 19 0x4251543143214380542043a64286a68531656184546364536582408154315380318082508150
private theorem box36653_10_gram378_checked : box36653_10_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram376_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram378_run (by decide +kernel)

def box36653_10_gram376 : Tree 11 := .split 7 0x4380405154a15310a18531808150 5 8 (-86218335450391) box36653_10_gram377 box36653_10_gram378
private theorem box36653_10_gram376_checked : box36653_10_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram375_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram376_run box36653_10_gram376_left_eq box36653_10_gram376_right_eq box36653_10_gram377_checked box36653_10_gram378_checked

private def box36653_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram375_right.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a35460326431543142315380438053103210618464834051543153804380318082508150))).map Grid.toRows)
private def box36653_10_gram379_run0 : Option (Grid 11) := box36653_10_gram379_run0Rows.map Grid.ofRows
private theorem box36653_10_gram379_run0_eq : (box36653_10_gram375_right.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a35460326431543142315380438053103210618464834051543153804380318082508150)) = box36653_10_gram379_run0 := by decide +kernel

private def box36653_10_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram379_run0.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a354603264315431423153804380531032106184))).map Grid.toRows)
private def box36653_10_gram379_run8 : Option (Grid 11) := box36653_10_gram379_run8Rows.map Grid.ofRows
private theorem box36653_10_gram379_run8_eq : (box36653_10_gram379_run0.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a354603264315431423153804380531032106184)) = box36653_10_gram379_run8 := by decide +kernel

private def box36653_10_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram379_run8.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a3546032))).map Grid.toRows)
private def box36653_10_gram379_run16 : Option (Grid 11) := box36653_10_gram379_run16Rows.map Grid.ofRows
private theorem box36653_10_gram379_run16_eq : (box36653_10_gram379_run8.bind (run row36653Orientation.signs 8 0x542054104210428640864063645360524051653154314321652053a842866184a3546032)) = box36653_10_gram379_run16 := by decide +kernel

private def box36653_10_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram379_run16.bind (run row36653Orientation.signs 8 0x5420541042104286408640636453605240516531))).map Grid.toRows)
private def box36653_10_gram379_run24 : Option (Grid 11) := box36653_10_gram379_run24Rows.map Grid.ofRows
private theorem box36653_10_gram379_run24_eq : (box36653_10_gram379_run16.bind (run row36653Orientation.signs 8 0x5420541042104286408640636453605240516531)) = box36653_10_gram379_run24 := by decide +kernel

private def box36653_10_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram379_run24.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_10_gram379_run32 : Option (Grid 11) := box36653_10_gram379_run32Rows.map Grid.ofRows
private theorem box36653_10_gram379_run32_eq : (box36653_10_gram379_run24.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_10_gram379_run32 := by decide +kernel

private theorem box36653_10_gram379_run : box36653_10_gram375_right.bind (run row36653Orientation.signs 34 0x542054104210428640864063645360524051653154314321652053a842866184a35460326431543142315380438053103210618464834051543153804380318082508150) = box36653_10_gram379_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x542054104210428640864063645360524051653154314321652053a842866184a35460326431543142315380438053103210618464834051543153804380318082508150 box36653_10_gram379_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x542054104210428640864063645360524051653154314321652053a842866184a354603264315431423153804380531032106184 box36653_10_gram379_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104210428640864063645360524051653154314321652053a842866184a3546032 box36653_10_gram379_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042104286408640636453605240516531 box36653_10_gram379_run24_eq (box36653_10_gram379_run32_eq))))

def box36653_10_gram379 : Tree 11 := .close 34 0x542054104210428640864063645360524051653154314321652053a842866184a35460326431543142315380438053103210618464834051543153804380318082508150
private theorem box36653_10_gram379_checked : box36653_10_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram375_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram379_run (by decide +kernel)

def box36653_10_gram375 : Tree 11 := .split 7 0x5310405161204251318081502150 0 8 (86218335450390) box36653_10_gram376 box36653_10_gram379
private theorem box36653_10_gram375_checked : box36653_10_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram371_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram375_run box36653_10_gram375_left_eq box36653_10_gram375_right_eq box36653_10_gram376_checked box36653_10_gram379_checked

def box36653_10_gram371 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram372 box36653_10_gram375
private theorem box36653_10_gram371_checked : box36653_10_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram370_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram371_run box36653_10_gram371_left_eq box36653_10_gram371_right_eq box36653_10_gram372_checked box36653_10_gram375_checked

private theorem box36653_10_gram380_run : box36653_10_gram370_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram370_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram370_right

private def box36653_10_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram370_right 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram380_left : Option (Grid 11) := box36653_10_gram380_leftRows.map Grid.ofRows
private theorem box36653_10_gram380_left_eq : splitChild? row36653Orientation.signs box36653_10_gram370_right 0 0 0 5 (186420925855643) false = box36653_10_gram380_left := by decide +kernel

private def box36653_10_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram370_right 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram380_right : Option (Grid 11) := box36653_10_gram380_rightRows.map Grid.ofRows
private theorem box36653_10_gram380_right_eq : splitChild? row36653Orientation.signs box36653_10_gram370_right 0 0 0 5 (186420925855643) true = box36653_10_gram380_right := by decide +kernel

private def box36653_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram380_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150))).map Grid.toRows)
private def box36653_10_gram381_run0 : Option (Grid 11) := box36653_10_gram381_run0Rows.map Grid.ofRows
private theorem box36653_10_gram381_run0_eq : (box36653_10_gram380_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150)) = box36653_10_gram381_run0 := by decide +kernel

private theorem box36653_10_gram381_run : box36653_10_gram380_left.bind (run row36653Orientation.signs 6 0x531040814251318081502150) = box36653_10_gram381_run0 :=
  box36653_10_gram381_run0_eq

private def box36653_10_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram381_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram381_left : Option (Grid 11) := box36653_10_gram381_leftRows.map Grid.ofRows
private theorem box36653_10_gram381_left_eq : splitChild? row36653Orientation.signs box36653_10_gram381_run0 0 0 0 8 (86218335450390) false = box36653_10_gram381_left := by decide +kernel

private def box36653_10_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram381_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram381_right : Option (Grid 11) := box36653_10_gram381_rightRows.map Grid.ofRows
private theorem box36653_10_gram381_right_eq : splitChild? row36653Orientation.signs box36653_10_gram381_run0 0 0 0 8 (86218335450390) true = box36653_10_gram381_right := by decide +kernel

private def box36653_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram381_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram382_run0 : Option (Grid 11) := box36653_10_gram382_run0Rows.map Grid.ofRows
private theorem box36653_10_gram382_run0_eq : (box36653_10_gram381_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150)) = box36653_10_gram382_run0 := by decide +kernel

private def box36653_10_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram382_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184))).map Grid.toRows)
private def box36653_10_gram382_run8 : Option (Grid 11) := box36653_10_gram382_run8Rows.map Grid.ofRows
private theorem box36653_10_gram382_run8_eq : (box36653_10_gram382_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184)) = box36653_10_gram382_run8 := by decide +kernel

private def box36653_10_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram382_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_10_gram382_run16 : Option (Grid 11) := box36653_10_gram382_run16Rows.map Grid.ofRows
private theorem box36653_10_gram382_run16_eq : (box36653_10_gram382_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_10_gram382_run16 := by decide +kernel

private theorem box36653_10_gram382_run : box36653_10_gram381_left.bind (run row36653Orientation.signs 17 0x32613241423143214380612032104286618464536582408153804380318082508150) = box36653_10_gram382_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241423143214380612032104286618464536582408153804380318082508150 box36653_10_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414231432143806120321042866184 box36653_10_gram382_run8_eq (box36653_10_gram382_run16_eq))

def box36653_10_gram382 : Tree 11 := .close 17 0x32613241423143214380612032104286618464536582408153804380318082508150
private theorem box36653_10_gram382_checked : box36653_10_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram381_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram382_run (by decide +kernel)

private def box36653_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram381_right.bind (run row36653Orientation.signs 8 0x403240513241423143803240542032104286546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram383_run0 : Option (Grid 11) := box36653_10_gram383_run0Rows.map Grid.ofRows
private theorem box36653_10_gram383_run0_eq : (box36653_10_gram381_right.bind (run row36653Orientation.signs 8 0x403240513241423143803240542032104286546364536582408153804380318082508150)) = box36653_10_gram383_run0 := by decide +kernel

private def box36653_10_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram383_run0.bind (run row36653Orientation.signs 8 0x4032405132414231438032405420321042865463))).map Grid.toRows)
private def box36653_10_gram383_run8 : Option (Grid 11) := box36653_10_gram383_run8Rows.map Grid.ofRows
private theorem box36653_10_gram383_run8_eq : (box36653_10_gram383_run0.bind (run row36653Orientation.signs 8 0x4032405132414231438032405420321042865463)) = box36653_10_gram383_run8 := by decide +kernel

private def box36653_10_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram383_run8.bind (run row36653Orientation.signs 2 0x40324051))).map Grid.toRows)
private def box36653_10_gram383_run16 : Option (Grid 11) := box36653_10_gram383_run16Rows.map Grid.ofRows
private theorem box36653_10_gram383_run16_eq : (box36653_10_gram383_run8.bind (run row36653Orientation.signs 2 0x40324051)) = box36653_10_gram383_run16 := by decide +kernel

private theorem box36653_10_gram383_run : box36653_10_gram381_right.bind (run row36653Orientation.signs 18 0x403240513241423143803240542032104286546364536582408153804380318082508150) = box36653_10_gram383_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x403240513241423143803240542032104286546364536582408153804380318082508150 box36653_10_gram383_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4032405132414231438032405420321042865463 box36653_10_gram383_run8_eq (box36653_10_gram383_run16_eq))

def box36653_10_gram383 : Tree 11 := .close 18 0x403240513241423143803240542032104286546364536582408153804380318082508150
private theorem box36653_10_gram383_checked : box36653_10_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram381_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram383_run (by decide +kernel)

def box36653_10_gram381 : Tree 11 := .split 6 0x531040814251318081502150 0 8 (86218335450390) box36653_10_gram382 box36653_10_gram383
private theorem box36653_10_gram381_checked : box36653_10_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram380_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram381_run box36653_10_gram381_left_eq box36653_10_gram381_right_eq box36653_10_gram382_checked box36653_10_gram383_checked

private def box36653_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram380_right.bind (run row36653Orientation.signs 8 0x4210405154a161205310a185318081502150))).map Grid.toRows)
private def box36653_10_gram384_run0 : Option (Grid 11) := box36653_10_gram384_run0Rows.map Grid.ofRows
private theorem box36653_10_gram384_run0_eq : (box36653_10_gram380_right.bind (run row36653Orientation.signs 8 0x4210405154a161205310a185318081502150)) = box36653_10_gram384_run0 := by decide +kernel

private def box36653_10_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram384_run0.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_10_gram384_run8 : Option (Grid 11) := box36653_10_gram384_run8Rows.map Grid.ofRows
private theorem box36653_10_gram384_run8_eq : (box36653_10_gram384_run0.bind (run row36653Orientation.signs 1 0x4210)) = box36653_10_gram384_run8 := by decide +kernel

private theorem box36653_10_gram384_run : box36653_10_gram380_right.bind (run row36653Orientation.signs 9 0x4210405154a161205310a185318081502150) = box36653_10_gram384_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4210405154a161205310a185318081502150 box36653_10_gram384_run0_eq (box36653_10_gram384_run8_eq)

private def box36653_10_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram384_run8 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram384_left : Option (Grid 11) := box36653_10_gram384_leftRows.map Grid.ofRows
private theorem box36653_10_gram384_left_eq : splitChild? row36653Orientation.signs box36653_10_gram384_run8 0 0 0 8 (86218335450390) false = box36653_10_gram384_left := by decide +kernel

private def box36653_10_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram384_run8 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram384_right : Option (Grid 11) := box36653_10_gram384_rightRows.map Grid.ofRows
private theorem box36653_10_gram384_right_eq : splitChild? row36653Orientation.signs box36653_10_gram384_run8 0 0 0 8 (86218335450390) true = box36653_10_gram384_right := by decide +kernel

private def box36653_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram384_left.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram385_run0 : Option (Grid 11) := box36653_10_gram385_run0Rows.map Grid.ofRows
private theorem box36653_10_gram385_run0_eq : (box36653_10_gram384_left.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a285618464536582408153804380318082508150)) = box36653_10_gram385_run0 := by decide +kernel

private def box36653_10_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram385_run0.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a2856184))).map Grid.toRows)
private def box36653_10_gram385_run8 : Option (Grid 11) := box36653_10_gram385_run8Rows.map Grid.ofRows
private theorem box36653_10_gram385_run8_eq : (box36653_10_gram385_run0.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a2856184)) = box36653_10_gram385_run8 := by decide +kernel

private def box36653_10_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram385_run8.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261))).map Grid.toRows)
private def box36653_10_gram385_run16 : Option (Grid 11) := box36653_10_gram385_run16Rows.map Grid.ofRows
private theorem box36653_10_gram385_run16_eq : (box36653_10_gram385_run8.bind (run row36653Orientation.signs 8 0x40324051324143213180428681a4546364536582a1423261)) = box36653_10_gram385_run16 := by decide +kernel

private def box36653_10_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram385_run16.bind (run row36653Orientation.signs 4 0x4032405132414321))).map Grid.toRows)
private def box36653_10_gram385_run24 : Option (Grid 11) := box36653_10_gram385_run24Rows.map Grid.ofRows
private theorem box36653_10_gram385_run24_eq : (box36653_10_gram385_run16.bind (run row36653Orientation.signs 4 0x4032405132414321)) = box36653_10_gram385_run24 := by decide +kernel

private theorem box36653_10_gram385_run : box36653_10_gram384_left.bind (run row36653Orientation.signs 28 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a285618464536582408153804380318082508150) = box36653_10_gram385_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a285618464536582408153804380318082508150 box36653_10_gram385_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a2856184 box36653_10_gram385_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x40324051324143213180428681a4546364536582a1423261 box36653_10_gram385_run16_eq (box36653_10_gram385_run24_eq)))

def box36653_10_gram385 : Tree 11 := .close 28 0x40324051324143213180428681a4546364536582a1423261824142314380421032104286a285618464536582408153804380318082508150
private theorem box36653_10_gram385_checked : box36653_10_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram384_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram385_run (by decide +kernel)

private def box36653_10_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram384_right.bind (run row36653Orientation.signs 8 0x4251543143213180428681a4546364536582a1428241423143804286a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_10_gram386_run0 : Option (Grid 11) := box36653_10_gram386_run0Rows.map Grid.ofRows
private theorem box36653_10_gram386_run0_eq : (box36653_10_gram384_right.bind (run row36653Orientation.signs 8 0x4251543143213180428681a4546364536582a1428241423143804286a28564536582408153804380318082508150)) = box36653_10_gram386_run0 := by decide +kernel

private def box36653_10_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram386_run0.bind (run row36653Orientation.signs 8 0x4251543143213180428681a4546364536582a1428241423143804286a285))).map Grid.toRows)
private def box36653_10_gram386_run8 : Option (Grid 11) := box36653_10_gram386_run8Rows.map Grid.ofRows
private theorem box36653_10_gram386_run8_eq : (box36653_10_gram386_run0.bind (run row36653Orientation.signs 8 0x4251543143213180428681a4546364536582a1428241423143804286a285)) = box36653_10_gram386_run8 := by decide +kernel

private def box36653_10_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram386_run8.bind (run row36653Orientation.signs 7 0x4251543143213180428681a45463))).map Grid.toRows)
private def box36653_10_gram386_run16 : Option (Grid 11) := box36653_10_gram386_run16Rows.map Grid.ofRows
private theorem box36653_10_gram386_run16_eq : (box36653_10_gram386_run8.bind (run row36653Orientation.signs 7 0x4251543143213180428681a45463)) = box36653_10_gram386_run16 := by decide +kernel

private theorem box36653_10_gram386_run : box36653_10_gram384_right.bind (run row36653Orientation.signs 23 0x4251543143213180428681a4546364536582a1428241423143804286a28564536582408153804380318082508150) = box36653_10_gram386_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x4251543143213180428681a4546364536582a1428241423143804286a28564536582408153804380318082508150 box36653_10_gram386_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x4251543143213180428681a4546364536582a1428241423143804286a285 box36653_10_gram386_run8_eq (box36653_10_gram386_run16_eq))

def box36653_10_gram386 : Tree 11 := .close 23 0x4251543143213180428681a4546364536582a1428241423143804286a28564536582408153804380318082508150
private theorem box36653_10_gram386_checked : box36653_10_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram384_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram386_run (by decide +kernel)

def box36653_10_gram384 : Tree 11 := .split 9 0x4210405154a161205310a185318081502150 0 8 (86218335450390) box36653_10_gram385 box36653_10_gram386
private theorem box36653_10_gram384_checked : box36653_10_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram380_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram384_run box36653_10_gram384_left_eq box36653_10_gram384_right_eq box36653_10_gram385_checked box36653_10_gram386_checked

def box36653_10_gram380 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram381 box36653_10_gram384
private theorem box36653_10_gram380_checked : box36653_10_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram370_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram380_run box36653_10_gram380_left_eq box36653_10_gram380_right_eq box36653_10_gram381_checked box36653_10_gram384_checked

def box36653_10_gram370 : Tree 11 := .split 0 0x0 5 8 (-73693011649734) box36653_10_gram371 box36653_10_gram380
private theorem box36653_10_gram370_checked : box36653_10_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram360_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram370_run box36653_10_gram370_left_eq box36653_10_gram370_right_eq box36653_10_gram371_checked box36653_10_gram380_checked

def box36653_10_gram360 : Tree 11 := .split 0 0x0 0 8 (73693011649733) box36653_10_gram361 box36653_10_gram370
private theorem box36653_10_gram360_checked : box36653_10_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram342_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram360_run box36653_10_gram360_left_eq box36653_10_gram360_right_eq box36653_10_gram361_checked box36653_10_gram370_checked

def box36653_10_gram342 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram343 box36653_10_gram360
private theorem box36653_10_gram342_checked : box36653_10_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram341_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram342_run box36653_10_gram342_left_eq box36653_10_gram342_right_eq box36653_10_gram343_checked box36653_10_gram360_checked

private def box36653_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram341_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram387_run0 : Option (Grid 11) := box36653_10_gram387_run0Rows.map Grid.ofRows
private theorem box36653_10_gram387_run0_eq : (box36653_10_gram341_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram387_run0 := by decide +kernel

private theorem box36653_10_gram387_run : box36653_10_gram341_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram387_run0 :=
  box36653_10_gram387_run0_eq

private def box36653_10_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram387_run0 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram387_left : Option (Grid 11) := box36653_10_gram387_leftRows.map Grid.ofRows
private theorem box36653_10_gram387_left_eq : splitChild? row36653Orientation.signs box36653_10_gram387_run0 0 0 0 5 (173895602054986) false = box36653_10_gram387_left := by decide +kernel

private def box36653_10_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram387_run0 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram387_right : Option (Grid 11) := box36653_10_gram387_rightRows.map Grid.ofRows
private theorem box36653_10_gram387_right_eq : splitChild? row36653Orientation.signs box36653_10_gram387_run0 0 0 0 5 (173895602054986) true = box36653_10_gram387_right := by decide +kernel

private def box36653_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram387_left.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a1405154804380a285a18540515480825081502150))).map Grid.toRows)
private def box36653_10_gram388_run0 : Option (Grid 11) := box36653_10_gram388_run0Rows.map Grid.ofRows
private theorem box36653_10_gram388_run0_eq : (box36653_10_gram387_left.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a1405154804380a285a18540515480825081502150)) = box36653_10_gram388_run0 := by decide +kernel

private def box36653_10_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram388_run0.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a140515480))).map Grid.toRows)
private def box36653_10_gram388_run8 : Option (Grid 11) := box36653_10_gram388_run8Rows.map Grid.ofRows
private theorem box36653_10_gram388_run8_eq : (box36653_10_gram388_run0.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a140515480)) = box36653_10_gram388_run8 := by decide +kernel

private def box36653_10_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram388_run8.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a0834051))).map Grid.toRows)
private def box36653_10_gram388_run16 : Option (Grid 11) := box36653_10_gram388_run16Rows.map Grid.ofRows
private theorem box36653_10_gram388_run16_eq : (box36653_10_gram388_run8.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a1526432a2403240428664a04210a0834051)) = box36653_10_gram388_run16 := by decide +kernel

private def box36653_10_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram388_run16.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a152))).map Grid.toRows)
private def box36653_10_gram388_run24 : Option (Grid 11) := box36653_10_gram388_run24Rows.map Grid.ofRows
private theorem box36653_10_gram388_run24_eq : (box36653_10_gram388_run16.bind (run row36653Orientation.signs 8 0x504254a1425140515420426332404286a152)) = box36653_10_gram388_run24 := by decide +kernel

private def box36653_10_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram388_run24.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_10_gram388_run32 : Option (Grid 11) := box36653_10_gram388_run32Rows.map Grid.ofRows
private theorem box36653_10_gram388_run32_eq : (box36653_10_gram388_run24.bind (run row36653Orientation.signs 1 0x5042)) = box36653_10_gram388_run32 := by decide +kernel

private theorem box36653_10_gram388_run : box36653_10_gram387_left.bind (run row36653Orientation.signs 33 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a1405154804380a285a18540515480825081502150) = box36653_10_gram388_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a1405154804380a285a18540515480825081502150 box36653_10_gram388_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a140515480 box36653_10_gram388_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x504254a1425140515420426332404286a1526432a2403240428664a04210a0834051 box36653_10_gram388_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504254a1425140515420426332404286a152 box36653_10_gram388_run24_eq (box36653_10_gram388_run32_eq))))

def box36653_10_gram388 : Tree 11 := .close 33 0x504254a1425140515420426332404286a1526432a2403240428664a04210a083405143803260a340a643a05254a1405154804380a285a18540515480825081502150
private theorem box36653_10_gram388_checked : box36653_10_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram387_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram388_run (by decide +kernel)

private def box36653_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram387_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram389_run0 : Option (Grid 11) := box36653_10_gram389_run0Rows.map Grid.ofRows
private theorem box36653_10_gram389_run0_eq : (box36653_10_gram387_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram389_run0 := by decide +kernel

private theorem box36653_10_gram389_run : box36653_10_gram387_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram389_run0 :=
  box36653_10_gram389_run0_eq

private def box36653_10_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram389_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram389_left : Option (Grid 11) := box36653_10_gram389_leftRows.map Grid.ofRows
private theorem box36653_10_gram389_left_eq : splitChild? row36653Orientation.signs box36653_10_gram389_run0 0 0 0 8 (73693011649733) false = box36653_10_gram389_left := by decide +kernel

private def box36653_10_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram389_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram389_right : Option (Grid 11) := box36653_10_gram389_rightRows.map Grid.ofRows
private theorem box36653_10_gram389_right_eq : splitChild? row36653Orientation.signs box36653_10_gram389_run0 0 0 0 8 (73693011649733) true = box36653_10_gram389_right := by decide +kernel

private def box36653_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram389_left.bind (run row36653Orientation.signs 8 0x504154204263405143803240542042104286645354a14051548043805310a1856582405154805380318082508150))).map Grid.toRows)
private def box36653_10_gram390_run0 : Option (Grid 11) := box36653_10_gram390_run0Rows.map Grid.ofRows
private theorem box36653_10_gram390_run0_eq : (box36653_10_gram389_left.bind (run row36653Orientation.signs 8 0x504154204263405143803240542042104286645354a14051548043805310a1856582405154805380318082508150)) = box36653_10_gram390_run0 := by decide +kernel

private def box36653_10_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram390_run0.bind (run row36653Orientation.signs 8 0x504154204263405143803240542042104286645354a14051548043805310))).map Grid.toRows)
private def box36653_10_gram390_run8 : Option (Grid 11) := box36653_10_gram390_run8Rows.map Grid.ofRows
private theorem box36653_10_gram390_run8_eq : (box36653_10_gram390_run0.bind (run row36653Orientation.signs 8 0x504154204263405143803240542042104286645354a14051548043805310)) = box36653_10_gram390_run8 := by decide +kernel

private def box36653_10_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram390_run8.bind (run row36653Orientation.signs 7 0x5041542042634051438032405420))).map Grid.toRows)
private def box36653_10_gram390_run16 : Option (Grid 11) := box36653_10_gram390_run16Rows.map Grid.ofRows
private theorem box36653_10_gram390_run16_eq : (box36653_10_gram390_run8.bind (run row36653Orientation.signs 7 0x5041542042634051438032405420)) = box36653_10_gram390_run16 := by decide +kernel

private theorem box36653_10_gram390_run : box36653_10_gram389_left.bind (run row36653Orientation.signs 23 0x504154204263405143803240542042104286645354a14051548043805310a1856582405154805380318082508150) = box36653_10_gram390_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x504154204263405143803240542042104286645354a14051548043805310a1856582405154805380318082508150 box36653_10_gram390_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x504154204263405143803240542042104286645354a14051548043805310 box36653_10_gram390_run8_eq (box36653_10_gram390_run16_eq))

def box36653_10_gram390 : Tree 11 := .close 23 0x504154204263405143803240542042104286645354a14051548043805310a1856582405154805380318082508150
private theorem box36653_10_gram390_checked : box36653_10_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram389_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram390_run (by decide +kernel)

private def box36653_10_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram389_right.bind (run row36653Orientation.signs 8 0x43804051548054a1405154805310a185408131808150))).map Grid.toRows)
private def box36653_10_gram391_run0 : Option (Grid 11) := box36653_10_gram391_run0Rows.map Grid.ofRows
private theorem box36653_10_gram391_run0_eq : (box36653_10_gram389_right.bind (run row36653Orientation.signs 8 0x43804051548054a1405154805310a185408131808150)) = box36653_10_gram391_run0 := by decide +kernel

private def box36653_10_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram391_run0.bind (run row36653Orientation.signs 3 0x438040515480))).map Grid.toRows)
private def box36653_10_gram391_run8 : Option (Grid 11) := box36653_10_gram391_run8Rows.map Grid.ofRows
private theorem box36653_10_gram391_run8_eq : (box36653_10_gram391_run0.bind (run row36653Orientation.signs 3 0x438040515480)) = box36653_10_gram391_run8 := by decide +kernel

private theorem box36653_10_gram391_run : box36653_10_gram389_right.bind (run row36653Orientation.signs 11 0x43804051548054a1405154805310a185408131808150) = box36653_10_gram391_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43804051548054a1405154805310a185408131808150 box36653_10_gram391_run0_eq (box36653_10_gram391_run8_eq)

private def box36653_10_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram391_run8 0 0 5 8 (-23591716447108) false).map Grid.toRows)
private def box36653_10_gram391_left : Option (Grid 11) := box36653_10_gram391_leftRows.map Grid.ofRows
private theorem box36653_10_gram391_left_eq : splitChild? row36653Orientation.signs box36653_10_gram391_run8 0 0 5 8 (-23591716447108) false = box36653_10_gram391_left := by decide +kernel

private def box36653_10_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram391_run8 0 0 5 8 (-23591716447108) true).map Grid.toRows)
private def box36653_10_gram391_right : Option (Grid 11) := box36653_10_gram391_rightRows.map Grid.ofRows
private theorem box36653_10_gram391_right_eq : splitChild? row36653Orientation.signs box36653_10_gram391_run8 0 0 5 8 (-23591716447108) true = box36653_10_gram391_right := by decide +kernel

private theorem box36653_10_gram392_run : box36653_10_gram391_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram391_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram391_left

private def box36653_10_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram391_left 0 0 0 5 (186420925855643) false).map Grid.toRows)
private def box36653_10_gram392_left : Option (Grid 11) := box36653_10_gram392_leftRows.map Grid.ofRows
private theorem box36653_10_gram392_left_eq : splitChild? row36653Orientation.signs box36653_10_gram391_left 0 0 0 5 (186420925855643) false = box36653_10_gram392_left := by decide +kernel

private def box36653_10_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram391_left 0 0 0 5 (186420925855643) true).map Grid.toRows)
private def box36653_10_gram392_right : Option (Grid 11) := box36653_10_gram392_rightRows.map Grid.ofRows
private theorem box36653_10_gram392_right_eq : splitChild? row36653Orientation.signs box36653_10_gram391_left 0 0 0 5 (186420925855643) true = box36653_10_gram392_right := by decide +kernel

private def box36653_10_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram392_left.bind (run row36653Orientation.signs 8 0x2054546342636342653254a142514051324143214380324054204286a1846453658242514051548053803180825081502150))).map Grid.toRows)
private def box36653_10_gram393_run0 : Option (Grid 11) := box36653_10_gram393_run0Rows.map Grid.ofRows
private theorem box36653_10_gram393_run0_eq : (box36653_10_gram392_left.bind (run row36653Orientation.signs 8 0x2054546342636342653254a142514051324143214380324054204286a1846453658242514051548053803180825081502150)) = box36653_10_gram393_run0 := by decide +kernel

private def box36653_10_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram393_run0.bind (run row36653Orientation.signs 8 0x2054546342636342653254a142514051324143214380324054204286a18464536582))).map Grid.toRows)
private def box36653_10_gram393_run8 : Option (Grid 11) := box36653_10_gram393_run8Rows.map Grid.ofRows
private theorem box36653_10_gram393_run8_eq : (box36653_10_gram393_run0.bind (run row36653Orientation.signs 8 0x2054546342636342653254a142514051324143214380324054204286a18464536582)) = box36653_10_gram393_run8 := by decide +kernel

private def box36653_10_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram393_run8.bind (run row36653Orientation.signs 8 0x2054546342636342653254a1425140513241))).map Grid.toRows)
private def box36653_10_gram393_run16 : Option (Grid 11) := box36653_10_gram393_run16Rows.map Grid.ofRows
private theorem box36653_10_gram393_run16_eq : (box36653_10_gram393_run8.bind (run row36653Orientation.signs 8 0x2054546342636342653254a1425140513241)) = box36653_10_gram393_run16 := by decide +kernel

private def box36653_10_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram393_run16.bind (run row36653Orientation.signs 1 0x2054))).map Grid.toRows)
private def box36653_10_gram393_run24 : Option (Grid 11) := box36653_10_gram393_run24Rows.map Grid.ofRows
private theorem box36653_10_gram393_run24_eq : (box36653_10_gram393_run16.bind (run row36653Orientation.signs 1 0x2054)) = box36653_10_gram393_run24 := by decide +kernel

private theorem box36653_10_gram393_run : box36653_10_gram392_left.bind (run row36653Orientation.signs 25 0x2054546342636342653254a142514051324143214380324054204286a1846453658242514051548053803180825081502150) = box36653_10_gram393_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x2054546342636342653254a142514051324143214380324054204286a1846453658242514051548053803180825081502150 box36653_10_gram393_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x2054546342636342653254a142514051324143214380324054204286a18464536582 box36653_10_gram393_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x2054546342636342653254a1425140513241 box36653_10_gram393_run16_eq (box36653_10_gram393_run24_eq)))

def box36653_10_gram393 : Tree 11 := .close 25 0x2054546342636342653254a142514051324143214380324054204286a1846453658242514051548053803180825081502150
private theorem box36653_10_gram393_checked : box36653_10_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram392_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram393_run (by decide +kernel)

private def box36653_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram392_right.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a18564536582408153803180825081502150))).map Grid.toRows)
private def box36653_10_gram394_run0 : Option (Grid 11) := box36653_10_gram394_run0Rows.map Grid.ofRows
private theorem box36653_10_gram394_run0_eq : (box36653_10_gram392_right.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a18564536582408153803180825081502150)) = box36653_10_gram394_run0 := by decide +kernel

private def box36653_10_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram394_run0.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a185))).map Grid.toRows)
private def box36653_10_gram394_run8 : Option (Grid 11) := box36653_10_gram394_run8Rows.map Grid.ofRows
private theorem box36653_10_gram394_run8_eq : (box36653_10_gram394_run0.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a185)) = box36653_10_gram394_run8 := by decide +kernel

private def box36653_10_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram394_run8.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a052))).map Grid.toRows)
private def box36653_10_gram394_run16 : Option (Grid 11) := box36653_10_gram394_run16Rows.map Grid.ofRows
private theorem box36653_10_gram394_run16_eq : (box36653_10_gram394_run8.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a052)) = box36653_10_gram394_run16 := by decide +kernel

private def box36653_10_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram394_run16.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a84286))).map Grid.toRows)
private def box36653_10_gram394_run24 : Option (Grid 11) := box36653_10_gram394_run24Rows.map Grid.ofRows
private theorem box36653_10_gram394_run24_eq : (box36653_10_gram394_run16.bind (run row36653Orientation.signs 8 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a84286)) = box36653_10_gram394_run24 := by decide +kernel

private def box36653_10_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram394_run24.bind (run row36653Orientation.signs 8 0x4321324031204286645382536582326140518241542042104286618464536582))).map Grid.toRows)
private def box36653_10_gram394_run32 : Option (Grid 11) := box36653_10_gram394_run32Rows.map Grid.ofRows
private theorem box36653_10_gram394_run32_eq : (box36653_10_gram394_run24.bind (run row36653Orientation.signs 8 0x4321324031204286645382536582326140518241542042104286618464536582)) = box36653_10_gram394_run32 := by decide +kernel

private def box36653_10_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram394_run32.bind (run row36653Orientation.signs 8 0x43213240312042866453825365823261))).map Grid.toRows)
private def box36653_10_gram394_run40 : Option (Grid 11) := box36653_10_gram394_run40Rows.map Grid.ofRows
private theorem box36653_10_gram394_run40_eq : (box36653_10_gram394_run32.bind (run row36653Orientation.signs 8 0x43213240312042866453825365823261)) = box36653_10_gram394_run40 := by decide +kernel

private theorem box36653_10_gram394_run : box36653_10_gram392_right.bind (run row36653Orientation.signs 48 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a18564536582408153803180825081502150) = box36653_10_gram394_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a18564536582408153803180825081502150 box36653_10_gram394_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a185 box36653_10_gram394_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a052 box36653_10_gram394_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a84286 box36653_10_gram394_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x4321324031204286645382536582326140518241542042104286618464536582 box36653_10_gram394_run32_eq (box36653_10_gram394_run40_eq)))))

def box36653_10_gram394 : Tree 11 := .close 48 0x432132403120428664538253658232614051824154204210428661846453658261524051824143805420421053a8428640518241a3404286a08554636453a05254a1a2414380531042104286a285a18564536582408153803180825081502150
private theorem box36653_10_gram394_checked : box36653_10_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram392_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram394_run (by decide +kernel)

def box36653_10_gram392 : Tree 11 := .split 0 0x0 0 5 (186420925855643) box36653_10_gram393 box36653_10_gram394
private theorem box36653_10_gram392_checked : box36653_10_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram391_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram392_run box36653_10_gram392_left_eq box36653_10_gram392_right_eq box36653_10_gram393_checked box36653_10_gram394_checked

private def box36653_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram391_right.bind (run row36653Orientation.signs 8 0x42104286826565845463653264324051438032405420428682a543856453658242514051548053808250))).map Grid.toRows)
private def box36653_10_gram395_run0 : Option (Grid 11) := box36653_10_gram395_run0Rows.map Grid.ofRows
private theorem box36653_10_gram395_run0_eq : (box36653_10_gram391_right.bind (run row36653Orientation.signs 8 0x42104286826565845463653264324051438032405420428682a543856453658242514051548053808250)) = box36653_10_gram395_run0 := by decide +kernel

private def box36653_10_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram395_run0.bind (run row36653Orientation.signs 8 0x42104286826565845463653264324051438032405420428682a5))).map Grid.toRows)
private def box36653_10_gram395_run8 : Option (Grid 11) := box36653_10_gram395_run8Rows.map Grid.ofRows
private theorem box36653_10_gram395_run8_eq : (box36653_10_gram395_run0.bind (run row36653Orientation.signs 8 0x42104286826565845463653264324051438032405420428682a5)) = box36653_10_gram395_run8 := by decide +kernel

private def box36653_10_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram395_run8.bind (run row36653Orientation.signs 5 0x42104286826565845463))).map Grid.toRows)
private def box36653_10_gram395_run16 : Option (Grid 11) := box36653_10_gram395_run16Rows.map Grid.ofRows
private theorem box36653_10_gram395_run16_eq : (box36653_10_gram395_run8.bind (run row36653Orientation.signs 5 0x42104286826565845463)) = box36653_10_gram395_run16 := by decide +kernel

private theorem box36653_10_gram395_run : box36653_10_gram391_right.bind (run row36653Orientation.signs 21 0x42104286826565845463653264324051438032405420428682a543856453658242514051548053808250) = box36653_10_gram395_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x42104286826565845463653264324051438032405420428682a543856453658242514051548053808250 box36653_10_gram395_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x42104286826565845463653264324051438032405420428682a5 box36653_10_gram395_run8_eq (box36653_10_gram395_run16_eq))

def box36653_10_gram395 : Tree 11 := .close 21 0x42104286826565845463653264324051438032405420428682a543856453658242514051548053808250
private theorem box36653_10_gram395_checked : box36653_10_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram391_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram395_run (by decide +kernel)

def box36653_10_gram391 : Tree 11 := .split 11 0x43804051548054a1405154805310a185408131808150 5 8 (-23591716447108) box36653_10_gram392 box36653_10_gram395
private theorem box36653_10_gram391_checked : box36653_10_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram389_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram391_run box36653_10_gram391_left_eq box36653_10_gram391_right_eq box36653_10_gram392_checked box36653_10_gram395_checked

def box36653_10_gram389 : Tree 11 := .split 1 0x2150 0 8 (73693011649733) box36653_10_gram390 box36653_10_gram391
private theorem box36653_10_gram389_checked : box36653_10_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram387_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram389_run box36653_10_gram389_left_eq box36653_10_gram389_right_eq box36653_10_gram390_checked box36653_10_gram391_checked

def box36653_10_gram387 : Tree 11 := .split 1 0x4051 0 5 (173895602054986) box36653_10_gram388 box36653_10_gram389
private theorem box36653_10_gram387_checked : box36653_10_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram387_run box36653_10_gram387_left_eq box36653_10_gram387_right_eq box36653_10_gram388_checked box36653_10_gram389_checked

def box36653_10_gram341 : Tree 11 := .split 0 0x0 5 8 (-48642364048421) box36653_10_gram342 box36653_10_gram387
theorem box36653_10_gram341_checked : box36653_10_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram323_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram341_run box36653_10_gram341_left_eq box36653_10_gram341_right_eq box36653_10_gram342_checked box36653_10_gram387_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
