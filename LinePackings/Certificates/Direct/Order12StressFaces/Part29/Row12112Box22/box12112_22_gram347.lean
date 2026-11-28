module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram346_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_22_gram347_run0 : Option (Grid 12) := box12112_22_gram347_run0Rows.map Grid.ofRows
private theorem box12112_22_gram347_run0_eq : (box12112_22_gram346_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_22_gram347_run0 := by decide +kernel

private theorem box12112_22_gram347_run : box12112_22_gram346_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_22_gram347_run0 :=
  box12112_22_gram347_run0_eq

private def box12112_22_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram347_run0 0 0 3 6 (-52682235074837) false).map Grid.toRows)
private def box12112_22_gram347_left : Option (Grid 12) := box12112_22_gram347_leftRows.map Grid.ofRows
private theorem box12112_22_gram347_left_eq : splitChild? row12112Orientation.signs box12112_22_gram347_run0 0 0 3 6 (-52682235074837) false = box12112_22_gram347_left := by decide +kernel

private def box12112_22_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram347_run0 0 0 3 6 (-52682235074837) true).map Grid.toRows)
private def box12112_22_gram347_right : Option (Grid 12) := box12112_22_gram347_rightRows.map Grid.ofRows
private theorem box12112_22_gram347_right_eq : splitChild? row12112Orientation.signs box12112_22_gram347_run0 0 0 3 6 (-52682235074837) true = box12112_22_gram347_right := by decide +kernel

private def box12112_22_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram347_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_22_gram348_run0 : Option (Grid 12) := box12112_22_gram348_run0Rows.map Grid.ofRows
private theorem box12112_22_gram348_run0_eq : (box12112_22_gram347_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_22_gram348_run0 := by decide +kernel

private theorem box12112_22_gram348_run : box12112_22_gram347_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_22_gram348_run0 :=
  box12112_22_gram348_run0_eq

private def box12112_22_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram348_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram348_left : Option (Grid 12) := box12112_22_gram348_leftRows.map Grid.ofRows
private theorem box12112_22_gram348_left_eq : splitChild? row12112Orientation.signs box12112_22_gram348_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram348_left := by decide +kernel

private def box12112_22_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram348_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram348_right : Option (Grid 12) := box12112_22_gram348_rightRows.map Grid.ofRows
private theorem box12112_22_gram348_right_eq : splitChild? row12112Orientation.signs box12112_22_gram348_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram348_right := by decide +kernel

private theorem box12112_22_gram349_run : box12112_22_gram348_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram348_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram348_left

private def box12112_22_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram348_left 0 0 2 3 (41511699537808) false).map Grid.toRows)
private def box12112_22_gram349_left : Option (Grid 12) := box12112_22_gram349_leftRows.map Grid.ofRows
private theorem box12112_22_gram349_left_eq : splitChild? row12112Orientation.signs box12112_22_gram348_left 0 0 2 3 (41511699537808) false = box12112_22_gram349_left := by decide +kernel

private def box12112_22_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram348_left 0 0 2 3 (41511699537808) true).map Grid.toRows)
private def box12112_22_gram349_right : Option (Grid 12) := box12112_22_gram349_rightRows.map Grid.ofRows
private theorem box12112_22_gram349_right_eq : splitChild? row12112Orientation.signs box12112_22_gram348_left 0 0 2 3 (41511699537808) true = box12112_22_gram349_right := by decide +kernel

private def box12112_22_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram349_left.bind (run row12112Orientation.signs 15 0x843140314310403143104031431040314381813292868163863261322130))).map Grid.toRows)
private def box12112_22_gram350_run0 : Option (Grid 12) := box12112_22_gram350_run0Rows.map Grid.ofRows
private theorem box12112_22_gram350_run0_eq : (box12112_22_gram349_left.bind (run row12112Orientation.signs 15 0x843140314310403143104031431040314381813292868163863261322130)) = box12112_22_gram350_run0 := by decide +kernel

private theorem box12112_22_gram350_run : box12112_22_gram349_left.bind (run row12112Orientation.signs 15 0x843140314310403143104031431040314381813292868163863261322130) = box12112_22_gram350_run0 :=
  box12112_22_gram350_run0_eq

private def box12112_22_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram350_run0 0 0 3 6 (-64533081944977) false).map Grid.toRows)
private def box12112_22_gram350_left : Option (Grid 12) := box12112_22_gram350_leftRows.map Grid.ofRows
private theorem box12112_22_gram350_left_eq : splitChild? row12112Orientation.signs box12112_22_gram350_run0 0 0 3 6 (-64533081944977) false = box12112_22_gram350_left := by decide +kernel

private def box12112_22_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram350_run0 0 0 3 6 (-64533081944977) true).map Grid.toRows)
private def box12112_22_gram350_right : Option (Grid 12) := box12112_22_gram350_rightRows.map Grid.ofRows
private theorem box12112_22_gram350_right_eq : splitChild? row12112Orientation.signs box12112_22_gram350_run0 0 0 3 6 (-64533081944977) true = box12112_22_gram350_right := by decide +kernel

private def box12112_22_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram350_left.bind (run row12112Orientation.signs 7 0x4231648042969283936260326480))).map Grid.toRows)
private def box12112_22_gram351_run0 : Option (Grid 12) := box12112_22_gram351_run0Rows.map Grid.ofRows
private theorem box12112_22_gram351_run0_eq : (box12112_22_gram350_left.bind (run row12112Orientation.signs 7 0x4231648042969283936260326480)) = box12112_22_gram351_run0 := by decide +kernel

private theorem box12112_22_gram351_run : box12112_22_gram350_left.bind (run row12112Orientation.signs 7 0x4231648042969283936260326480) = box12112_22_gram351_run0 :=
  box12112_22_gram351_run0_eq

private def box12112_22_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram351_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram351_left : Option (Grid 12) := box12112_22_gram351_leftRows.map Grid.ofRows
private theorem box12112_22_gram351_left_eq : splitChild? row12112Orientation.signs box12112_22_gram351_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram351_left := by decide +kernel

private def box12112_22_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram351_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram351_right : Option (Grid 12) := box12112_22_gram351_rightRows.map Grid.ofRows
private theorem box12112_22_gram351_right_eq : splitChild? row12112Orientation.signs box12112_22_gram351_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram351_right := by decide +kernel

private def box12112_22_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram351_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632))).map Grid.toRows)
private def box12112_22_gram352_run0 : Option (Grid 12) := box12112_22_gram352_run0Rows.map Grid.ofRows
private theorem box12112_22_gram352_run0_eq : (box12112_22_gram351_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632)) = box12112_22_gram352_run0 := by decide +kernel

private theorem box12112_22_gram352_run : box12112_22_gram351_left.bind (run row12112Orientation.signs 9 0x829692769285768372839563658253828632) = box12112_22_gram352_run0 :=
  box12112_22_gram352_run0_eq

def box12112_22_gram352 : Tree 12 := .close 9 0x829692769285768372839563658253828632
private theorem box12112_22_gram352_checked : box12112_22_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram352_run (by decide +kernel)

private def box12112_22_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram351_right.bind (run row12112Orientation.signs 13 0x9683864343829362843243814281843143214296928686328132))).map Grid.toRows)
private def box12112_22_gram353_run0 : Option (Grid 12) := box12112_22_gram353_run0Rows.map Grid.ofRows
private theorem box12112_22_gram353_run0_eq : (box12112_22_gram351_right.bind (run row12112Orientation.signs 13 0x9683864343829362843243814281843143214296928686328132)) = box12112_22_gram353_run0 := by decide +kernel

private theorem box12112_22_gram353_run : box12112_22_gram351_right.bind (run row12112Orientation.signs 13 0x9683864343829362843243814281843143214296928686328132) = box12112_22_gram353_run0 :=
  box12112_22_gram353_run0_eq

def box12112_22_gram353 : Tree 12 := .close 13 0x9683864343829362843243814281843143214296928686328132
private theorem box12112_22_gram353_checked : box12112_22_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram353_run (by decide +kernel)

def box12112_22_gram351 : Tree 12 := .split 7 0x4231648042969283936260326480 2 8 (-105357406632723) box12112_22_gram352 box12112_22_gram353
private theorem box12112_22_gram351_checked : box12112_22_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram351_run box12112_22_gram351_left_eq box12112_22_gram351_right_eq box12112_22_gram352_checked box12112_22_gram353_checked

private def box12112_22_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram350_right.bind (run row12112Orientation.signs 25 0x6184648384638643438242818431432142636481843143214263648184314231431042969283936286326132403164804310))).map Grid.toRows)
private def box12112_22_gram354_run0 : Option (Grid 12) := box12112_22_gram354_run0Rows.map Grid.ofRows
private theorem box12112_22_gram354_run0_eq : (box12112_22_gram350_right.bind (run row12112Orientation.signs 25 0x6184648384638643438242818431432142636481843143214263648184314231431042969283936286326132403164804310)) = box12112_22_gram354_run0 := by decide +kernel

private theorem box12112_22_gram354_run : box12112_22_gram350_right.bind (run row12112Orientation.signs 25 0x6184648384638643438242818431432142636481843143214263648184314231431042969283936286326132403164804310) = box12112_22_gram354_run0 :=
  box12112_22_gram354_run0_eq

def box12112_22_gram354 : Tree 12 := .close 25 0x6184648384638643438242818431432142636481843143214263648184314231431042969283936286326132403164804310
private theorem box12112_22_gram354_checked : box12112_22_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram354_run (by decide +kernel)

def box12112_22_gram350 : Tree 12 := .split 15 0x843140314310403143104031431040314381813292868163863261322130 3 6 (-64533081944977) box12112_22_gram351 box12112_22_gram354
private theorem box12112_22_gram350_checked : box12112_22_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram350_run box12112_22_gram350_left_eq box12112_22_gram350_right_eq box12112_22_gram351_checked box12112_22_gram354_checked

private def box12112_22_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram349_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130))).map Grid.toRows)
private def box12112_22_gram355_run0 : Option (Grid 12) := box12112_22_gram355_run0Rows.map Grid.ofRows
private theorem box12112_22_gram355_run0_eq : (box12112_22_gram349_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130)) = box12112_22_gram355_run0 := by decide +kernel

private theorem box12112_22_gram355_run : box12112_22_gram349_right.bind (run row12112Orientation.signs 9 0x928393625132927172835382516261322130) = box12112_22_gram355_run0 :=
  box12112_22_gram355_run0_eq

private def box12112_22_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram355_run0 0 0 3 6 (-64533081944977) false).map Grid.toRows)
private def box12112_22_gram355_left : Option (Grid 12) := box12112_22_gram355_leftRows.map Grid.ofRows
private theorem box12112_22_gram355_left_eq : splitChild? row12112Orientation.signs box12112_22_gram355_run0 0 0 3 6 (-64533081944977) false = box12112_22_gram355_left := by decide +kernel

private def box12112_22_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram355_run0 0 0 3 6 (-64533081944977) true).map Grid.toRows)
private def box12112_22_gram355_right : Option (Grid 12) := box12112_22_gram355_rightRows.map Grid.ofRows
private theorem box12112_22_gram355_right_eq : splitChild? row12112Orientation.signs box12112_22_gram355_run0 0 0 3 6 (-64533081944977) true = box12112_22_gram355_right := by decide +kernel

private def box12112_22_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram355_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563956286326532))).map Grid.toRows)
private def box12112_22_gram356_run0 : Option (Grid 12) := box12112_22_gram356_run0Rows.map Grid.ofRows
private theorem box12112_22_gram356_run0_eq : (box12112_22_gram355_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563956286326532)) = box12112_22_gram356_run0 := by decide +kernel

private theorem box12112_22_gram356_run : box12112_22_gram355_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563956286326532) = box12112_22_gram356_run0 :=
  box12112_22_gram356_run0_eq

def box12112_22_gram356 : Tree 12 := .close 10 0x9862865265988296928692859563956286326532
private theorem box12112_22_gram356_checked : box12112_22_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram356_run (by decide +kernel)

private def box12112_22_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram355_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_22_gram357_run0 : Option (Grid 12) := box12112_22_gram357_run0Rows.map Grid.ofRows
private theorem box12112_22_gram357_run0_eq : (box12112_22_gram355_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_22_gram357_run0 := by decide +kernel

private theorem box12112_22_gram357_run : box12112_22_gram355_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_22_gram357_run0 :=
  box12112_22_gram357_run0_eq

private def box12112_22_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram357_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram357_left : Option (Grid 12) := box12112_22_gram357_leftRows.map Grid.ofRows
private theorem box12112_22_gram357_left_eq : splitChild? row12112Orientation.signs box12112_22_gram357_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram357_left := by decide +kernel

private def box12112_22_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram357_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram357_right : Option (Grid 12) := box12112_22_gram357_rightRows.map Grid.ofRows
private theorem box12112_22_gram357_right_eq : splitChild? row12112Orientation.signs box12112_22_gram357_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram357_right := by decide +kernel

private def box12112_22_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram357_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632))).map Grid.toRows)
private def box12112_22_gram358_run0 : Option (Grid 12) := box12112_22_gram358_run0Rows.map Grid.ofRows
private theorem box12112_22_gram358_run0_eq : (box12112_22_gram357_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632)) = box12112_22_gram358_run0 := by decide +kernel

private theorem box12112_22_gram358_run : box12112_22_gram357_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632) = box12112_22_gram358_run0 :=
  box12112_22_gram358_run0_eq

def box12112_22_gram358 : Tree 12 := .close 8 0x82969286928595639582658253828632
private theorem box12112_22_gram358_checked : box12112_22_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram358_run (by decide +kernel)

private def box12112_22_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram357_right.bind (run row12112Orientation.signs 20 0x61946482845242314310918243814251405154969286428595639582658253825182508286328132))).map Grid.toRows)
private def box12112_22_gram359_run0 : Option (Grid 12) := box12112_22_gram359_run0Rows.map Grid.ofRows
private theorem box12112_22_gram359_run0_eq : (box12112_22_gram357_right.bind (run row12112Orientation.signs 20 0x61946482845242314310918243814251405154969286428595639582658253825182508286328132)) = box12112_22_gram359_run0 := by decide +kernel

private theorem box12112_22_gram359_run : box12112_22_gram357_right.bind (run row12112Orientation.signs 20 0x61946482845242314310918243814251405154969286428595639582658253825182508286328132) = box12112_22_gram359_run0 :=
  box12112_22_gram359_run0_eq

def box12112_22_gram359 : Tree 12 := .close 20 0x61946482845242314310918243814251405154969286428595639582658253825182508286328132
private theorem box12112_22_gram359_checked : box12112_22_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram359_run (by decide +kernel)

def box12112_22_gram357 : Tree 12 := .split 2 0x65326132 2 8 (-105357406632723) box12112_22_gram358 box12112_22_gram359
private theorem box12112_22_gram357_checked : box12112_22_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram355_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram357_run box12112_22_gram357_left_eq box12112_22_gram357_right_eq box12112_22_gram358_checked box12112_22_gram359_checked

def box12112_22_gram355 : Tree 12 := .split 9 0x928393625132927172835382516261322130 3 6 (-64533081944977) box12112_22_gram356 box12112_22_gram357
private theorem box12112_22_gram355_checked : box12112_22_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram355_run box12112_22_gram355_left_eq box12112_22_gram355_right_eq box12112_22_gram356_checked box12112_22_gram357_checked

def box12112_22_gram349 : Tree 12 := .split 0 0x0 2 3 (41511699537808) box12112_22_gram350 box12112_22_gram355
private theorem box12112_22_gram349_checked : box12112_22_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram349_run box12112_22_gram349_left_eq box12112_22_gram349_right_eq box12112_22_gram350_checked box12112_22_gram355_checked

private def box12112_22_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram348_right.bind (run row12112Orientation.signs 4 0x9286863242858652))).map Grid.toRows)
private def box12112_22_gram360_run0 : Option (Grid 12) := box12112_22_gram360_run0Rows.map Grid.ofRows
private theorem box12112_22_gram360_run0_eq : (box12112_22_gram348_right.bind (run row12112Orientation.signs 4 0x9286863242858652)) = box12112_22_gram360_run0 := by decide +kernel

private theorem box12112_22_gram360_run : box12112_22_gram348_right.bind (run row12112Orientation.signs 4 0x9286863242858652) = box12112_22_gram360_run0 :=
  box12112_22_gram360_run0_eq

private def box12112_22_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram360_run0 0 0 2 3 (41511699537808) false).map Grid.toRows)
private def box12112_22_gram360_left : Option (Grid 12) := box12112_22_gram360_leftRows.map Grid.ofRows
private theorem box12112_22_gram360_left_eq : splitChild? row12112Orientation.signs box12112_22_gram360_run0 0 0 2 3 (41511699537808) false = box12112_22_gram360_left := by decide +kernel

private def box12112_22_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram360_run0 0 0 2 3 (41511699537808) true).map Grid.toRows)
private def box12112_22_gram360_right : Option (Grid 12) := box12112_22_gram360_rightRows.map Grid.ofRows
private theorem box12112_22_gram360_right_eq : splitChild? row12112Orientation.signs box12112_22_gram360_run0 0 0 2 3 (41511699537808) true = box12112_22_gram360_right := by decide +kernel

private def box12112_22_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram360_left.bind (run row12112Orientation.signs 25 0x8643843286418431423164804310429661328431403164802180431043814031813243812180928381639362863261322130))).map Grid.toRows)
private def box12112_22_gram361_run0 : Option (Grid 12) := box12112_22_gram361_run0Rows.map Grid.ofRows
private theorem box12112_22_gram361_run0_eq : (box12112_22_gram360_left.bind (run row12112Orientation.signs 25 0x8643843286418431423164804310429661328431403164802180431043814031813243812180928381639362863261322130)) = box12112_22_gram361_run0 := by decide +kernel

private theorem box12112_22_gram361_run : box12112_22_gram360_left.bind (run row12112Orientation.signs 25 0x8643843286418431423164804310429661328431403164802180431043814031813243812180928381639362863261322130) = box12112_22_gram361_run0 :=
  box12112_22_gram361_run0_eq

def box12112_22_gram361 : Tree 12 := .close 25 0x8643843286418431423164804310429661328431403164802180431043814031813243812180928381639362863261322130
private theorem box12112_22_gram361_checked : box12112_22_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram361_run (by decide +kernel)

private def box12112_22_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram360_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_22_gram362_run0 : Option (Grid 12) := box12112_22_gram362_run0Rows.map Grid.ofRows
private theorem box12112_22_gram362_run0_eq : (box12112_22_gram360_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_22_gram362_run0 := by decide +kernel

private theorem box12112_22_gram362_run : box12112_22_gram360_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_22_gram362_run0 :=
  box12112_22_gram362_run0_eq

def box12112_22_gram362 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_22_gram362_checked : box12112_22_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram362_run (by decide +kernel)

def box12112_22_gram360 : Tree 12 := .split 4 0x9286863242858652 2 3 (41511699537808) box12112_22_gram361 box12112_22_gram362
private theorem box12112_22_gram360_checked : box12112_22_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram360_run box12112_22_gram360_left_eq box12112_22_gram360_right_eq box12112_22_gram361_checked box12112_22_gram362_checked

def box12112_22_gram348 : Tree 12 := .split 2 0x61306032 2 8 (-93948630028777) box12112_22_gram349 box12112_22_gram360
private theorem box12112_22_gram348_checked : box12112_22_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram348_run box12112_22_gram348_left_eq box12112_22_gram348_right_eq box12112_22_gram349_checked box12112_22_gram360_checked

private def box12112_22_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram347_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_22_gram363_run0 : Option (Grid 12) := box12112_22_gram363_run0Rows.map Grid.ofRows
private theorem box12112_22_gram363_run0_eq : (box12112_22_gram347_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_22_gram363_run0 := by decide +kernel

private theorem box12112_22_gram363_run : box12112_22_gram347_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_22_gram363_run0 :=
  box12112_22_gram363_run0_eq

private def box12112_22_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram363_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram363_left : Option (Grid 12) := box12112_22_gram363_leftRows.map Grid.ofRows
private theorem box12112_22_gram363_left_eq : splitChild? row12112Orientation.signs box12112_22_gram363_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram363_left := by decide +kernel

private def box12112_22_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram363_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram363_right : Option (Grid 12) := box12112_22_gram363_rightRows.map Grid.ofRows
private theorem box12112_22_gram363_right_eq : splitChild? row12112Orientation.signs box12112_22_gram363_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram363_right := by decide +kernel

private theorem box12112_22_gram364_run : box12112_22_gram363_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram363_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram363_left

private def box12112_22_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram363_left 0 0 2 3 (41511699537808) false).map Grid.toRows)
private def box12112_22_gram364_left : Option (Grid 12) := box12112_22_gram364_leftRows.map Grid.ofRows
private theorem box12112_22_gram364_left_eq : splitChild? row12112Orientation.signs box12112_22_gram363_left 0 0 2 3 (41511699537808) false = box12112_22_gram364_left := by decide +kernel

private def box12112_22_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram363_left 0 0 2 3 (41511699537808) true).map Grid.toRows)
private def box12112_22_gram364_right : Option (Grid 12) := box12112_22_gram364_rightRows.map Grid.ofRows
private theorem box12112_22_gram364_right_eq : splitChild? row12112Orientation.signs box12112_22_gram363_left 0 0 2 3 (41511699537808) true = box12112_22_gram364_right := by decide +kernel

private def box12112_22_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram364_left.bind (run row12112Orientation.signs 32 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b83265328431403164804310b3875386b873b263b8324031b387b873b263b372b8324381b3879283b873b863b263b372936281329286b276768372838163516286326532613260322130))).map Grid.toRows)
private def box12112_22_gram365_run0 : Option (Grid 12) := box12112_22_gram365_run0Rows.map Grid.ofRows
private theorem box12112_22_gram365_run0_eq : (box12112_22_gram364_left.bind (run row12112Orientation.signs 32 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b83265328431403164804310b3875386b873b263b8324031b387b873b263b372b8324381b3879283b873b863b263b372936281329286b276768372838163516286326532613260322130)) = box12112_22_gram365_run0 := by decide +kernel

private def box12112_22_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram365_run0.bind (run row12112Orientation.signs 32 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b8326532843140316480))).map Grid.toRows)
private def box12112_22_gram365_run32 : Option (Grid 12) := box12112_22_gram365_run32Rows.map Grid.ofRows
private theorem box12112_22_gram365_run32_eq : (box12112_22_gram365_run0.bind (run row12112Orientation.signs 32 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b8326532843140316480)) = box12112_22_gram365_run32 := by decide +kernel

private def box12112_22_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram365_run32.bind (run row12112Orientation.signs 10 0xb43242314321b3874296928686b3b873b273b263))).map Grid.toRows)
private def box12112_22_gram365_run64 : Option (Grid 12) := box12112_22_gram365_run64Rows.map Grid.ofRows
private theorem box12112_22_gram365_run64_eq : (box12112_22_gram365_run32.bind (run row12112Orientation.signs 10 0xb43242314321b3874296928686b3b873b273b263)) = box12112_22_gram365_run64 := by decide +kernel

private theorem box12112_22_gram365_run : box12112_22_gram364_left.bind (run row12112Orientation.signs 74 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b83265328431403164804310b3875386b873b263b8324031b387b873b263b372b8324381b3879283b873b863b263b372936281329286b276768372838163516286326532613260322130) = box12112_22_gram365_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b83265328431403164804310b3875386b873b263b8324031b387b873b263b372b8324381b3879283b873b863b263b372936281329286b276768372838163516286326532613260322130 box12112_22_gram365_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b8326532843140316480 box12112_22_gram365_run32_eq (box12112_22_gram365_run64_eq))

def box12112_22_gram365 : Tree 12 := .close 74 0xb43242314321b3874296928686b3b873b273b263645343b2b83265324251431054bab3874296538686b3b873b273b263b832b532b4325132403164804310b38742965386b873b2635163b83265328431403164804310b3875386b873b263b8324031b387b873b263b372b8324381b3879283b873b863b263b372936281329286b276768372838163516286326532613260322130
private theorem box12112_22_gram365_checked : box12112_22_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram365_run (by decide +kernel)

private def box12112_22_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram364_right.bind (run row12112Orientation.signs 6 0x9271b1657283516261322130))).map Grid.toRows)
private def box12112_22_gram366_run0 : Option (Grid 12) := box12112_22_gram366_run0Rows.map Grid.ofRows
private theorem box12112_22_gram366_run0_eq : (box12112_22_gram364_right.bind (run row12112Orientation.signs 6 0x9271b1657283516261322130)) = box12112_22_gram366_run0 := by decide +kernel

private theorem box12112_22_gram366_run : box12112_22_gram364_right.bind (run row12112Orientation.signs 6 0x9271b1657283516261322130) = box12112_22_gram366_run0 :=
  box12112_22_gram366_run0_eq

private def box12112_22_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram366_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram366_left : Option (Grid 12) := box12112_22_gram366_leftRows.map Grid.ofRows
private theorem box12112_22_gram366_left_eq : splitChild? row12112Orientation.signs box12112_22_gram366_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram366_left := by decide +kernel

private def box12112_22_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram366_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram366_right : Option (Grid 12) := box12112_22_gram366_rightRows.map Grid.ofRows
private theorem box12112_22_gram366_right_eq : splitChild? row12112Orientation.signs box12112_22_gram366_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram366_right := by decide +kernel

private def box12112_22_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram366_left.bind (run row12112Orientation.signs 5 0xb3767683936286326032))).map Grid.toRows)
private def box12112_22_gram367_run0 : Option (Grid 12) := box12112_22_gram367_run0Rows.map Grid.ofRows
private theorem box12112_22_gram367_run0_eq : (box12112_22_gram366_left.bind (run row12112Orientation.signs 5 0xb3767683936286326032)) = box12112_22_gram367_run0 := by decide +kernel

private theorem box12112_22_gram367_run : box12112_22_gram366_left.bind (run row12112Orientation.signs 5 0xb3767683936286326032) = box12112_22_gram367_run0 :=
  box12112_22_gram367_run0_eq

private def box12112_22_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram367_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram367_left : Option (Grid 12) := box12112_22_gram367_leftRows.map Grid.ofRows
private theorem box12112_22_gram367_left_eq : splitChild? row12112Orientation.signs box12112_22_gram367_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram367_left := by decide +kernel

private def box12112_22_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram367_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram367_right : Option (Grid 12) := box12112_22_gram367_rightRows.map Grid.ofRows
private theorem box12112_22_gram367_right_eq : splitChild? row12112Orientation.signs box12112_22_gram367_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram367_right := by decide +kernel

private def box12112_22_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram367_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632))).map Grid.toRows)
private def box12112_22_gram368_run0 : Option (Grid 12) := box12112_22_gram368_run0Rows.map Grid.ofRows
private theorem box12112_22_gram368_run0_eq : (box12112_22_gram367_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632)) = box12112_22_gram368_run0 := by decide +kernel

private theorem box12112_22_gram368_run : box12112_22_gram367_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632) = box12112_22_gram368_run0 :=
  box12112_22_gram368_run0_eq

private def box12112_22_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram368_run0 0 0 2 3 (49519564104163) false).map Grid.toRows)
private def box12112_22_gram368_left : Option (Grid 12) := box12112_22_gram368_leftRows.map Grid.ofRows
private theorem box12112_22_gram368_left_eq : splitChild? row12112Orientation.signs box12112_22_gram368_run0 0 0 2 3 (49519564104163) false = box12112_22_gram368_left := by decide +kernel

private def box12112_22_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram368_run0 0 0 2 3 (49519564104163) true).map Grid.toRows)
private def box12112_22_gram368_right : Option (Grid 12) := box12112_22_gram368_rightRows.map Grid.ofRows
private theorem box12112_22_gram368_right_eq : splitChild? row12112Orientation.signs box12112_22_gram368_run0 0 0 2 3 (49519564104163) true = box12112_22_gram368_right := by decide +kernel

private def box12112_22_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram368_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_22_gram369_run0 : Option (Grid 12) := box12112_22_gram369_run0Rows.map Grid.ofRows
private theorem box12112_22_gram369_run0_eq : (box12112_22_gram368_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b37286326532b132813251322130)) = box12112_22_gram369_run0 := by decide +kernel

private theorem box12112_22_gram369_run : box12112_22_gram368_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b37286326532b132813251322130) = box12112_22_gram369_run0 :=
  box12112_22_gram369_run0_eq

def box12112_22_gram369 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b37286326532b132813251322130
private theorem box12112_22_gram369_checked : box12112_22_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram369_run (by decide +kernel)

private def box12112_22_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram368_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3728132713251322130))).map Grid.toRows)
private def box12112_22_gram370_run0 : Option (Grid 12) := box12112_22_gram370_run0Rows.map Grid.ofRows
private theorem box12112_22_gram370_run0_eq : (box12112_22_gram368_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3728132713251322130)) = box12112_22_gram370_run0 := by decide +kernel

private theorem box12112_22_gram370_run : box12112_22_gram368_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3728132713251322130) = box12112_22_gram370_run0 :=
  box12112_22_gram370_run0_eq

def box12112_22_gram370 : Tree 12 := .close 13 0x21b7b1a5a1947283b563538291825182b3728132713251322130
private theorem box12112_22_gram370_checked : box12112_22_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram370_run (by decide +kernel)

def box12112_22_gram368 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37292867283b26365828632 2 3 (49519564104163) box12112_22_gram369 box12112_22_gram370
private theorem box12112_22_gram368_checked : box12112_22_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram368_run box12112_22_gram368_left_eq box12112_22_gram368_right_eq box12112_22_gram369_checked box12112_22_gram370_checked

private def box12112_22_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram367_right.bind (run row12112Orientation.signs 14 0x86418431432142966194648043104031438192839182863281328032))).map Grid.toRows)
private def box12112_22_gram371_run0 : Option (Grid 12) := box12112_22_gram371_run0Rows.map Grid.ofRows
private theorem box12112_22_gram371_run0_eq : (box12112_22_gram367_right.bind (run row12112Orientation.signs 14 0x86418431432142966194648043104031438192839182863281328032)) = box12112_22_gram371_run0 := by decide +kernel

private theorem box12112_22_gram371_run : box12112_22_gram367_right.bind (run row12112Orientation.signs 14 0x86418431432142966194648043104031438192839182863281328032) = box12112_22_gram371_run0 :=
  box12112_22_gram371_run0_eq

def box12112_22_gram371 : Tree 12 := .close 14 0x86418431432142966194648043104031438192839182863281328032
private theorem box12112_22_gram371_checked : box12112_22_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram367_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram371_run (by decide +kernel)

def box12112_22_gram367 : Tree 12 := .split 5 0xb3767683936286326032 2 8 (-105357406632723) box12112_22_gram368 box12112_22_gram371
private theorem box12112_22_gram367_checked : box12112_22_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram367_run box12112_22_gram367_left_eq box12112_22_gram367_right_eq box12112_22_gram368_checked box12112_22_gram371_checked

private def box12112_22_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram366_right.bind (run row12112Orientation.signs 5 0xb2767683863265326132))).map Grid.toRows)
private def box12112_22_gram372_run0 : Option (Grid 12) := box12112_22_gram372_run0Rows.map Grid.ofRows
private theorem box12112_22_gram372_run0_eq : (box12112_22_gram366_right.bind (run row12112Orientation.signs 5 0xb2767683863265326132)) = box12112_22_gram372_run0 := by decide +kernel

private theorem box12112_22_gram372_run : box12112_22_gram366_right.bind (run row12112Orientation.signs 5 0xb2767683863265326132) = box12112_22_gram372_run0 :=
  box12112_22_gram372_run0_eq

private def box12112_22_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram372_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram372_left : Option (Grid 12) := box12112_22_gram372_leftRows.map Grid.ofRows
private theorem box12112_22_gram372_left_eq : splitChild? row12112Orientation.signs box12112_22_gram372_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram372_left := by decide +kernel

private def box12112_22_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram372_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram372_right : Option (Grid 12) := box12112_22_gram372_rightRows.map Grid.ofRows
private theorem box12112_22_gram372_right_eq : splitChild? row12112Orientation.signs box12112_22_gram372_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram372_right := by decide +kernel

private def box12112_22_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram372_left.bind (run row12112Orientation.signs 19 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372653251327283b2635382b372))).map Grid.toRows)
private def box12112_22_gram373_run0 : Option (Grid 12) := box12112_22_gram373_run0Rows.map Grid.ofRows
private theorem box12112_22_gram373_run0_eq : (box12112_22_gram372_left.bind (run row12112Orientation.signs 19 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372653251327283b2635382b372)) = box12112_22_gram373_run0 := by decide +kernel

private theorem box12112_22_gram373_run : box12112_22_gram372_left.bind (run row12112Orientation.signs 19 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372653251327283b2635382b372) = box12112_22_gram373_run0 :=
  box12112_22_gram373_run0_eq

private def box12112_22_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram373_run0 0 0 2 3 (49519564104163) false).map Grid.toRows)
private def box12112_22_gram373_left : Option (Grid 12) := box12112_22_gram373_leftRows.map Grid.ofRows
private theorem box12112_22_gram373_left_eq : splitChild? row12112Orientation.signs box12112_22_gram373_run0 0 0 2 3 (49519564104163) false = box12112_22_gram373_left := by decide +kernel

private def box12112_22_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram373_run0 0 0 2 3 (49519564104163) true).map Grid.toRows)
private def box12112_22_gram373_right : Option (Grid 12) := box12112_22_gram373_rightRows.map Grid.ofRows
private theorem box12112_22_gram373_right_eq : splitChild? row12112Orientation.signs box12112_22_gram373_run0 0 0 2 3 (49519564104163) true = box12112_22_gram373_right := by decide +kernel

private def box12112_22_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram373_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532813271325132a2512130))).map Grid.toRows)
private def box12112_22_gram374_run0 : Option (Grid 12) := box12112_22_gram374_run0Rows.map Grid.ofRows
private theorem box12112_22_gram374_run0_eq : (box12112_22_gram373_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532813271325132a2512130)) = box12112_22_gram374_run0 := by decide +kernel

private theorem box12112_22_gram374_run : box12112_22_gram373_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532813271325132a2512130) = box12112_22_gram374_run0 :=
  box12112_22_gram374_run0_eq

def box12112_22_gram374 : Tree 12 := .close 15 0x21b7b1a57283b563b26353825182b372a1526532813271325132a2512130
private theorem box12112_22_gram374_checked : box12112_22_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram374_run (by decide +kernel)

private def box12112_22_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram373_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b56391825182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_22_gram375_run0 : Option (Grid 12) := box12112_22_gram375_run0Rows.map Grid.ofRows
private theorem box12112_22_gram375_run0_eq : (box12112_22_gram373_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b56391825182b372a15265328132713251322130)) = box12112_22_gram375_run0 := by decide +kernel

private theorem box12112_22_gram375_run : box12112_22_gram373_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b56391825182b372a15265328132713251322130) = box12112_22_gram375_run0 :=
  box12112_22_gram375_run0_eq

def box12112_22_gram375 : Tree 12 := .close 14 0x21b7b1a5a1947283b56391825182b372a15265328132713251322130
private theorem box12112_22_gram375_checked : box12112_22_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram375_run (by decide +kernel)

def box12112_22_gram373 : Tree 12 := .split 19 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372653251327283b2635382b372 2 3 (49519564104163) box12112_22_gram374 box12112_22_gram375
private theorem box12112_22_gram373_checked : box12112_22_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram372_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram373_run box12112_22_gram373_left_eq box12112_22_gram373_right_eq box12112_22_gram374_checked box12112_22_gram375_checked

private def box12112_22_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram372_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132))).map Grid.toRows)
private def box12112_22_gram376_run0 : Option (Grid 12) := box12112_22_gram376_run0Rows.map Grid.ofRows
private theorem box12112_22_gram376_run0_eq : (box12112_22_gram372_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132)) = box12112_22_gram376_run0 := by decide +kernel

private theorem box12112_22_gram376_run : box12112_22_gram372_right.bind (run row12112Orientation.signs 12 0x432143984285936284614251549695866582518286328132) = box12112_22_gram376_run0 :=
  box12112_22_gram376_run0_eq

def box12112_22_gram376 : Tree 12 := .close 12 0x432143984285936284614251549695866582518286328132
private theorem box12112_22_gram376_checked : box12112_22_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram376_run (by decide +kernel)

def box12112_22_gram372 : Tree 12 := .split 5 0xb2767683863265326132 2 8 (-105357406632723) box12112_22_gram373 box12112_22_gram376
private theorem box12112_22_gram372_checked : box12112_22_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram372_run box12112_22_gram372_left_eq box12112_22_gram372_right_eq box12112_22_gram373_checked box12112_22_gram376_checked

def box12112_22_gram366 : Tree 12 := .split 6 0x9271b1657283516261322130 3 6 (-40831388204697) box12112_22_gram367 box12112_22_gram372
private theorem box12112_22_gram366_checked : box12112_22_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram366_run box12112_22_gram366_left_eq box12112_22_gram366_right_eq box12112_22_gram367_checked box12112_22_gram372_checked

def box12112_22_gram364 : Tree 12 := .split 0 0x0 2 3 (41511699537808) box12112_22_gram365 box12112_22_gram366
private theorem box12112_22_gram364_checked : box12112_22_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram364_run box12112_22_gram364_left_eq box12112_22_gram364_right_eq box12112_22_gram365_checked box12112_22_gram366_checked

private def box12112_22_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram363_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram377_run0 : Option (Grid 12) := box12112_22_gram377_run0Rows.map Grid.ofRows
private theorem box12112_22_gram377_run0_eq : (box12112_22_gram363_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram377_run0 := by decide +kernel

private theorem box12112_22_gram377_run : box12112_22_gram363_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram377_run0 :=
  box12112_22_gram377_run0_eq

private def box12112_22_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram377_run0 0 0 2 3 (41511699537808) false).map Grid.toRows)
private def box12112_22_gram377_left : Option (Grid 12) := box12112_22_gram377_leftRows.map Grid.ofRows
private theorem box12112_22_gram377_left_eq : splitChild? row12112Orientation.signs box12112_22_gram377_run0 0 0 2 3 (41511699537808) false = box12112_22_gram377_left := by decide +kernel

private def box12112_22_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram377_run0 0 0 2 3 (41511699537808) true).map Grid.toRows)
private def box12112_22_gram377_right : Option (Grid 12) := box12112_22_gram377_rightRows.map Grid.ofRows
private theorem box12112_22_gram377_right_eq : splitChild? row12112Orientation.signs box12112_22_gram377_run0 0 0 2 3 (41511699537808) true = box12112_22_gram377_right := by decide +kernel

private def box12112_22_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram377_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632))).map Grid.toRows)
private def box12112_22_gram378_run0 : Option (Grid 12) := box12112_22_gram378_run0Rows.map Grid.ofRows
private theorem box12112_22_gram378_run0_eq : (box12112_22_gram377_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632)) = box12112_22_gram378_run0 := by decide +kernel

private theorem box12112_22_gram378_run : box12112_22_gram377_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632) = box12112_22_gram378_run0 :=
  box12112_22_gram378_run0_eq

def box12112_22_gram378 : Tree 12 := .close 11 0x32b772b6b2767683b273863263b7b376768372838632
private theorem box12112_22_gram378_checked : box12112_22_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram378_run (by decide +kernel)

private def box12112_22_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram377_right.bind (run row12112Orientation.signs 11 0x63426432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_22_gram379_run0 : Option (Grid 12) := box12112_22_gram379_run0Rows.map Grid.ofRows
private theorem box12112_22_gram379_run0_eq : (box12112_22_gram377_right.bind (run row12112Orientation.signs 11 0x63426432428184314321431042104031438181322130)) = box12112_22_gram379_run0 := by decide +kernel

private theorem box12112_22_gram379_run : box12112_22_gram377_right.bind (run row12112Orientation.signs 11 0x63426432428184314321431042104031438181322130) = box12112_22_gram379_run0 :=
  box12112_22_gram379_run0_eq

def box12112_22_gram379 : Tree 12 := .close 11 0x63426432428184314321431042104031438181322130
private theorem box12112_22_gram379_checked : box12112_22_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram379_run (by decide +kernel)

def box12112_22_gram377 : Tree 12 := .split 1 0x4285 2 3 (41511699537808) box12112_22_gram378 box12112_22_gram379
private theorem box12112_22_gram377_checked : box12112_22_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram377_run box12112_22_gram377_left_eq box12112_22_gram377_right_eq box12112_22_gram378_checked box12112_22_gram379_checked

def box12112_22_gram363 : Tree 12 := .split 3 0x865265326130 2 8 (-93948630028777) box12112_22_gram364 box12112_22_gram377
private theorem box12112_22_gram363_checked : box12112_22_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram363_run box12112_22_gram363_left_eq box12112_22_gram363_right_eq box12112_22_gram364_checked box12112_22_gram377_checked

def box12112_22_gram347 : Tree 12 := .split 3 0x865265326032 3 6 (-52682235074837) box12112_22_gram348 box12112_22_gram363
theorem box12112_22_gram347_checked : box12112_22_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram347_run box12112_22_gram347_left_eq box12112_22_gram347_right_eq box12112_22_gram348_checked box12112_22_gram363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
