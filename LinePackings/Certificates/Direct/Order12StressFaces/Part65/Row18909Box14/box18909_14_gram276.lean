module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_14_gram276_run : box18909_14_gram275_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram275_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram275_left

private def box18909_14_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_left 0 0 5 9 (102033775321981) false).map Grid.toRows)
private def box18909_14_gram276_left : Option (Grid 12) := box18909_14_gram276_leftRows.map Grid.ofRows
private theorem box18909_14_gram276_left_eq : splitChild? row18909Orientation.signs box18909_14_gram275_left 0 0 5 9 (102033775321981) false = box18909_14_gram276_left := by decide +kernel

private def box18909_14_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_left 0 0 5 9 (102033775321981) true).map Grid.toRows)
private def box18909_14_gram276_right : Option (Grid 12) := box18909_14_gram276_rightRows.map Grid.ofRows
private theorem box18909_14_gram276_right_eq : splitChild? row18909Orientation.signs box18909_14_gram275_left 0 0 5 9 (102033775321981) true = box18909_14_gram276_right := by decide +kernel

private theorem box18909_14_gram277_run : box18909_14_gram276_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram276_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram276_left

private def box18909_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram276_left 0 0 1 9 (110817056227094) false).map Grid.toRows)
private def box18909_14_gram277_left : Option (Grid 12) := box18909_14_gram277_leftRows.map Grid.ofRows
private theorem box18909_14_gram277_left_eq : splitChild? row18909Orientation.signs box18909_14_gram276_left 0 0 1 9 (110817056227094) false = box18909_14_gram277_left := by decide +kernel

private def box18909_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram276_left 0 0 1 9 (110817056227094) true).map Grid.toRows)
private def box18909_14_gram277_right : Option (Grid 12) := box18909_14_gram277_rightRows.map Grid.ofRows
private theorem box18909_14_gram277_right_eq : splitChild? row18909Orientation.signs box18909_14_gram276_left 0 0 1 9 (110817056227094) true = box18909_14_gram277_right := by decide +kernel

private def box18909_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram277_left.bind (run row18909Orientation.signs 32 0x6052659160316395619591656194645361526532639163956194645365326391639032106194645321536052653263902130321065932153605250316390321063959351435190515341503165942153549153914391))).map Grid.toRows)
private def box18909_14_gram278_run0 : Option (Grid 12) := box18909_14_gram278_run0Rows.map Grid.ofRows
private theorem box18909_14_gram278_run0_eq : (box18909_14_gram277_left.bind (run row18909Orientation.signs 32 0x6052659160316395619591656194645361526532639163956194645365326391639032106194645321536052653263902130321065932153605250316390321063959351435190515341503165942153549153914391)) = box18909_14_gram278_run0 := by decide +kernel

private def box18909_14_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram278_run0.bind (run row18909Orientation.signs 11 0x60526591603163956195916561946453615265326391))).map Grid.toRows)
private def box18909_14_gram278_run32 : Option (Grid 12) := box18909_14_gram278_run32Rows.map Grid.ofRows
private theorem box18909_14_gram278_run32_eq : (box18909_14_gram278_run0.bind (run row18909Orientation.signs 11 0x60526591603163956195916561946453615265326391)) = box18909_14_gram278_run32 := by decide +kernel

private theorem box18909_14_gram278_run : box18909_14_gram277_left.bind (run row18909Orientation.signs 43 0x6052659160316395619591656194645361526532639163956194645365326391639032106194645321536052653263902130321065932153605250316390321063959351435190515341503165942153549153914391) = box18909_14_gram278_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x6052659160316395619591656194645361526532639163956194645365326391639032106194645321536052653263902130321065932153605250316390321063959351435190515341503165942153549153914391 box18909_14_gram278_run0_eq (box18909_14_gram278_run32_eq)

def box18909_14_gram278 : Tree 12 := .close 43 0x6052659160316395619591656194645361526532639163956194645365326391639032106194645321536052653263902130321065932153605250316390321063959351435190515341503165942153549153914391
private theorem box18909_14_gram278_checked : box18909_14_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram277_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram278_run (by decide +kernel)

private def box18909_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram277_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_14_gram279_run0 : Option (Grid 12) := box18909_14_gram279_run0Rows.map Grid.ofRows
private theorem box18909_14_gram279_run0_eq : (box18909_14_gram277_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_14_gram279_run0 := by decide +kernel

private theorem box18909_14_gram279_run : box18909_14_gram277_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_14_gram279_run0 :=
  box18909_14_gram279_run0_eq

def box18909_14_gram279 : Tree 12 := .close 1 0x9531
private theorem box18909_14_gram279_checked : box18909_14_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram277_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram279_run (by decide +kernel)

def box18909_14_gram277 : Tree 12 := .split 0 0x0 1 9 (110817056227094) box18909_14_gram278 box18909_14_gram279
private theorem box18909_14_gram277_checked : box18909_14_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram276_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram277_run box18909_14_gram277_left_eq box18909_14_gram277_right_eq box18909_14_gram278_checked box18909_14_gram279_checked

private theorem box18909_14_gram280_run : box18909_14_gram276_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram276_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram276_right

private def box18909_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram276_right 0 0 1 9 (111856970156419) false).map Grid.toRows)
private def box18909_14_gram280_left : Option (Grid 12) := box18909_14_gram280_leftRows.map Grid.ofRows
private theorem box18909_14_gram280_left_eq : splitChild? row18909Orientation.signs box18909_14_gram276_right 0 0 1 9 (111856970156419) false = box18909_14_gram280_left := by decide +kernel

private def box18909_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram276_right 0 0 1 9 (111856970156419) true).map Grid.toRows)
private def box18909_14_gram280_right : Option (Grid 12) := box18909_14_gram280_rightRows.map Grid.ofRows
private theorem box18909_14_gram280_right_eq : splitChild? row18909Orientation.signs box18909_14_gram276_right 0 0 1 9 (111856970156419) true = box18909_14_gram280_right := by decide +kernel

private def box18909_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram280_left.bind (run row18909Orientation.signs 3 0x435154914391))).map Grid.toRows)
private def box18909_14_gram281_run0 : Option (Grid 12) := box18909_14_gram281_run0Rows.map Grid.ofRows
private theorem box18909_14_gram281_run0_eq : (box18909_14_gram280_left.bind (run row18909Orientation.signs 3 0x435154914391)) = box18909_14_gram281_run0 := by decide +kernel

private theorem box18909_14_gram281_run : box18909_14_gram280_left.bind (run row18909Orientation.signs 3 0x435154914391) = box18909_14_gram281_run0 :=
  box18909_14_gram281_run0_eq

private def box18909_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram281_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18909_14_gram281_left : Option (Grid 12) := box18909_14_gram281_leftRows.map Grid.ofRows
private theorem box18909_14_gram281_left_eq : splitChild? row18909Orientation.signs box18909_14_gram281_run0 0 0 3 9 (-96485009565134) false = box18909_14_gram281_left := by decide +kernel

private def box18909_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram281_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18909_14_gram281_right : Option (Grid 12) := box18909_14_gram281_rightRows.map Grid.ofRows
private theorem box18909_14_gram281_right_eq : splitChild? row18909Orientation.signs box18909_14_gram281_run0 0 0 3 9 (-96485009565134) true = box18909_14_gram281_right := by decide +kernel

private def box18909_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram281_left.bind (run row18909Orientation.signs 32 0x619463916451619461526532645163902130321061942153615265326451605163903210619464516051213032106194645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150316594819353914391905195319031))).map Grid.toRows)
private def box18909_14_gram282_run0 : Option (Grid 12) := box18909_14_gram282_run0Rows.map Grid.ofRows
private theorem box18909_14_gram282_run0_eq : (box18909_14_gram281_left.bind (run row18909Orientation.signs 32 0x619463916451619461526532645163902130321061942153615265326451605163903210619464516051213032106194645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150316594819353914391905195319031)) = box18909_14_gram282_run0 := by decide +kernel

private def box18909_14_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram282_run0.bind (run row18909Orientation.signs 22 0x6194639164516194615265326451639021303210619421536152653264516051639032106194645160512130))).map Grid.toRows)
private def box18909_14_gram282_run32 : Option (Grid 12) := box18909_14_gram282_run32Rows.map Grid.ofRows
private theorem box18909_14_gram282_run32_eq : (box18909_14_gram282_run0.bind (run row18909Orientation.signs 22 0x6194639164516194615265326451639021303210619421536152653264516051639032106194645160512130)) = box18909_14_gram282_run32 := by decide +kernel

private theorem box18909_14_gram282_run : box18909_14_gram281_left.bind (run row18909Orientation.signs 54 0x619463916451619461526532645163902130321061942153615265326451605163903210619464516051213032106194645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150316594819353914391905195319031) = box18909_14_gram282_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x619463916451619461526532645163902130321061942153615265326451605163903210619464516051213032106194645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150316594819353914391905195319031 box18909_14_gram282_run0_eq (box18909_14_gram282_run32_eq)

private def box18909_14_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram282_run32 0 0 5 9 (117561005934607) false).map Grid.toRows)
private def box18909_14_gram282_left : Option (Grid 12) := box18909_14_gram282_leftRows.map Grid.ofRows
private theorem box18909_14_gram282_left_eq : splitChild? row18909Orientation.signs box18909_14_gram282_run32 0 0 5 9 (117561005934607) false = box18909_14_gram282_left := by decide +kernel

private def box18909_14_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram282_run32 0 0 5 9 (117561005934607) true).map Grid.toRows)
private def box18909_14_gram282_right : Option (Grid 12) := box18909_14_gram282_rightRows.map Grid.ofRows
private theorem box18909_14_gram282_right_eq : splitChild? row18909Orientation.signs box18909_14_gram282_run32 0 0 5 9 (117561005934607) true = box18909_14_gram282_right := by decide +kernel

private def box18909_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram282_left.bind (run row18909Orientation.signs 30 0x306163506130631050626052653253919351605150316390613032102153605265325391935160515031639021303210215353919051605121303210))).map Grid.toRows)
private def box18909_14_gram283_run0 : Option (Grid 12) := box18909_14_gram283_run0Rows.map Grid.ofRows
private theorem box18909_14_gram283_run0_eq : (box18909_14_gram282_left.bind (run row18909Orientation.signs 30 0x306163506130631050626052653253919351605150316390613032102153605265325391935160515031639021303210215353919051605121303210)) = box18909_14_gram283_run0 := by decide +kernel

private theorem box18909_14_gram283_run : box18909_14_gram282_left.bind (run row18909Orientation.signs 30 0x306163506130631050626052653253919351605150316390613032102153605265325391935160515031639021303210215353919051605121303210) = box18909_14_gram283_run0 :=
  box18909_14_gram283_run0_eq

def box18909_14_gram283 : Tree 12 := .close 30 0x306163506130631050626052653253919351605150316390613032102153605265325391935160515031639021303210215353919051605121303210
private theorem box18909_14_gram283_checked : box18909_14_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram282_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram283_run (by decide +kernel)

private theorem box18909_14_gram284_run : box18909_14_gram282_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram282_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram282_right

private def box18909_14_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram282_right 0 0 1 9 (98997948371422) false).map Grid.toRows)
private def box18909_14_gram284_left : Option (Grid 12) := box18909_14_gram284_leftRows.map Grid.ofRows
private theorem box18909_14_gram284_left_eq : splitChild? row18909Orientation.signs box18909_14_gram282_right 0 0 1 9 (98997948371422) false = box18909_14_gram284_left := by decide +kernel

private def box18909_14_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram282_right 0 0 1 9 (98997948371422) true).map Grid.toRows)
private def box18909_14_gram284_right : Option (Grid 12) := box18909_14_gram284_rightRows.map Grid.ofRows
private theorem box18909_14_gram284_right_eq : splitChild? row18909Orientation.signs box18909_14_gram282_right 0 0 1 9 (98997948371422) true = box18909_14_gram284_right := by decide +kernel

private def box18909_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram284_left.bind (run row18909Orientation.signs 32 0x90b8b084b062b291b9619261605150314031613021303210b198b9868653925321535362506260526532639143516051854153415031869063903210b498619460932153549153914391905198419031))).map Grid.toRows)
private def box18909_14_gram285_run0 : Option (Grid 12) := box18909_14_gram285_run0Rows.map Grid.ofRows
private theorem box18909_14_gram285_run0_eq : (box18909_14_gram284_left.bind (run row18909Orientation.signs 32 0x90b8b084b062b291b9619261605150314031613021303210b198b9868653925321535362506260526532639143516051854153415031869063903210b498619460932153549153914391905198419031)) = box18909_14_gram285_run0 := by decide +kernel

private def box18909_14_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram285_run0.bind (run row18909Orientation.signs 8 0x90b8b084b062b291b961926160515031))).map Grid.toRows)
private def box18909_14_gram285_run32 : Option (Grid 12) := box18909_14_gram285_run32Rows.map Grid.ofRows
private theorem box18909_14_gram285_run32_eq : (box18909_14_gram285_run0.bind (run row18909Orientation.signs 8 0x90b8b084b062b291b961926160515031)) = box18909_14_gram285_run32 := by decide +kernel

private theorem box18909_14_gram285_run : box18909_14_gram284_left.bind (run row18909Orientation.signs 40 0x90b8b084b062b291b9619261605150314031613021303210b198b9868653925321535362506260526532639143516051854153415031869063903210b498619460932153549153914391905198419031) = box18909_14_gram285_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x90b8b084b062b291b9619261605150314031613021303210b198b9868653925321535362506260526532639143516051854153415031869063903210b498619460932153549153914391905198419031 box18909_14_gram285_run0_eq (box18909_14_gram285_run32_eq)

def box18909_14_gram285 : Tree 12 := .close 40 0x90b8b084b062b291b9619261605150314031613021303210b198b9868653925321535362506260526532639143516051854153415031869063903210b498619460932153549153914391905198419031
private theorem box18909_14_gram285_checked : box18909_14_gram285.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram284_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram285_run (by decide +kernel)

private def box18909_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram284_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_14_gram286_run0 : Option (Grid 12) := box18909_14_gram286_run0Rows.map Grid.ofRows
private theorem box18909_14_gram286_run0_eq : (box18909_14_gram284_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_14_gram286_run0 := by decide +kernel

private theorem box18909_14_gram286_run : box18909_14_gram284_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_14_gram286_run0 :=
  box18909_14_gram286_run0_eq

def box18909_14_gram286 : Tree 12 := .close 1 0x9531
private theorem box18909_14_gram286_checked : box18909_14_gram286.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram284_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram286_run (by decide +kernel)

def box18909_14_gram284 : Tree 12 := .split 0 0x0 1 9 (98997948371422) box18909_14_gram285 box18909_14_gram286
private theorem box18909_14_gram284_checked : box18909_14_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram282_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram284_run box18909_14_gram284_left_eq box18909_14_gram284_right_eq box18909_14_gram285_checked box18909_14_gram286_checked

def box18909_14_gram282 : Tree 12 := .split 54 0x619463916451619461526532645163902130321061942153615265326451605163903210619464516051213032106194645321536152653263916390213032106194b184645321536052653250316390b4986395605298415341543150316594819353914391905195319031 5 9 (117561005934607) box18909_14_gram283 box18909_14_gram284
private theorem box18909_14_gram282_checked : box18909_14_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram281_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram282_run box18909_14_gram282_left_eq box18909_14_gram282_right_eq box18909_14_gram283_checked box18909_14_gram284_checked

private theorem box18909_14_gram287_run : box18909_14_gram281_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram281_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram281_right

private def box18909_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram281_right 0 0 5 9 (117464439461730) false).map Grid.toRows)
private def box18909_14_gram287_left : Option (Grid 12) := box18909_14_gram287_leftRows.map Grid.ofRows
private theorem box18909_14_gram287_left_eq : splitChild? row18909Orientation.signs box18909_14_gram281_right 0 0 5 9 (117464439461730) false = box18909_14_gram287_left := by decide +kernel

private def box18909_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram281_right 0 0 5 9 (117464439461730) true).map Grid.toRows)
private def box18909_14_gram287_right : Option (Grid 12) := box18909_14_gram287_rightRows.map Grid.ofRows
private theorem box18909_14_gram287_right_eq : splitChild? row18909Orientation.signs box18909_14_gram281_right 0 0 5 9 (117464439461730) true = box18909_14_gram287_right := by decide +kernel

private def box18909_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram287_left.bind (run row18909Orientation.signs 17 0x61942130321064532153653232106390213032102153605250315341639554919051))).map Grid.toRows)
private def box18909_14_gram288_run0 : Option (Grid 12) := box18909_14_gram288_run0Rows.map Grid.ofRows
private theorem box18909_14_gram288_run0_eq : (box18909_14_gram287_left.bind (run row18909Orientation.signs 17 0x61942130321064532153653232106390213032102153605250315341639554919051)) = box18909_14_gram288_run0 := by decide +kernel

private theorem box18909_14_gram288_run : box18909_14_gram287_left.bind (run row18909Orientation.signs 17 0x61942130321064532153653232106390213032102153605250315341639554919051) = box18909_14_gram288_run0 :=
  box18909_14_gram288_run0_eq

private def box18909_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram288_run0 0 0 1 9 (98997948371422) false).map Grid.toRows)
private def box18909_14_gram288_left : Option (Grid 12) := box18909_14_gram288_leftRows.map Grid.ofRows
private theorem box18909_14_gram288_left_eq : splitChild? row18909Orientation.signs box18909_14_gram288_run0 0 0 1 9 (98997948371422) false = box18909_14_gram288_left := by decide +kernel

private def box18909_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram288_run0 0 0 1 9 (98997948371422) true).map Grid.toRows)
private def box18909_14_gram288_right : Option (Grid 12) := box18909_14_gram288_rightRows.map Grid.ofRows
private theorem box18909_14_gram288_right_eq : splitChild? row18909Orientation.signs box18909_14_gram288_run0 0 0 1 9 (98997948371422) true = box18909_14_gram288_right := by decide +kernel

private def box18909_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram288_left.bind (run row18909Orientation.signs 32 0x60535362506260526532659160513290639561955062653263919261605163906194925360526451605150316194615265326391645153416390619464536152653254916391439190519031))).map Grid.toRows)
private def box18909_14_gram289_run0 : Option (Grid 12) := box18909_14_gram289_run0Rows.map Grid.ofRows
private theorem box18909_14_gram289_run0_eq : (box18909_14_gram288_left.bind (run row18909Orientation.signs 32 0x60535362506260526532659160513290639561955062653263919261605163906194925360526451605150316194615265326391645153416390619464536152653254916391439190519031)) = box18909_14_gram289_run0 := by decide +kernel

private def box18909_14_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram289_run0.bind (run row18909Orientation.signs 6 0x605353625062605265326591))).map Grid.toRows)
private def box18909_14_gram289_run32 : Option (Grid 12) := box18909_14_gram289_run32Rows.map Grid.ofRows
private theorem box18909_14_gram289_run32_eq : (box18909_14_gram289_run0.bind (run row18909Orientation.signs 6 0x605353625062605265326591)) = box18909_14_gram289_run32 := by decide +kernel

private theorem box18909_14_gram289_run : box18909_14_gram288_left.bind (run row18909Orientation.signs 38 0x60535362506260526532659160513290639561955062653263919261605163906194925360526451605150316194615265326391645153416390619464536152653254916391439190519031) = box18909_14_gram289_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x60535362506260526532659160513290639561955062653263919261605163906194925360526451605150316194615265326391645153416390619464536152653254916391439190519031 box18909_14_gram289_run0_eq (box18909_14_gram289_run32_eq)

def box18909_14_gram289 : Tree 12 := .close 38 0x60535362506260526532659160513290639561955062653263919261605163906194925360526451605150316194615265326391645153416390619464536152653254916391439190519031
private theorem box18909_14_gram289_checked : box18909_14_gram289.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram288_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram289_run (by decide +kernel)

private def box18909_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram288_right.bind (run row18909Orientation.signs 31 0x6052653265916031639032906130639561946093926364536052653263915031639032106194609364532153653254916391539143919051903121303210))).map Grid.toRows)
private def box18909_14_gram290_run0 : Option (Grid 12) := box18909_14_gram290_run0Rows.map Grid.ofRows
private theorem box18909_14_gram290_run0_eq : (box18909_14_gram288_right.bind (run row18909Orientation.signs 31 0x6052653265916031639032906130639561946093926364536052653263915031639032106194609364532153653254916391539143919051903121303210)) = box18909_14_gram290_run0 := by decide +kernel

private theorem box18909_14_gram290_run : box18909_14_gram288_right.bind (run row18909Orientation.signs 31 0x6052653265916031639032906130639561946093926364536052653263915031639032106194609364532153653254916391539143919051903121303210) = box18909_14_gram290_run0 :=
  box18909_14_gram290_run0_eq

def box18909_14_gram290 : Tree 12 := .close 31 0x6052653265916031639032906130639561946093926364536052653263915031639032106194609364532153653254916391539143919051903121303210
private theorem box18909_14_gram290_checked : box18909_14_gram290.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram288_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram290_run (by decide +kernel)

def box18909_14_gram288 : Tree 12 := .split 17 0x61942130321064532153653232106390213032102153605250315341639554919051 1 9 (98997948371422) box18909_14_gram289 box18909_14_gram290
private theorem box18909_14_gram288_checked : box18909_14_gram288.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram287_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram288_run box18909_14_gram288_left_eq box18909_14_gram288_right_eq box18909_14_gram289_checked box18909_14_gram290_checked

private def box18909_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram287_right.bind (run row18909Orientation.signs 4 0x7290709392539051))).map Grid.toRows)
private def box18909_14_gram291_run0 : Option (Grid 12) := box18909_14_gram291_run0Rows.map Grid.ofRows
private theorem box18909_14_gram291_run0_eq : (box18909_14_gram287_right.bind (run row18909Orientation.signs 4 0x7290709392539051)) = box18909_14_gram291_run0 := by decide +kernel

private theorem box18909_14_gram291_run : box18909_14_gram287_right.bind (run row18909Orientation.signs 4 0x7290709392539051) = box18909_14_gram291_run0 :=
  box18909_14_gram291_run0_eq

private def box18909_14_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram291_run0 0 0 1 9 (98997948371422) false).map Grid.toRows)
private def box18909_14_gram291_left : Option (Grid 12) := box18909_14_gram291_leftRows.map Grid.ofRows
private theorem box18909_14_gram291_left_eq : splitChild? row18909Orientation.signs box18909_14_gram291_run0 0 0 1 9 (98997948371422) false = box18909_14_gram291_left := by decide +kernel

private def box18909_14_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram291_run0 0 0 1 9 (98997948371422) true).map Grid.toRows)
private def box18909_14_gram291_right : Option (Grid 12) := box18909_14_gram291_rightRows.map Grid.ofRows
private theorem box18909_14_gram291_right_eq : splitChild? row18909Orientation.signs box18909_14_gram291_run0 0 0 1 9 (98997948371422) true = box18909_14_gram291_right := by decide +kernel

private def box18909_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram291_left.bind (run row18909Orientation.signs 22 0x619492536391645161946453615265326390a19560526532a97150316395a195534163905491439190519031))).map Grid.toRows)
private def box18909_14_gram292_run0 : Option (Grid 12) := box18909_14_gram292_run0Rows.map Grid.ofRows
private theorem box18909_14_gram292_run0_eq : (box18909_14_gram291_left.bind (run row18909Orientation.signs 22 0x619492536391645161946453615265326390a19560526532a97150316395a195534163905491439190519031)) = box18909_14_gram292_run0 := by decide +kernel

private theorem box18909_14_gram292_run : box18909_14_gram291_left.bind (run row18909Orientation.signs 22 0x619492536391645161946453615265326390a19560526532a97150316395a195534163905491439190519031) = box18909_14_gram292_run0 :=
  box18909_14_gram292_run0_eq

private def box18909_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram292_run0 0 0 3 9 (-85200568347397) false).map Grid.toRows)
private def box18909_14_gram292_left : Option (Grid 12) := box18909_14_gram292_leftRows.map Grid.ofRows
private theorem box18909_14_gram292_left_eq : splitChild? row18909Orientation.signs box18909_14_gram292_run0 0 0 3 9 (-85200568347397) false = box18909_14_gram292_left := by decide +kernel

private def box18909_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram292_run0 0 0 3 9 (-85200568347397) true).map Grid.toRows)
private def box18909_14_gram292_right : Option (Grid 12) := box18909_14_gram292_rightRows.map Grid.ofRows
private theorem box18909_14_gram292_right_eq : splitChild? row18909Orientation.signs box18909_14_gram292_run0 0 0 3 9 (-85200568347397) true = box18909_14_gram292_right := by decide +kernel

private def box18909_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram292_left.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a2719051605150316390329072a5a195a975759372939253215350626052653275a1a2715341503163903290a397a195a975759372936093925375a1a69163915391439198319031))).map Grid.toRows)
private def box18909_14_gram293_run0 : Option (Grid 12) := box18909_14_gram293_run0Rows.map Grid.ofRows
private theorem box18909_14_gram293_run0_eq : (box18909_14_gram292_left.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a2719051605150316390329072a5a195a975759372939253215350626052653275a1a2715341503163903290a397a195a975759372936093925375a1a69163915391439198319031)) = box18909_14_gram293_run0 := by decide +kernel

private def box18909_14_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram293_run0.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a271905160515031))).map Grid.toRows)
private def box18909_14_gram293_run32 : Option (Grid 12) := box18909_14_gram293_run32Rows.map Grid.ofRows
private theorem box18909_14_gram293_run32_eq : (box18909_14_gram293_run0.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a271905160515031)) = box18909_14_gram293_run32 := by decide +kernel

private def box18909_14_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram293_run32.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275))).map Grid.toRows)
private def box18909_14_gram293_run64 : Option (Grid 12) := box18909_14_gram293_run64Rows.map Grid.ofRows
private theorem box18909_14_gram293_run64_eq : (box18909_14_gram293_run32.bind (run row18909Orientation.signs 32 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275)) = box18909_14_gram293_run64 := by decide +kernel

private def box18909_14_gram293_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram293_run64.bind (run row18909Orientation.signs 8 0xb084b4a3b483b362b062a491a4714351))).map Grid.toRows)
private def box18909_14_gram293_run96 : Option (Grid 12) := box18909_14_gram293_run96Rows.map Grid.ofRows
private theorem box18909_14_gram293_run96_eq : (box18909_14_gram293_run64.bind (run row18909Orientation.signs 8 0xb084b4a3b483b362b062a491a4714351)) = box18909_14_gram293_run96 := by decide +kernel

private theorem box18909_14_gram293_run : box18909_14_gram292_left.bind (run row18909Orientation.signs 104 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a2719051605150316390329072a5a195a975759372939253215350626052653275a1a2715341503163903290a397a195a975759372936093925375a1a69163915391439198319031) = box18909_14_gram293_run96 :=
  run_from_eq row18909Orientation.signs 32 72 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a2719051605150316390329072a5a195a975759372939253215350626052653275a1a2715341503163903290a397a195a975759372936093925375a1a69163915391439198319031 box18909_14_gram293_run0_eq (run_from_eq row18909Orientation.signs 32 40 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a271905160515031 box18909_14_gram293_run32_eq (run_from_eq row18909Orientation.signs 32 8 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275 box18909_14_gram293_run64_eq (box18909_14_gram293_run96_eq)))

def box18909_14_gram293 : Tree 12 := .close 104 0xb084b4a3b483b362b062a491a47143516051405132906350a3105310b29882b6b2a67495a195b365b9a3a97392635062a05260526532905160515031a621869063908290329098402130a3105397a275b36575937293926350626152a0526052653275a1905160514051a03150316390329021305397a195a975a27592635062a0526052653275a1a2719051605150316390329072a5a195a975759372939253215350626052653275a1a2715341503163903290a397a195a975759372936093925375a1a69163915391439198319031
private theorem box18909_14_gram293_checked : box18909_14_gram293.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram292_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram293_run (by decide +kernel)

private def box18909_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram292_right.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290213072a5a495a1957293925321536152653275a17691a971a2714031639032902130a195a9757593729371937093609392536152653275a14391903163903290))).map Grid.toRows)
private def box18909_14_gram294_run0 : Option (Grid 12) := box18909_14_gram294_run0Rows.map Grid.ofRows
private theorem box18909_14_gram294_run0_eq : (box18909_14_gram292_right.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290213072a5a495a1957293925321536152653275a17691a971a2714031639032902130a195a9757593729371937093609392536152653275a14391903163903290)) = box18909_14_gram294_run0 := by decide +kernel

private def box18909_14_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram294_run0.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290))).map Grid.toRows)
private def box18909_14_gram294_run32 : Option (Grid 12) := box18909_14_gram294_run32Rows.map Grid.ofRows
private theorem box18909_14_gram294_run32_eq : (box18909_14_gram294_run0.bind (run row18909Orientation.signs 32 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290)) = box18909_14_gram294_run32 := by decide +kernel

private def box18909_14_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram294_run32.bind (run row18909Orientation.signs 18 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b0625062))).map Grid.toRows)
private def box18909_14_gram294_run64 : Option (Grid 12) := box18909_14_gram294_run64Rows.map Grid.ofRows
private theorem box18909_14_gram294_run64_eq : (box18909_14_gram294_run32.bind (run row18909Orientation.signs 18 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b0625062)) = box18909_14_gram294_run64 := by decide +kernel

private theorem box18909_14_gram294_run : box18909_14_gram292_right.bind (run row18909Orientation.signs 82 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290213072a5a495a1957293925321536152653275a17691a971a2714031639032902130a195a9757593729371937093609392536152653275a14391903163903290) = box18909_14_gram294_run64 :=
  run_from_eq row18909Orientation.signs 32 50 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290213072a5a495a1957293925321536152653275a17691a971a2714031639032902130a195a9757593729371937093609392536152653275a14391903163903290 box18909_14_gram294_run0_eq (run_from_eq row18909Orientation.signs 32 18 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290 box18909_14_gram294_run32_eq (box18909_14_gram294_run64_eq))

def box18909_14_gram294 : Tree 12 := .close 82 0xa0b8b084b062a052605260a1a261a0515031a621b4a0a84021305397b2a6b0a6b06250626152a052605275a160a1a691a491a971a271a0715031a621329021305397a195b265729350626152a052653275a172a16391a971a671a471a271607192613290213072a5a495a1957293925321536152653275a17691a971a2714031639032902130a195a9757593729371937093609392536152653275a14391903163903290
private theorem box18909_14_gram294_checked : box18909_14_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram292_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram294_run (by decide +kernel)

def box18909_14_gram292 : Tree 12 := .split 22 0x619492536391645161946453615265326390a19560526532a97150316395a195534163905491439190519031 3 9 (-85200568347397) box18909_14_gram293 box18909_14_gram294
private theorem box18909_14_gram292_checked : box18909_14_gram292.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram291_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram292_run box18909_14_gram292_left_eq box18909_14_gram292_right_eq box18909_14_gram293_checked box18909_14_gram294_checked

private def box18909_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram291_right.bind (run row18909Orientation.signs 32 0x98b68690b9809840b065b062506260526532905160513290b2659263b562506261526532639160516390619460946453605265325031403163903210215361526052653243515341503163906395549153914391905198319031))).map Grid.toRows)
private def box18909_14_gram295_run0 : Option (Grid 12) := box18909_14_gram295_run0Rows.map Grid.ofRows
private theorem box18909_14_gram295_run0_eq : (box18909_14_gram291_right.bind (run row18909Orientation.signs 32 0x98b68690b9809840b065b062506260526532905160513290b2659263b562506261526532639160516390619460946453605265325031403163903210215361526052653243515341503163906395549153914391905198319031)) = box18909_14_gram295_run0 := by decide +kernel

private def box18909_14_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram295_run0.bind (run row18909Orientation.signs 13 0x98b68690b9809840b065b062506260526532905160513290b265))).map Grid.toRows)
private def box18909_14_gram295_run32 : Option (Grid 12) := box18909_14_gram295_run32Rows.map Grid.ofRows
private theorem box18909_14_gram295_run32_eq : (box18909_14_gram295_run0.bind (run row18909Orientation.signs 13 0x98b68690b9809840b065b062506260526532905160513290b265)) = box18909_14_gram295_run32 := by decide +kernel

private theorem box18909_14_gram295_run : box18909_14_gram291_right.bind (run row18909Orientation.signs 45 0x98b68690b9809840b065b062506260526532905160513290b2659263b562506261526532639160516390619460946453605265325031403163903210215361526052653243515341503163906395549153914391905198319031) = box18909_14_gram295_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x98b68690b9809840b065b062506260526532905160513290b2659263b562506261526532639160516390619460946453605265325031403163903210215361526052653243515341503163906395549153914391905198319031 box18909_14_gram295_run0_eq (box18909_14_gram295_run32_eq)

def box18909_14_gram295 : Tree 12 := .close 45 0x98b68690b9809840b065b062506260526532905160513290b2659263b562506261526532639160516390619460946453605265325031403163903210215361526052653243515341503163906395549153914391905198319031
private theorem box18909_14_gram295_checked : box18909_14_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram291_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram295_run (by decide +kernel)

def box18909_14_gram291 : Tree 12 := .split 4 0x7290709392539051 1 9 (98997948371422) box18909_14_gram292 box18909_14_gram295
private theorem box18909_14_gram291_checked : box18909_14_gram291.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram287_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram291_run box18909_14_gram291_left_eq box18909_14_gram291_right_eq box18909_14_gram292_checked box18909_14_gram295_checked

def box18909_14_gram287 : Tree 12 := .split 0 0x0 5 9 (117464439461730) box18909_14_gram288 box18909_14_gram291
private theorem box18909_14_gram287_checked : box18909_14_gram287.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram281_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram287_run box18909_14_gram287_left_eq box18909_14_gram287_right_eq box18909_14_gram288_checked box18909_14_gram291_checked

def box18909_14_gram281 : Tree 12 := .split 3 0x435154914391 3 9 (-96485009565134) box18909_14_gram282 box18909_14_gram287
private theorem box18909_14_gram281_checked : box18909_14_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram280_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram281_run box18909_14_gram281_left_eq box18909_14_gram281_right_eq box18909_14_gram282_checked box18909_14_gram287_checked

private def box18909_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram280_right.bind (run row18909Orientation.signs 32 0x431040966094645360526532439143519051903150314031639063959174605274915491539143919351435190519031503171949174659374915491539193519531))).map Grid.toRows)
private def box18909_14_gram296_run0 : Option (Grid 12) := box18909_14_gram296_run0Rows.map Grid.ofRows
private theorem box18909_14_gram296_run0_eq : (box18909_14_gram280_right.bind (run row18909Orientation.signs 32 0x431040966094645360526532439143519051903150314031639063959174605274915491539143919351435190519031503171949174659374915491539193519531)) = box18909_14_gram296_run0 := by decide +kernel

private def box18909_14_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram296_run0.bind (run row18909Orientation.signs 1 0x4310))).map Grid.toRows)
private def box18909_14_gram296_run32 : Option (Grid 12) := box18909_14_gram296_run32Rows.map Grid.ofRows
private theorem box18909_14_gram296_run32_eq : (box18909_14_gram296_run0.bind (run row18909Orientation.signs 1 0x4310)) = box18909_14_gram296_run32 := by decide +kernel

private theorem box18909_14_gram296_run : box18909_14_gram280_right.bind (run row18909Orientation.signs 33 0x431040966094645360526532439143519051903150314031639063959174605274915491539143919351435190519031503171949174659374915491539193519531) = box18909_14_gram296_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x431040966094645360526532439143519051903150314031639063959174605274915491539143919351435190519031503171949174659374915491539193519531 box18909_14_gram296_run0_eq (box18909_14_gram296_run32_eq)

def box18909_14_gram296 : Tree 12 := .close 33 0x431040966094645360526532439143519051903150314031639063959174605274915491539143919351435190519031503171949174659374915491539193519531
private theorem box18909_14_gram296_checked : box18909_14_gram296.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram280_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram296_run (by decide +kernel)

def box18909_14_gram280 : Tree 12 := .split 0 0x0 1 9 (111856970156419) box18909_14_gram281 box18909_14_gram296
private theorem box18909_14_gram280_checked : box18909_14_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram276_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram280_run box18909_14_gram280_left_eq box18909_14_gram280_right_eq box18909_14_gram281_checked box18909_14_gram296_checked

def box18909_14_gram276 : Tree 12 := .split 0 0x0 5 9 (102033775321981) box18909_14_gram277 box18909_14_gram280
theorem box18909_14_gram276_checked : box18909_14_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram275_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram276_run box18909_14_gram276_left_eq box18909_14_gram276_right_eq box18909_14_gram277_checked box18909_14_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
