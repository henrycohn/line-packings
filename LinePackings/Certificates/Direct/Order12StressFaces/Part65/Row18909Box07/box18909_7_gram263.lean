module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram262_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
private def box18909_7_gram263_run0 : Option (Grid 12) := box18909_7_gram263_run0Rows.map Grid.ofRows
private theorem box18909_7_gram263_run0_eq : (box18909_7_gram262_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_7_gram263_run0 := by decide +kernel

private theorem box18909_7_gram263_run : box18909_7_gram262_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_7_gram263_run0 :=
  box18909_7_gram263_run0_eq

private def box18909_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram263_run0 0 0 1 9 (110805025951411) false).map Grid.toRows)
private def box18909_7_gram263_left : Option (Grid 12) := box18909_7_gram263_leftRows.map Grid.ofRows
private theorem box18909_7_gram263_left_eq : splitChild? row18909Orientation.signs box18909_7_gram263_run0 0 0 1 9 (110805025951411) false = box18909_7_gram263_left := by decide +kernel

private def box18909_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram263_run0 0 0 1 9 (110805025951411) true).map Grid.toRows)
private def box18909_7_gram263_right : Option (Grid 12) := box18909_7_gram263_rightRows.map Grid.ofRows
private theorem box18909_7_gram263_right_eq : splitChild? row18909Orientation.signs box18909_7_gram263_run0 0 0 1 9 (110805025951411) true = box18909_7_gram263_right := by decide +kernel

private def box18909_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram263_left.bind (run row18909Orientation.signs 1 0x5491))).map Grid.toRows)
private def box18909_7_gram264_run0 : Option (Grid 12) := box18909_7_gram264_run0Rows.map Grid.ofRows
private theorem box18909_7_gram264_run0_eq : (box18909_7_gram263_left.bind (run row18909Orientation.signs 1 0x5491)) = box18909_7_gram264_run0 := by decide +kernel

private theorem box18909_7_gram264_run : box18909_7_gram263_left.bind (run row18909Orientation.signs 1 0x5491) = box18909_7_gram264_run0 :=
  box18909_7_gram264_run0_eq

private def box18909_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram264_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram264_left : Option (Grid 12) := box18909_7_gram264_leftRows.map Grid.ofRows
private theorem box18909_7_gram264_left_eq : splitChild? row18909Orientation.signs box18909_7_gram264_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram264_left := by decide +kernel

private def box18909_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram264_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram264_right : Option (Grid 12) := box18909_7_gram264_rightRows.map Grid.ofRows
private theorem box18909_7_gram264_right_eq : splitChild? row18909Orientation.signs box18909_7_gram264_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram264_right := by decide +kernel

private def box18909_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram264_left.bind (run row18909Orientation.signs 3 0x659392539031))).map Grid.toRows)
private def box18909_7_gram265_run0 : Option (Grid 12) := box18909_7_gram265_run0Rows.map Grid.ofRows
private theorem box18909_7_gram265_run0_eq : (box18909_7_gram264_left.bind (run row18909Orientation.signs 3 0x659392539031)) = box18909_7_gram265_run0 := by decide +kernel

private theorem box18909_7_gram265_run : box18909_7_gram264_left.bind (run row18909Orientation.signs 3 0x659392539031) = box18909_7_gram265_run0 :=
  box18909_7_gram265_run0_eq

private def box18909_7_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram265_run0 0 0 5 9 (146110722639848) false).map Grid.toRows)
private def box18909_7_gram265_left : Option (Grid 12) := box18909_7_gram265_leftRows.map Grid.ofRows
private theorem box18909_7_gram265_left_eq : splitChild? row18909Orientation.signs box18909_7_gram265_run0 0 0 5 9 (146110722639848) false = box18909_7_gram265_left := by decide +kernel

private def box18909_7_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram265_run0 0 0 5 9 (146110722639848) true).map Grid.toRows)
private def box18909_7_gram265_right : Option (Grid 12) := box18909_7_gram265_rightRows.map Grid.ofRows
private theorem box18909_7_gram265_right_eq : splitChild? row18909Orientation.signs box18909_7_gram265_run0 0 0 5 9 (146110722639848) true = box18909_7_gram265_right := by decide +kernel

private def box18909_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram265_left.bind (run row18909Orientation.signs 7 0xa19561526532a97163906395a195))).map Grid.toRows)
private def box18909_7_gram266_run0 : Option (Grid 12) := box18909_7_gram266_run0Rows.map Grid.ofRows
private theorem box18909_7_gram266_run0_eq : (box18909_7_gram265_left.bind (run row18909Orientation.signs 7 0xa19561526532a97163906395a195)) = box18909_7_gram266_run0 := by decide +kernel

private theorem box18909_7_gram266_run : box18909_7_gram265_left.bind (run row18909Orientation.signs 7 0xa19561526532a97163906395a195) = box18909_7_gram266_run0 :=
  box18909_7_gram266_run0_eq

private def box18909_7_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram266_run0 0 0 1 9 (96565337299302) false).map Grid.toRows)
private def box18909_7_gram266_left : Option (Grid 12) := box18909_7_gram266_leftRows.map Grid.ofRows
private theorem box18909_7_gram266_left_eq : splitChild? row18909Orientation.signs box18909_7_gram266_run0 0 0 1 9 (96565337299302) false = box18909_7_gram266_left := by decide +kernel

private def box18909_7_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram266_run0 0 0 1 9 (96565337299302) true).map Grid.toRows)
private def box18909_7_gram266_right : Option (Grid 12) := box18909_7_gram266_rightRows.map Grid.ofRows
private theorem box18909_7_gram266_right_eq : splitChild? row18909Orientation.signs box18909_7_gram266_run0 0 0 1 9 (96565337299302) true = box18909_7_gram266_right := by decide +kernel

private def box18909_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram266_left.bind (run row18909Orientation.signs 27 0x2196619461926152653264a1a691a491a971a951a4519251923121303210a1956194719321936453925361526532549153914391a971))).map Grid.toRows)
private def box18909_7_gram267_run0 : Option (Grid 12) := box18909_7_gram267_run0Rows.map Grid.ofRows
private theorem box18909_7_gram267_run0_eq : (box18909_7_gram266_left.bind (run row18909Orientation.signs 27 0x2196619461926152653264a1a691a491a971a951a4519251923121303210a1956194719321936453925361526532549153914391a971)) = box18909_7_gram267_run0 := by decide +kernel

private theorem box18909_7_gram267_run : box18909_7_gram266_left.bind (run row18909Orientation.signs 27 0x2196619461926152653264a1a691a491a971a951a4519251923121303210a1956194719321936453925361526532549153914391a971) = box18909_7_gram267_run0 :=
  box18909_7_gram267_run0_eq

def box18909_7_gram267 : Tree 12 := .close 27 0x2196619461926152653264a1a691a491a971a951a4519251923121303210a1956194719321936453925361526532549153914391a971
private theorem box18909_7_gram267_checked : box18909_7_gram267.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram266_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram267_run (by decide +kernel)

private def box18909_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram266_right.bind (run row18909Orientation.signs 32 0x6152653263912130321021939263615265326391632161946152653263916451213061946152653264a1a691a4916391a971a951a45163903290a1956194645354914391a97190519031))).map Grid.toRows)
private def box18909_7_gram268_run0 : Option (Grid 12) := box18909_7_gram268_run0Rows.map Grid.ofRows
private theorem box18909_7_gram268_run0_eq : (box18909_7_gram266_right.bind (run row18909Orientation.signs 32 0x6152653263912130321021939263615265326391632161946152653263916451213061946152653264a1a691a4916391a971a951a45163903290a1956194645354914391a97190519031)) = box18909_7_gram268_run0 := by decide +kernel

private def box18909_7_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram268_run0.bind (run row18909Orientation.signs 5 0x61526532639121303210))).map Grid.toRows)
private def box18909_7_gram268_run32 : Option (Grid 12) := box18909_7_gram268_run32Rows.map Grid.ofRows
private theorem box18909_7_gram268_run32_eq : (box18909_7_gram268_run0.bind (run row18909Orientation.signs 5 0x61526532639121303210)) = box18909_7_gram268_run32 := by decide +kernel

private theorem box18909_7_gram268_run : box18909_7_gram266_right.bind (run row18909Orientation.signs 37 0x6152653263912130321021939263615265326391632161946152653263916451213061946152653264a1a691a4916391a971a951a45163903290a1956194645354914391a97190519031) = box18909_7_gram268_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6152653263912130321021939263615265326391632161946152653263916451213061946152653264a1a691a4916391a971a951a45163903290a1956194645354914391a97190519031 box18909_7_gram268_run0_eq (box18909_7_gram268_run32_eq)

def box18909_7_gram268 : Tree 12 := .close 37 0x6152653263912130321021939263615265326391632161946152653263916451213061946152653264a1a691a4916391a971a951a45163903290a1956194645354914391a97190519031
private theorem box18909_7_gram268_checked : box18909_7_gram268.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram266_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram268_run (by decide +kernel)

def box18909_7_gram266 : Tree 12 := .split 7 0xa19561526532a97163906395a195 1 9 (96565337299302) box18909_7_gram267 box18909_7_gram268
private theorem box18909_7_gram266_checked : box18909_7_gram266.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram265_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram266_run box18909_7_gram266_left_eq box18909_7_gram266_right_eq box18909_7_gram267_checked box18909_7_gram268_checked

private def box18909_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram265_right.bind (run row18909Orientation.signs 32 0x615265326391213032102193926361526532639163212130321061942193925361526532645163902130321061526052653250216390213032106395619521955491))).map Grid.toRows)
private def box18909_7_gram269_run0 : Option (Grid 12) := box18909_7_gram269_run0Rows.map Grid.ofRows
private theorem box18909_7_gram269_run0_eq : (box18909_7_gram265_right.bind (run row18909Orientation.signs 32 0x615265326391213032102193926361526532639163212130321061942193925361526532645163902130321061526052653250216390213032106395619521955491)) = box18909_7_gram269_run0 := by decide +kernel

private def box18909_7_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram269_run0.bind (run row18909Orientation.signs 1 0x6152))).map Grid.toRows)
private def box18909_7_gram269_run32 : Option (Grid 12) := box18909_7_gram269_run32Rows.map Grid.ofRows
private theorem box18909_7_gram269_run32_eq : (box18909_7_gram269_run0.bind (run row18909Orientation.signs 1 0x6152)) = box18909_7_gram269_run32 := by decide +kernel

private theorem box18909_7_gram269_run : box18909_7_gram265_right.bind (run row18909Orientation.signs 33 0x615265326391213032102193926361526532639163212130321061942193925361526532645163902130321061526052653250216390213032106395619521955491) = box18909_7_gram269_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x615265326391213032102193926361526532639163212130321061942193925361526532645163902130321061526052653250216390213032106395619521955491 box18909_7_gram269_run0_eq (box18909_7_gram269_run32_eq)

def box18909_7_gram269 : Tree 12 := .close 33 0x615265326391213032102193926361526532639163212130321061942193925361526532645163902130321061526052653250216390213032106395619521955491
private theorem box18909_7_gram269_checked : box18909_7_gram269.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram265_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram269_run (by decide +kernel)

def box18909_7_gram265 : Tree 12 := .split 3 0x659392539031 5 9 (146110722639848) box18909_7_gram266 box18909_7_gram269
private theorem box18909_7_gram265_checked : box18909_7_gram265.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram264_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram265_run box18909_7_gram265_left_eq box18909_7_gram265_right_eq box18909_7_gram266_checked box18909_7_gram269_checked

private def box18909_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram264_right.bind (run row18909Orientation.signs 18 0x619464936392619261526532913243919251923163902130321043956593219392539031))).map Grid.toRows)
private def box18909_7_gram270_run0 : Option (Grid 12) := box18909_7_gram270_run0Rows.map Grid.ofRows
private theorem box18909_7_gram270_run0_eq : (box18909_7_gram264_right.bind (run row18909Orientation.signs 18 0x619464936392619261526532913243919251923163902130321043956593219392539031)) = box18909_7_gram270_run0 := by decide +kernel

private theorem box18909_7_gram270_run : box18909_7_gram264_right.bind (run row18909Orientation.signs 18 0x619464936392619261526532913243919251923163902130321043956593219392539031) = box18909_7_gram270_run0 :=
  box18909_7_gram270_run0_eq

def box18909_7_gram270 : Tree 12 := .close 18 0x619464936392619261526532913243919251923163902130321043956593219392539031
private theorem box18909_7_gram270_checked : box18909_7_gram270.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram264_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram270_run (by decide +kernel)

def box18909_7_gram264 : Tree 12 := .split 1 0x5491 3 9 (-44346197587930) box18909_7_gram265 box18909_7_gram270
private theorem box18909_7_gram264_checked : box18909_7_gram264.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram263_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram264_run box18909_7_gram264_left_eq box18909_7_gram264_right_eq box18909_7_gram265_checked box18909_7_gram270_checked

private def box18909_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram263_right.bind (run row18909Orientation.signs 16 0x9174749143519174749154919174749191747491917474914371984181947194))).map Grid.toRows)
private def box18909_7_gram271_run0 : Option (Grid 12) := box18909_7_gram271_run0Rows.map Grid.ofRows
private theorem box18909_7_gram271_run0_eq : (box18909_7_gram263_right.bind (run row18909Orientation.signs 16 0x9174749143519174749154919174749191747491917474914371984181947194)) = box18909_7_gram271_run0 := by decide +kernel

private theorem box18909_7_gram271_run : box18909_7_gram263_right.bind (run row18909Orientation.signs 16 0x9174749143519174749154919174749191747491917474914371984181947194) = box18909_7_gram271_run0 :=
  box18909_7_gram271_run0_eq

private def box18909_7_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram271_run0 0 0 3 9 (-44346197587930) false).map Grid.toRows)
private def box18909_7_gram271_left : Option (Grid 12) := box18909_7_gram271_leftRows.map Grid.ofRows
private theorem box18909_7_gram271_left_eq : splitChild? row18909Orientation.signs box18909_7_gram271_run0 0 0 3 9 (-44346197587930) false = box18909_7_gram271_left := by decide +kernel

private def box18909_7_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram271_run0 0 0 3 9 (-44346197587930) true).map Grid.toRows)
private def box18909_7_gram271_right : Option (Grid 12) := box18909_7_gram271_rightRows.map Grid.ofRows
private theorem box18909_7_gram271_right_eq : splitChild? row18909Orientation.signs box18909_7_gram271_run0 0 0 3 9 (-44346197587930) true = box18909_7_gram271_right := by decide +kernel

private def box18909_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram271_left.bind (run row18909Orientation.signs 15 0xa093a971a395a195a971a195a971a397a097a195659370939253a9719031))).map Grid.toRows)
private def box18909_7_gram272_run0 : Option (Grid 12) := box18909_7_gram272_run0Rows.map Grid.ofRows
private theorem box18909_7_gram272_run0_eq : (box18909_7_gram271_left.bind (run row18909Orientation.signs 15 0xa093a971a395a195a971a195a971a397a097a195659370939253a9719031)) = box18909_7_gram272_run0 := by decide +kernel

private theorem box18909_7_gram272_run : box18909_7_gram271_left.bind (run row18909Orientation.signs 15 0xa093a971a395a195a971a195a971a397a097a195659370939253a9719031) = box18909_7_gram272_run0 :=
  box18909_7_gram272_run0_eq

private def box18909_7_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram272_run0 0 0 5 9 (146110722639848) false).map Grid.toRows)
private def box18909_7_gram272_left : Option (Grid 12) := box18909_7_gram272_leftRows.map Grid.ofRows
private theorem box18909_7_gram272_left_eq : splitChild? row18909Orientation.signs box18909_7_gram272_run0 0 0 5 9 (146110722639848) false = box18909_7_gram272_left := by decide +kernel

private def box18909_7_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram272_run0 0 0 5 9 (146110722639848) true).map Grid.toRows)
private def box18909_7_gram272_right : Option (Grid 12) := box18909_7_gram272_rightRows.map Grid.ofRows
private theorem box18909_7_gram272_right_eq : splitChild? row18909Orientation.signs box18909_7_gram272_run0 0 0 5 9 (146110722639848) true = box18909_7_gram272_right := by decide +kernel

private def box18909_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram272_left.bind (run row18909Orientation.signs 13 0xa195a971a19561526532a971a471639072906395a19554919051))).map Grid.toRows)
private def box18909_7_gram273_run0 : Option (Grid 12) := box18909_7_gram273_run0Rows.map Grid.ofRows
private theorem box18909_7_gram273_run0_eq : (box18909_7_gram272_left.bind (run row18909Orientation.signs 13 0xa195a971a19561526532a971a471639072906395a19554919051)) = box18909_7_gram273_run0 := by decide +kernel

private theorem box18909_7_gram273_run : box18909_7_gram272_left.bind (run row18909Orientation.signs 13 0xa195a971a19561526532a971a471639072906395a19554919051) = box18909_7_gram273_run0 :=
  box18909_7_gram273_run0_eq

private def box18909_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram273_run0 0 0 3 9 (-55945995645505) false).map Grid.toRows)
private def box18909_7_gram273_left : Option (Grid 12) := box18909_7_gram273_leftRows.map Grid.ofRows
private theorem box18909_7_gram273_left_eq : splitChild? row18909Orientation.signs box18909_7_gram273_run0 0 0 3 9 (-55945995645505) false = box18909_7_gram273_left := by decide +kernel

private def box18909_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram273_run0 0 0 3 9 (-55945995645505) true).map Grid.toRows)
private def box18909_7_gram273_right : Option (Grid 12) := box18909_7_gram273_rightRows.map Grid.ofRows
private theorem box18909_7_gram273_right_eq : splitChild? row18909Orientation.signs box18909_7_gram273_run0 0 0 3 9 (-55945995645505) true = box18909_7_gram273_right := by decide +kernel

private def box18909_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram273_left.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152a052605265327691a4916391a971a271a07150714031639032907210a397539772a5a395a19561947593a293b193819370936453925376a175a14391a9719031))).map Grid.toRows)
private def box18909_7_gram274_run0 : Option (Grid 12) := box18909_7_gram274_run0Rows.map Grid.ofRows
private theorem box18909_7_gram274_run0_eq : (box18909_7_gram273_left.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152a052605265327691a4916391a971a271a07150714031639032907210a397539772a5a395a19561947593a293b193819370936453925376a175a14391a9719031)) = box18909_7_gram274_run0 := by decide +kernel

private def box18909_7_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram274_run0.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152))).map Grid.toRows)
private def box18909_7_gram274_run32 : Option (Grid 12) := box18909_7_gram274_run32Rows.map Grid.ofRows
private theorem box18909_7_gram274_run32_eq : (box18909_7_gram274_run0.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152)) = box18909_7_gram274_run32 := by decide +kernel

private def box18909_7_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram274_run32.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a69176916491))).map Grid.toRows)
private def box18909_7_gram274_run64 : Option (Grid 12) := box18909_7_gram274_run64Rows.map Grid.ofRows
private theorem box18909_7_gram274_run64_eq : (box18909_7_gram274_run32.bind (run row18909Orientation.signs 32 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a69176916491)) = box18909_7_gram274_run64 := by decide +kernel

private def box18909_7_gram274_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram274_run64.bind (run row18909Orientation.signs 15 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184))).map Grid.toRows)
private def box18909_7_gram274_run96 : Option (Grid 12) := box18909_7_gram274_run96Rows.map Grid.ofRows
private theorem box18909_7_gram274_run96_eq : (box18909_7_gram274_run64.bind (run row18909Orientation.signs 15 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184)) = box18909_7_gram274_run96 := by decide +kernel

private theorem box18909_7_gram274_run : box18909_7_gram273_left.bind (run row18909Orientation.signs 111 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152a052605265327691a4916391a971a271a07150714031639032907210a397539772a5a395a19561947593a293b193819370936453925376a175a14391a9719031) = box18909_7_gram274_run96 :=
  run_from_eq row18909Orientation.signs 32 79 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152a052605265327691a4916391a971a271a07150714031639032907210a397539772a5a395a19561947593a293b193819370936453925376a175a14391a9719031 box18909_7_gram274_run0_eq (run_from_eq row18909Orientation.signs 32 47 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152 box18909_7_gram274_run32_eq (run_from_eq row18909Orientation.signs 32 15 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a69176916491 box18909_7_gram274_run64_eq (box18909_7_gram274_run96_eq)))

def box18909_7_gram274 : Tree 12 := .close 111 0xb0848093b06260a1b271b761905198b0b9a0b4a0b980a4802130b0a6b184b4a3729392632153b06250626152a052653260a176916391b271a271b7619051a621639032902130b3a86194b184b4a372939263506261526532a691769164916391605163903290a8402130b3a8b4986194609492532153a052653263916471a27163903290a8409840213092a572a5a27561947593a2937293645392536152a052605265327691a4916391a971a271a07150714031639032907210a397539772a5a395a19561947593a293b193819370936453925376a175a14391a9719031
private theorem box18909_7_gram274_checked : box18909_7_gram274.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram273_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram274_run (by decide +kernel)

private def box18909_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram273_right.bind (run row18909Orientation.signs 32 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a2714231639032909840213042966194729360936453925361526052653276a176916391a071725140315021639032902130a19561947593b19370936453925321536152653275a14391a971903163903290))).map Grid.toRows)
private def box18909_7_gram275_run0 : Option (Grid 12) := box18909_7_gram275_run0Rows.map Grid.ofRows
private theorem box18909_7_gram275_run0_eq : (box18909_7_gram273_right.bind (run row18909Orientation.signs 32 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a2714231639032909840213042966194729360936453925361526052653276a176916391a071725140315021639032902130a19561947593b19370936453925321536152653275a14391a971903163903290)) = box18909_7_gram275_run0 := by decide +kernel

private def box18909_7_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram275_run0.bind (run row18909Orientation.signs 32 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a27142316390329098402130429661947293))).map Grid.toRows)
private def box18909_7_gram275_run32 : Option (Grid 12) := box18909_7_gram275_run32Rows.map Grid.ofRows
private theorem box18909_7_gram275_run32_eq : (box18909_7_gram275_run0.bind (run row18909Orientation.signs 32 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a27142316390329098402130429661947293)) = box18909_7_gram275_run32 := by decide +kernel

private def box18909_7_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram275_run32.bind (run row18909Orientation.signs 26 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b18472938193809392639253))).map Grid.toRows)
private def box18909_7_gram275_run64 : Option (Grid 12) := box18909_7_gram275_run64Rows.map Grid.ofRows
private theorem box18909_7_gram275_run64_eq : (box18909_7_gram275_run32.bind (run row18909Orientation.signs 26 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b18472938193809392639253)) = box18909_7_gram275_run64 := by decide +kernel

private theorem box18909_7_gram275_run : box18909_7_gram273_right.bind (run row18909Orientation.signs 90 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a2714231639032909840213042966194729360936453925361526052653276a176916391a071725140315021639032902130a19561947593b19370936453925321536152653275a14391a971903163903290) = box18909_7_gram275_run64 :=
  run_from_eq row18909Orientation.signs 32 58 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a2714231639032909840213042966194729360936453925361526052653276a176916391a071725140315021639032902130a19561947593b19370936453925321536152653275a14391a971903163903290 box18909_7_gram275_run0_eq (run_from_eq row18909Orientation.signs 32 26 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a27142316390329098402130429661947293 box18909_7_gram275_run32_eq (box18909_7_gram275_run64_eq))

def box18909_7_gram275 : Tree 12 := .close 90 0xa941a4b0b480b0a68093b062a0526052b271b761a26190516051a621502198402130321061942194b1847293819380939263925350626152653272a1a69176916491639160516321502132902130b498429692a56194219492536152653263916471a2714231639032909840213042966194729360936453925361526052653276a176916391a071725140315021639032902130a19561947593b19370936453925321536152653275a14391a971903163903290
private theorem box18909_7_gram275_checked : box18909_7_gram275.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram273_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram275_run (by decide +kernel)

def box18909_7_gram273 : Tree 12 := .split 13 0xa195a971a19561526532a971a471639072906395a19554919051 3 9 (-55945995645505) box18909_7_gram274 box18909_7_gram275
private theorem box18909_7_gram273_checked : box18909_7_gram273.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram272_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram273_run box18909_7_gram273_left_eq box18909_7_gram273_right_eq box18909_7_gram274_checked box18909_7_gram275_checked

private def box18909_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram272_right.bind (run row18909Orientation.signs 13 0x75a1a4917291a195a971a471a95172516395a195925365927591))).map Grid.toRows)
private def box18909_7_gram276_run0 : Option (Grid 12) := box18909_7_gram276_run0Rows.map Grid.ofRows
private theorem box18909_7_gram276_run0_eq : (box18909_7_gram272_right.bind (run row18909Orientation.signs 13 0x75a1a4917291a195a971a471a95172516395a195925365927591)) = box18909_7_gram276_run0 := by decide +kernel

private theorem box18909_7_gram276_run : box18909_7_gram272_right.bind (run row18909Orientation.signs 13 0x75a1a4917291a195a971a471a95172516395a195925365927591) = box18909_7_gram276_run0 :=
  box18909_7_gram276_run0_eq

private def box18909_7_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram276_run0 0 0 3 9 (-55945995645505) false).map Grid.toRows)
private def box18909_7_gram276_left : Option (Grid 12) := box18909_7_gram276_leftRows.map Grid.ofRows
private theorem box18909_7_gram276_left_eq : splitChild? row18909Orientation.signs box18909_7_gram276_run0 0 0 3 9 (-55945995645505) false = box18909_7_gram276_left := by decide +kernel

private def box18909_7_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram276_run0 0 0 3 9 (-55945995645505) true).map Grid.toRows)
private def box18909_7_gram276_right : Option (Grid 12) := box18909_7_gram276_rightRows.map Grid.ofRows
private theorem box18909_7_gram276_right_eq : splitChild? row18909Orientation.signs box18909_7_gram276_run0 0 0 3 9 (-55945995645505) true = box18909_7_gram276_right := by decide +kernel

private def box18909_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram276_left.bind (run row18909Orientation.signs 32 0xa061a6212130a610a275619472936453925321536152a05260526532a691a271a07163903290639561947293709392536492615260524271905150315397429672a57593a2934391))).map Grid.toRows)
private def box18909_7_gram277_run0 : Option (Grid 12) := box18909_7_gram277_run0Rows.map Grid.ofRows
private theorem box18909_7_gram277_run0_eq : (box18909_7_gram276_left.bind (run row18909Orientation.signs 32 0xa061a6212130a610a275619472936453925321536152a05260526532a691a271a07163903290639561947293709392536492615260524271905150315397429672a57593a2934391)) = box18909_7_gram277_run0 := by decide +kernel

private def box18909_7_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram277_run0.bind (run row18909Orientation.signs 4 0xa061a6212130a610))).map Grid.toRows)
private def box18909_7_gram277_run32 : Option (Grid 12) := box18909_7_gram277_run32Rows.map Grid.ofRows
private theorem box18909_7_gram277_run32_eq : (box18909_7_gram277_run0.bind (run row18909Orientation.signs 4 0xa061a6212130a610)) = box18909_7_gram277_run32 := by decide +kernel

private theorem box18909_7_gram277_run : box18909_7_gram276_left.bind (run row18909Orientation.signs 36 0xa061a6212130a610a275619472936453925321536152a05260526532a691a271a07163903290639561947293709392536492615260524271905150315397429672a57593a2934391) = box18909_7_gram277_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0xa061a6212130a610a275619472936453925321536152a05260526532a691a271a07163903290639561947293709392536492615260524271905150315397429672a57593a2934391 box18909_7_gram277_run0_eq (box18909_7_gram277_run32_eq)

def box18909_7_gram277 : Tree 12 := .close 36 0xa061a6212130a610a275619472936453925321536152a05260526532a691a271a07163903290639561947293709392536492615260524271905150315397429672a57593a2934391
private theorem box18909_7_gram277_checked : box18909_7_gram277.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram276_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram277_run (by decide +kernel)

private def box18909_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram276_right.bind (run row18909Orientation.signs 32 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093925321536152a0526052653264a172a1a691a27190515021329098402130539761947593729364539253215361526532a0714031639032907093925343919031))).map Grid.toRows)
private def box18909_7_gram278_run0 : Option (Grid 12) := box18909_7_gram278_run0Rows.map Grid.ofRows
private theorem box18909_7_gram278_run0_eq : (box18909_7_gram276_right.bind (run row18909Orientation.signs 32 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093925321536152a0526052653264a172a1a691a27190515021329098402130539761947593729364539253215361526532a0714031639032907093925343919031)) = box18909_7_gram278_run0 := by decide +kernel

private def box18909_7_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram278_run0.bind (run row18909Orientation.signs 32 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093))).map Grid.toRows)
private def box18909_7_gram278_run32 : Option (Grid 12) := box18909_7_gram278_run32Rows.map Grid.ofRows
private theorem box18909_7_gram278_run32_eq : (box18909_7_gram278_run0.bind (run row18909Orientation.signs 32 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093)) = box18909_7_gram278_run32 := by decide +kernel

private def box18909_7_gram278_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram278_run32.bind (run row18909Orientation.signs 10 0xb196b193b983b183b982b3626152653263916321))).map Grid.toRows)
private def box18909_7_gram278_run64 : Option (Grid 12) := box18909_7_gram278_run64Rows.map Grid.ofRows
private theorem box18909_7_gram278_run64_eq : (box18909_7_gram278_run32.bind (run row18909Orientation.signs 10 0xb196b193b983b183b982b3626152653263916321)) = box18909_7_gram278_run64 := by decide +kernel

private theorem box18909_7_gram278_run : box18909_7_gram276_right.bind (run row18909Orientation.signs 74 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093925321536152a0526052653264a172a1a691a27190515021329098402130539761947593729364539253215361526532a0714031639032907093925343919031) = box18909_7_gram278_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093925321536152a0526052653264a172a1a691a27190515021329098402130539761947593729364539253215361526532a0714031639032907093925343919031 box18909_7_gram278_run0_eq (run_from_eq row18909Orientation.signs 32 10 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093 box18909_7_gram278_run32_eq (box18909_7_gram278_run64_eq))

def box18909_7_gram278 : Tree 12 := .close 74 0xb196b193b983b183b982b36261526532639163213290984021305310b3a882b6b2a68293819392635062a3526152653260a1a271a0719051a62163215021869063903290a8409840213061946094729380937093925321536152a0526052653264a172a1a691a27190515021329098402130539761947593729364539253215361526532a0714031639032907093925343919031
private theorem box18909_7_gram278_checked : box18909_7_gram278.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram276_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram278_run (by decide +kernel)

def box18909_7_gram276 : Tree 12 := .split 13 0x75a1a4917291a195a971a471a95172516395a195925365927591 3 9 (-55945995645505) box18909_7_gram277 box18909_7_gram278
private theorem box18909_7_gram276_checked : box18909_7_gram276.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram272_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram276_run box18909_7_gram276_left_eq box18909_7_gram276_right_eq box18909_7_gram277_checked box18909_7_gram278_checked

def box18909_7_gram272 : Tree 12 := .split 15 0xa093a971a395a195a971a195a971a397a097a195659370939253a9719031 5 9 (146110722639848) box18909_7_gram273 box18909_7_gram276
private theorem box18909_7_gram272_checked : box18909_7_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram271_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram272_run box18909_7_gram272_left_eq box18909_7_gram272_right_eq box18909_7_gram273_checked box18909_7_gram276_checked

private def box18909_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram271_right.bind (run row18909Orientation.signs 32 0x429692539051502132902130925321539051502132902130925321539051502132909253215390515021213032909253215390515021329021309051502132902130925390515021329021309253215340313290925343919031))).map Grid.toRows)
private def box18909_7_gram279_run0 : Option (Grid 12) := box18909_7_gram279_run0Rows.map Grid.ofRows
private theorem box18909_7_gram279_run0_eq : (box18909_7_gram271_right.bind (run row18909Orientation.signs 32 0x429692539051502132902130925321539051502132902130925321539051502132909253215390515021213032909253215390515021329021309051502132902130925390515021329021309253215340313290925343919031)) = box18909_7_gram279_run0 := by decide +kernel

private def box18909_7_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram279_run0.bind (run row18909Orientation.signs 13 0x4296925390515021329021309253215390515021329021309253))).map Grid.toRows)
private def box18909_7_gram279_run32 : Option (Grid 12) := box18909_7_gram279_run32Rows.map Grid.ofRows
private theorem box18909_7_gram279_run32_eq : (box18909_7_gram279_run0.bind (run row18909Orientation.signs 13 0x4296925390515021329021309253215390515021329021309253)) = box18909_7_gram279_run32 := by decide +kernel

private theorem box18909_7_gram279_run : box18909_7_gram271_right.bind (run row18909Orientation.signs 45 0x429692539051502132902130925321539051502132902130925321539051502132909253215390515021213032909253215390515021329021309051502132902130925390515021329021309253215340313290925343919031) = box18909_7_gram279_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x429692539051502132902130925321539051502132902130925321539051502132909253215390515021213032909253215390515021329021309051502132902130925390515021329021309253215340313290925343919031 box18909_7_gram279_run0_eq (box18909_7_gram279_run32_eq)

private def box18909_7_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram279_run32 0 0 5 9 (146110722639848) false).map Grid.toRows)
private def box18909_7_gram279_left : Option (Grid 12) := box18909_7_gram279_leftRows.map Grid.ofRows
private theorem box18909_7_gram279_left_eq : splitChild? row18909Orientation.signs box18909_7_gram279_run32 0 0 5 9 (146110722639848) false = box18909_7_gram279_left := by decide +kernel

private def box18909_7_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram279_run32 0 0 5 9 (146110722639848) true).map Grid.toRows)
private def box18909_7_gram279_right : Option (Grid 12) := box18909_7_gram279_rightRows.map Grid.ofRows
private theorem box18909_7_gram279_right_eq : splitChild? row18909Orientation.signs box18909_7_gram279_run32 0 0 5 9 (146110722639848) true = box18909_7_gram279_right := by decide +kernel

private def box18909_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram279_left.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a971905150216390329021304296a19561942194659392536492609260529051423150213290213042969253215364923290429692536492549190514231502132902130))).map Grid.toRows)
private def box18909_7_gram280_run0 : Option (Grid 12) := box18909_7_gram280_run0Rows.map Grid.ofRows
private theorem box18909_7_gram280_run0_eq : (box18909_7_gram279_left.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a971905150216390329021304296a19561942194659392536492609260529051423150213290213042969253215364923290429692536492549190514231502132902130)) = box18909_7_gram280_run0 := by decide +kernel

private def box18909_7_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram280_run0.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a9719051))).map Grid.toRows)
private def box18909_7_gram280_run32 : Option (Grid 12) := box18909_7_gram280_run32Rows.map Grid.ofRows
private theorem box18909_7_gram280_run32_eq : (box18909_7_gram280_run0.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a9719051)) = box18909_7_gram280_run32 := by decide +kernel

private def box18909_7_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram280_run32.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391))).map Grid.toRows)
private def box18909_7_gram280_run64 : Option (Grid 12) := box18909_7_gram280_run64Rows.map Grid.ofRows
private theorem box18909_7_gram280_run64_eq : (box18909_7_gram280_run32.bind (run row18909Orientation.signs 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391)) = box18909_7_gram280_run64 := by decide +kernel

private theorem box18909_7_gram280_run : box18909_7_gram279_left.bind (run row18909Orientation.signs 96 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a971905150216390329021304296a19561942194659392536492609260529051423150213290213042969253215364923290429692536492549190514231502132902130) = box18909_7_gram280_run64 :=
  run_from_eq row18909Orientation.signs 32 64 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a971905150216390329021304296a19561942194659392536492609260529051423150213290213042969253215364923290429692536492549190514231502132902130 box18909_7_gram280_run0_eq (run_from_eq row18909Orientation.signs 32 32 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a9719051 box18909_7_gram280_run32_eq (box18909_7_gram280_run64_eq))

def box18909_7_gram280 : Tree 12 := .close 96 0x60526042653263916051534142314031542163214321502121303210429621949263925361526532649163916431423163902130321042966194219492536391647190515021213032104296619421946453925361526052653276a17691639150216390213032104296a19561942194645392536152605265326391a971905150216390329021304296a19561942194659392536492609260529051423150213290213042969253215364923290429692536492549190514231502132902130
private theorem box18909_7_gram280_checked : box18909_7_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram279_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram280_run (by decide +kernel)

private def box18909_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram279_right.bind (run row18909Orientation.signs 32 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a951905150216390984021303210a195619421938093925364926092615260526532a971a471905142315021639098402130321042966395a19521938093925390515021329098402130))).map Grid.toRows)
private def box18909_7_gram281_run0 : Option (Grid 12) := box18909_7_gram281_run0Rows.map Grid.ofRows
private theorem box18909_7_gram281_run0_eq : (box18909_7_gram279_right.bind (run row18909Orientation.signs 32 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a951905150216390984021303210a195619421938093925364926092615260526532a971a471905142315021639098402130321042966395a19521938093925390515021329098402130)) = box18909_7_gram281_run0 := by decide +kernel

private def box18909_7_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram281_run0.bind (run row18909Orientation.signs 32 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a9519051502163909840))).map Grid.toRows)
private def box18909_7_gram281_run32 : Option (Grid 12) := box18909_7_gram281_run32Rows.map Grid.ofRows
private theorem box18909_7_gram281_run32_eq : (box18909_7_gram281_run0.bind (run row18909Orientation.signs 32 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a9519051502163909840)) = box18909_7_gram281_run32 := by decide +kernel

private def box18909_7_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram281_run32.bind (run row18909Orientation.signs 3 0x3120329882b6))).map Grid.toRows)
private def box18909_7_gram281_run64 : Option (Grid 12) := box18909_7_gram281_run64Rows.map Grid.ofRows
private theorem box18909_7_gram281_run64_eq : (box18909_7_gram281_run32.bind (run row18909Orientation.signs 3 0x3120329882b6)) = box18909_7_gram281_run64 := by decide +kernel

private theorem box18909_7_gram281_run : box18909_7_gram279_right.bind (run row18909Orientation.signs 67 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a951905150216390984021303210a195619421938093925364926092615260526532a971a471905142315021639098402130321042966395a19521938093925390515021329098402130) = box18909_7_gram281_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a951905150216390984021303210a195619421938093925364926092615260526532a971a471905142315021639098402130321042966395a19521938093925390515021329098402130 box18909_7_gram281_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a9519051502163909840 box18909_7_gram281_run32_eq (box18909_7_gram281_run64_eq))

def box18909_7_gram281 : Tree 12 := .close 67 0x3120329882b6b2658693829321939263b562653286316321639098402130321061946094819321938093925361526052653264a1a691a4916391a971a951905150216390984021303210a195619421938093925364926092615260526532a971a471905142315021639098402130321042966395a19521938093925390515021329098402130
private theorem box18909_7_gram281_checked : box18909_7_gram281.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram279_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram281_run (by decide +kernel)

def box18909_7_gram279 : Tree 12 := .split 45 0x429692539051502132902130925321539051502132902130925321539051502132909253215390515021213032909253215390515021329021309051502132902130925390515021329021309253215340313290925343919031 5 9 (146110722639848) box18909_7_gram280 box18909_7_gram281
private theorem box18909_7_gram279_checked : box18909_7_gram279.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram271_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram279_run box18909_7_gram279_left_eq box18909_7_gram279_right_eq box18909_7_gram280_checked box18909_7_gram281_checked

def box18909_7_gram271 : Tree 12 := .split 16 0x9174749143519174749154919174749191747491917474914371984181947194 3 9 (-44346197587930) box18909_7_gram272 box18909_7_gram279
private theorem box18909_7_gram271_checked : box18909_7_gram271.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram263_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram271_run box18909_7_gram271_left_eq box18909_7_gram271_right_eq box18909_7_gram272_checked box18909_7_gram279_checked

def box18909_7_gram263 : Tree 12 := .split 2 0x63959051 1 9 (110805025951411) box18909_7_gram264 box18909_7_gram271
theorem box18909_7_gram263_checked : box18909_7_gram263.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram262_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram263_run box18909_7_gram263_left_eq box18909_7_gram263_right_eq box18909_7_gram264_checked box18909_7_gram271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
