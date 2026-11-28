module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_12_gram211_run : box18909_12_gram183_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram183_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram183_right

private def box18909_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram183_right 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram211_left : Option (Grid 12) := box18909_12_gram211_leftRows.map Grid.ofRows
private theorem box18909_12_gram211_left_eq : splitChild? row18909Orientation.signs box18909_12_gram183_right 0 0 1 9 (55829898340168) false = box18909_12_gram211_left := by decide +kernel

private def box18909_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram183_right 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram211_right : Option (Grid 12) := box18909_12_gram211_rightRows.map Grid.ofRows
private theorem box18909_12_gram211_right_eq : splitChild? row18909Orientation.signs box18909_12_gram183_right 0 0 1 9 (55829898340168) true = box18909_12_gram211_right := by decide +kernel

private def box18909_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram211_left.bind (run row18909Orientation.signs 16 0xa195a971a951a195a971a951a195a971a951a195a971a195a971a951a1959251))).map Grid.toRows)
private def box18909_12_gram212_run0 : Option (Grid 12) := box18909_12_gram212_run0Rows.map Grid.ofRows
private theorem box18909_12_gram212_run0_eq : (box18909_12_gram211_left.bind (run row18909Orientation.signs 16 0xa195a971a951a195a971a951a195a971a951a195a971a195a971a951a1959251)) = box18909_12_gram212_run0 := by decide +kernel

private theorem box18909_12_gram212_run : box18909_12_gram211_left.bind (run row18909Orientation.signs 16 0xa195a971a951a195a971a951a195a971a951a195a971a195a971a951a1959251) = box18909_12_gram212_run0 :=
  box18909_12_gram212_run0_eq

private def box18909_12_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram212_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram212_left : Option (Grid 12) := box18909_12_gram212_leftRows.map Grid.ofRows
private theorem box18909_12_gram212_left_eq : splitChild? row18909Orientation.signs box18909_12_gram212_run0 0 0 3 9 (-94839057151027) false = box18909_12_gram212_left := by decide +kernel

private def box18909_12_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram212_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram212_right : Option (Grid 12) := box18909_12_gram212_rightRows.map Grid.ofRows
private theorem box18909_12_gram212_right_eq : splitChild? row18909Orientation.signs box18909_12_gram212_run0 0 0 3 9 (-94839057151027) true = box18909_12_gram212_right := by decide +kernel

private def box18909_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram212_left.bind (run row18909Orientation.signs 10 0x95315321213032a5a3975397759375a1a291a951))).map Grid.toRows)
private def box18909_12_gram213_run0 : Option (Grid 12) := box18909_12_gram213_run0Rows.map Grid.ofRows
private theorem box18909_12_gram213_run0_eq : (box18909_12_gram212_left.bind (run row18909Orientation.signs 10 0x95315321213032a5a3975397759375a1a291a951)) = box18909_12_gram213_run0 := by decide +kernel

private theorem box18909_12_gram213_run : box18909_12_gram212_left.bind (run row18909Orientation.signs 10 0x95315321213032a5a3975397759375a1a291a951) = box18909_12_gram213_run0 :=
  box18909_12_gram213_run0_eq

def box18909_12_gram213 : Tree 12 := .close 10 0x95315321213032a5a3975397759375a1a291a951
private theorem box18909_12_gram213_checked : box18909_12_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram212_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram213_run (by decide +kernel)

private def box18909_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram212_right.bind (run row18909Orientation.signs 8 0x31202195953292519231213032102193))).map Grid.toRows)
private def box18909_12_gram214_run0 : Option (Grid 12) := box18909_12_gram214_run0Rows.map Grid.ofRows
private theorem box18909_12_gram214_run0_eq : (box18909_12_gram212_right.bind (run row18909Orientation.signs 8 0x31202195953292519231213032102193)) = box18909_12_gram214_run0 := by decide +kernel

private theorem box18909_12_gram214_run : box18909_12_gram212_right.bind (run row18909Orientation.signs 8 0x31202195953292519231213032102193) = box18909_12_gram214_run0 :=
  box18909_12_gram214_run0_eq

def box18909_12_gram214 : Tree 12 := .close 8 0x31202195953292519231213032102193
private theorem box18909_12_gram214_checked : box18909_12_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram214_run (by decide +kernel)

def box18909_12_gram212 : Tree 12 := .split 16 0xa195a971a951a195a971a951a195a971a951a195a971a195a971a951a1959251 3 9 (-94839057151027) box18909_12_gram213 box18909_12_gram214
private theorem box18909_12_gram212_checked : box18909_12_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram211_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram212_run box18909_12_gram212_left_eq box18909_12_gram212_right_eq box18909_12_gram213_checked box18909_12_gram214_checked

private def box18909_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram211_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_12_gram215_run0 : Option (Grid 12) := box18909_12_gram215_run0Rows.map Grid.ofRows
private theorem box18909_12_gram215_run0_eq : (box18909_12_gram211_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_12_gram215_run0 := by decide +kernel

private theorem box18909_12_gram215_run : box18909_12_gram211_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_12_gram215_run0 :=
  box18909_12_gram215_run0_eq

private def box18909_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram215_run0 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram215_left : Option (Grid 12) := box18909_12_gram215_leftRows.map Grid.ofRows
private theorem box18909_12_gram215_left_eq : splitChild? row18909Orientation.signs box18909_12_gram215_run0 0 0 3 9 (-94839057151027) false = box18909_12_gram215_left := by decide +kernel

private def box18909_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram215_run0 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram215_right : Option (Grid 12) := box18909_12_gram215_rightRows.map Grid.ofRows
private theorem box18909_12_gram215_right_eq : splitChild? row18909Orientation.signs box18909_12_gram215_run0 0 0 3 9 (-94839057151027) true = box18909_12_gram215_right := by decide +kernel

private def box18909_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram215_left.bind (run row18909Orientation.signs 15 0x75a1a971a195a971a195a971a195a971a397a097a19570934391a9719031))).map Grid.toRows)
private def box18909_12_gram216_run0 : Option (Grid 12) := box18909_12_gram216_run0Rows.map Grid.ofRows
private theorem box18909_12_gram216_run0_eq : (box18909_12_gram215_left.bind (run row18909Orientation.signs 15 0x75a1a971a195a971a195a971a195a971a397a097a19570934391a9719031)) = box18909_12_gram216_run0 := by decide +kernel

private theorem box18909_12_gram216_run : box18909_12_gram215_left.bind (run row18909Orientation.signs 15 0x75a1a971a195a971a195a971a195a971a397a097a19570934391a9719031) = box18909_12_gram216_run0 :=
  box18909_12_gram216_run0_eq

private def box18909_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram216_run0 0 0 5 9 (116260583546955) false).map Grid.toRows)
private def box18909_12_gram216_left : Option (Grid 12) := box18909_12_gram216_leftRows.map Grid.ofRows
private theorem box18909_12_gram216_left_eq : splitChild? row18909Orientation.signs box18909_12_gram216_run0 0 0 5 9 (116260583546955) false = box18909_12_gram216_left := by decide +kernel

private def box18909_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram216_run0 0 0 5 9 (116260583546955) true).map Grid.toRows)
private def box18909_12_gram216_right : Option (Grid 12) := box18909_12_gram216_rightRows.map Grid.ofRows
private theorem box18909_12_gram216_right_eq : splitChild? row18909Orientation.signs box18909_12_gram216_run0 0 0 5 9 (116260583546955) true = box18909_12_gram216_right := by decide +kernel

private def box18909_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram216_left.bind (run row18909Orientation.signs 32 0x2130321053976194215361526052653275a1645190516051503163902130321053976395a1956194645321536152653275a1a971a95190516390605265325031639053976395a19575a1a97165975397a19554919051))).map Grid.toRows)
private def box18909_12_gram217_run0 : Option (Grid 12) := box18909_12_gram217_run0Rows.map Grid.ofRows
private theorem box18909_12_gram217_run0_eq : (box18909_12_gram216_left.bind (run row18909Orientation.signs 32 0x2130321053976194215361526052653275a1645190516051503163902130321053976395a1956194645321536152653275a1a971a95190516390605265325031639053976395a19575a1a97165975397a19554919051)) = box18909_12_gram217_run0 := by decide +kernel

private def box18909_12_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram217_run0.bind (run row18909Orientation.signs 11 0x2130321053976194215361526052653275a164519051))).map Grid.toRows)
private def box18909_12_gram217_run32 : Option (Grid 12) := box18909_12_gram217_run32Rows.map Grid.ofRows
private theorem box18909_12_gram217_run32_eq : (box18909_12_gram217_run0.bind (run row18909Orientation.signs 11 0x2130321053976194215361526052653275a164519051)) = box18909_12_gram217_run32 := by decide +kernel

private theorem box18909_12_gram217_run : box18909_12_gram216_left.bind (run row18909Orientation.signs 43 0x2130321053976194215361526052653275a1645190516051503163902130321053976395a1956194645321536152653275a1a971a95190516390605265325031639053976395a19575a1a97165975397a19554919051) = box18909_12_gram217_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x2130321053976194215361526052653275a1645190516051503163902130321053976395a1956194645321536152653275a1a971a95190516390605265325031639053976395a19575a1a97165975397a19554919051 box18909_12_gram217_run0_eq (box18909_12_gram217_run32_eq)

private def box18909_12_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram217_run32 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram217_left : Option (Grid 12) := box18909_12_gram217_leftRows.map Grid.ofRows
private theorem box18909_12_gram217_left_eq : splitChild? row18909Orientation.signs box18909_12_gram217_run32 0 0 1 9 (70450766768023) false = box18909_12_gram217_left := by decide +kernel

private def box18909_12_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram217_run32 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram217_right : Option (Grid 12) := box18909_12_gram217_rightRows.map Grid.ofRows
private theorem box18909_12_gram217_right_eq : splitChild? row18909Orientation.signs box18909_12_gram217_run32 0 0 1 9 (70450766768023) true = box18909_12_gram217_right := by decide +kernel

private def box18909_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram217_left.bind (run row18909Orientation.signs 32 0xa06260a1a691a971a961a031a62161a02130a6203210a397219692a532a5a1956152a05260526532a691a291a9719261a9516051a03150316390a397a195619471939253a971a95164519051))).map Grid.toRows)
private def box18909_12_gram218_run0 : Option (Grid 12) := box18909_12_gram218_run0Rows.map Grid.ofRows
private theorem box18909_12_gram218_run0_eq : (box18909_12_gram217_left.bind (run row18909Orientation.signs 32 0xa06260a1a691a971a961a031a62161a02130a6203210a397219692a532a5a1956152a05260526532a691a291a9719261a9516051a03150316390a397a195619471939253a971a95164519051)) = box18909_12_gram218_run0 := by decide +kernel

private def box18909_12_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram218_run0.bind (run row18909Orientation.signs 6 0xa06260a1a691a971a961a031))).map Grid.toRows)
private def box18909_12_gram218_run32 : Option (Grid 12) := box18909_12_gram218_run32Rows.map Grid.ofRows
private theorem box18909_12_gram218_run32_eq : (box18909_12_gram218_run0.bind (run row18909Orientation.signs 6 0xa06260a1a691a971a961a031)) = box18909_12_gram218_run32 := by decide +kernel

private theorem box18909_12_gram218_run : box18909_12_gram217_left.bind (run row18909Orientation.signs 38 0xa06260a1a691a971a961a031a62161a02130a6203210a397219692a532a5a1956152a05260526532a691a291a9719261a9516051a03150316390a397a195619471939253a971a95164519051) = box18909_12_gram218_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0xa06260a1a691a971a961a031a62161a02130a6203210a397219692a532a5a1956152a05260526532a691a291a9719261a9516051a03150316390a397a195619471939253a971a95164519051 box18909_12_gram218_run0_eq (box18909_12_gram218_run32_eq)

def box18909_12_gram218 : Tree 12 := .close 38 0xa06260a1a691a971a961a031a62161a02130a6203210a397219692a532a5a1956152a05260526532a691a291a9719261a9516051a03150316390a397a195619471939253a971a95164519051
private theorem box18909_12_gram218_checked : box18909_12_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram217_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram218_run (by decide +kernel)

private def box18909_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram217_right.bind (run row18909Orientation.signs 32 0x631061956052653265916051503163505397619550626052653275a16391605163903210a1956194759321536152605265326391a9716451905160515031639021303210))).map Grid.toRows)
private def box18909_12_gram219_run0 : Option (Grid 12) := box18909_12_gram219_run0Rows.map Grid.ofRows
private theorem box18909_12_gram219_run0_eq : (box18909_12_gram217_right.bind (run row18909Orientation.signs 32 0x631061956052653265916051503163505397619550626052653275a16391605163903210a1956194759321536152605265326391a9716451905160515031639021303210)) = box18909_12_gram219_run0 := by decide +kernel

private def box18909_12_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram219_run0.bind (run row18909Orientation.signs 2 0x63106195))).map Grid.toRows)
private def box18909_12_gram219_run32 : Option (Grid 12) := box18909_12_gram219_run32Rows.map Grid.ofRows
private theorem box18909_12_gram219_run32_eq : (box18909_12_gram219_run0.bind (run row18909Orientation.signs 2 0x63106195)) = box18909_12_gram219_run32 := by decide +kernel

private theorem box18909_12_gram219_run : box18909_12_gram217_right.bind (run row18909Orientation.signs 34 0x631061956052653265916051503163505397619550626052653275a16391605163903210a1956194759321536152605265326391a9716451905160515031639021303210) = box18909_12_gram219_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x631061956052653265916051503163505397619550626052653275a16391605163903210a1956194759321536152605265326391a9716451905160515031639021303210 box18909_12_gram219_run0_eq (box18909_12_gram219_run32_eq)

def box18909_12_gram219 : Tree 12 := .close 34 0x631061956052653265916051503163505397619550626052653275a16391605163903210a1956194759321536152605265326391a9716451905160515031639021303210
private theorem box18909_12_gram219_checked : box18909_12_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram217_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram219_run (by decide +kernel)

def box18909_12_gram217 : Tree 12 := .split 43 0x2130321053976194215361526052653275a1645190516051503163902130321053976395a1956194645321536152653275a1a971a95190516390605265325031639053976395a19575a1a97165975397a19554919051 1 9 (70450766768023) box18909_12_gram218 box18909_12_gram219
private theorem box18909_12_gram217_checked : box18909_12_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram217_run box18909_12_gram217_left_eq box18909_12_gram217_right_eq box18909_12_gram218_checked box18909_12_gram219_checked

private def box18909_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram216_right.bind (run row18909Orientation.signs 24 0x50212130321032a52153a2103210a3975397a1957593a05275a1a971a951a231a03121303210a397a1952195a093a951))).map Grid.toRows)
private def box18909_12_gram220_run0 : Option (Grid 12) := box18909_12_gram220_run0Rows.map Grid.ofRows
private theorem box18909_12_gram220_run0_eq : (box18909_12_gram216_right.bind (run row18909Orientation.signs 24 0x50212130321032a52153a2103210a3975397a1957593a05275a1a971a951a231a03121303210a397a1952195a093a951)) = box18909_12_gram220_run0 := by decide +kernel

private theorem box18909_12_gram220_run : box18909_12_gram216_right.bind (run row18909Orientation.signs 24 0x50212130321032a52153a2103210a3975397a1957593a05275a1a971a951a231a03121303210a397a1952195a093a951) = box18909_12_gram220_run0 :=
  box18909_12_gram220_run0_eq

def box18909_12_gram220 : Tree 12 := .close 24 0x50212130321032a52153a2103210a3975397a1957593a05275a1a971a951a231a03121303210a397a1952195a093a951
private theorem box18909_12_gram220_checked : box18909_12_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram216_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram220_run (by decide +kernel)

def box18909_12_gram216 : Tree 12 := .split 15 0x75a1a971a195a971a195a971a195a971a397a097a19570934391a9719031 5 9 (116260583546955) box18909_12_gram217 box18909_12_gram220
private theorem box18909_12_gram216_checked : box18909_12_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram215_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram216_run box18909_12_gram216_left_eq box18909_12_gram216_right_eq box18909_12_gram217_checked box18909_12_gram220_checked

private def box18909_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram215_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195659371939031))).map Grid.toRows)
private def box18909_12_gram221_run0 : Option (Grid 12) := box18909_12_gram221_run0Rows.map Grid.ofRows
private theorem box18909_12_gram221_run0_eq : (box18909_12_gram215_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195659371939031)) = box18909_12_gram221_run0 := by decide +kernel

private theorem box18909_12_gram221_run : box18909_12_gram215_right.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195659371939031) = box18909_12_gram221_run0 :=
  box18909_12_gram221_run0_eq

private def box18909_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram221_run0 0 0 5 9 (116260583546955) false).map Grid.toRows)
private def box18909_12_gram221_left : Option (Grid 12) := box18909_12_gram221_leftRows.map Grid.ofRows
private theorem box18909_12_gram221_left_eq : splitChild? row18909Orientation.signs box18909_12_gram221_run0 0 0 5 9 (116260583546955) false = box18909_12_gram221_left := by decide +kernel

private def box18909_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram221_run0 0 0 5 9 (116260583546955) true).map Grid.toRows)
private def box18909_12_gram221_right : Option (Grid 12) := box18909_12_gram221_rightRows.map Grid.ofRows
private theorem box18909_12_gram221_right_eq : splitChild? row18909Orientation.signs box18909_12_gram221_run0 0 0 5 9 (116260583546955) true = box18909_12_gram221_right := by decide +kernel

private def box18909_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram221_left.bind (run row18909Orientation.signs 17 0x75a1769176a1a195619561526532a971a9516390a4956395a19575935491a9719051))).map Grid.toRows)
private def box18909_12_gram222_run0 : Option (Grid 12) := box18909_12_gram222_run0Rows.map Grid.ofRows
private theorem box18909_12_gram222_run0_eq : (box18909_12_gram221_left.bind (run row18909Orientation.signs 17 0x75a1769176a1a195619561526532a971a9516390a4956395a19575935491a9719051)) = box18909_12_gram222_run0 := by decide +kernel

private theorem box18909_12_gram222_run : box18909_12_gram221_left.bind (run row18909Orientation.signs 17 0x75a1769176a1a195619561526532a971a9516390a4956395a19575935491a9719051) = box18909_12_gram222_run0 :=
  box18909_12_gram222_run0_eq

private def box18909_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram222_run0 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram222_left : Option (Grid 12) := box18909_12_gram222_leftRows.map Grid.ofRows
private theorem box18909_12_gram222_left_eq : splitChild? row18909Orientation.signs box18909_12_gram222_run0 0 0 1 9 (70450766768023) false = box18909_12_gram222_left := by decide +kernel

private def box18909_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram222_run0 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram222_right : Option (Grid 12) := box18909_12_gram222_rightRows.map Grid.ofRows
private theorem box18909_12_gram222_right_eq : splitChild? row18909Orientation.signs box18909_12_gram222_run0 0 0 1 9 (70450766768023) true = box18909_12_gram222_right := by decide +kernel

private def box18909_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram222_left.bind (run row18909Orientation.signs 32 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052653275a164a1a49163914391a291a971a951a45192514051503150216390213032104395a1956194719321536152653264a1a691a49154915391a971a9519031))).map Grid.toRows)
private def box18909_12_gram223_run0 : Option (Grid 12) := box18909_12_gram223_run0Rows.map Grid.ofRows
private theorem box18909_12_gram223_run0_eq : (box18909_12_gram222_left.bind (run row18909Orientation.signs 32 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052653275a164a1a49163914391a291a971a951a45192514051503150216390213032104395a1956194719321536152653264a1a691a49154915391a971a9519031)) = box18909_12_gram223_run0 := by decide +kernel

private def box18909_12_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram223_run0.bind (run row18909Orientation.signs 32 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052))).map Grid.toRows)
private def box18909_12_gram223_run32 : Option (Grid 12) := box18909_12_gram223_run32Rows.map Grid.ofRows
private theorem box18909_12_gram223_run32_eq : (box18909_12_gram223_run0.bind (run row18909Orientation.signs 32 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052)) = box18909_12_gram223_run32 := by decide +kernel

private def box18909_12_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram223_run32.bind (run row18909Orientation.signs 11 0x836286326391632182402130321086baa8b682b6b2a6))).map Grid.toRows)
private def box18909_12_gram223_run64 : Option (Grid 12) := box18909_12_gram223_run64Rows.map Grid.ofRows
private theorem box18909_12_gram223_run64_eq : (box18909_12_gram223_run32.bind (run row18909Orientation.signs 11 0x836286326391632182402130321086baa8b682b6b2a6)) = box18909_12_gram223_run64 := by decide +kernel

private theorem box18909_12_gram223_run : box18909_12_gram222_left.bind (run row18909Orientation.signs 75 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052653275a164a1a49163914391a291a971a951a45192514051503150216390213032104395a1956194719321536152653264a1a691a49154915391a971a9519031) = box18909_12_gram223_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052653275a164a1a49163914391a291a971a951a45192514051503150216390213032104395a1956194719321536152653264a1a691a49154915391a971a9519031 box18909_12_gram223_run0_eq (run_from_eq row18909Orientation.signs 32 11 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052 box18909_12_gram223_run32_eq (box18909_12_gram223_run64_eq))

def box18909_12_gram223 : Tree 12 := .close 75 0x836286326391632182402130321086baa8b682b6b2a64296219692a592638653639261526532a6916391a291a9719261854142314031a62163214321a84085402130321053974296219692a5a195619481436152a052653275a164a1a49163914391a291a971a951a45192514051503150216390213032104395a1956194719321536152653264a1a691a49154915391a971a9519031
private theorem box18909_12_gram223_checked : box18909_12_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram222_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram223_run (by decide +kernel)

private def box18909_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram222_right.bind (run row18909Orientation.signs 32 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a9719261645121303210219692a5a19561946152653264a1a6916391a971a19561946152653264a1a691a491a971a451a2516390a1956475719374915491a9719031))).map Grid.toRows)
private def box18909_12_gram224_run0 : Option (Grid 12) := box18909_12_gram224_run0Rows.map Grid.ofRows
private theorem box18909_12_gram224_run0_eq : (box18909_12_gram222_right.bind (run row18909Orientation.signs 32 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a9719261645121303210219692a5a19561946152653264a1a6916391a971a19561946152653264a1a691a491a971a451a2516390a1956475719374915491a9719031)) = box18909_12_gram224_run0 := by decide +kernel

private def box18909_12_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram224_run0.bind (run row18909Orientation.signs 25 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a971))).map Grid.toRows)
private def box18909_12_gram224_run32 : Option (Grid 12) := box18909_12_gram224_run32Rows.map Grid.ofRows
private theorem box18909_12_gram224_run32_eq : (box18909_12_gram224_run0.bind (run row18909Orientation.signs 25 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a971)) = box18909_12_gram224_run32 := by decide +kernel

private theorem box18909_12_gram224_run : box18909_12_gram222_right.bind (run row18909Orientation.signs 57 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a9719261645121303210219692a5a19561946152653264a1a6916391a971a19561946152653264a1a691a491a971a451a2516390a1956475719374915491a9719031) = box18909_12_gram224_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a9719261645121303210219692a5a19561946152653264a1a6916391a971a19561946152653264a1a691a491a971a451a2516390a1956475719374915491a9719031 box18909_12_gram224_run0_eq (box18909_12_gram224_run32_eq)

def box18909_12_gram224 : Tree 12 := .close 57 0x605265916031632150212130321021966395926363926152653263919261632121303210219692a56395619461526532a9719261645121303210219692a5a19561946152653264a1a6916391a971a19561946152653264a1a691a491a971a451a2516390a1956475719374915491a9719031
private theorem box18909_12_gram224_checked : box18909_12_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram222_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram224_run (by decide +kernel)

def box18909_12_gram222 : Tree 12 := .split 17 0x75a1769176a1a195619561526532a971a9516390a4956395a19575935491a9719051 1 9 (70450766768023) box18909_12_gram223 box18909_12_gram224
private theorem box18909_12_gram222_checked : box18909_12_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram221_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram222_run box18909_12_gram222_left_eq box18909_12_gram222_right_eq box18909_12_gram223_checked box18909_12_gram224_checked

private def box18909_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram221_right.bind (run row18909Orientation.signs 32 0xa195619464a1a691a491a971a95121303210a195a0936152a05260526532a291a971a951a45192515021639021303210a397a4956395a195619521955491a971a9519051))).map Grid.toRows)
private def box18909_12_gram225_run0 : Option (Grid 12) := box18909_12_gram225_run0Rows.map Grid.ofRows
private theorem box18909_12_gram225_run0_eq : (box18909_12_gram221_right.bind (run row18909Orientation.signs 32 0xa195619464a1a691a491a971a95121303210a195a0936152a05260526532a291a971a951a45192515021639021303210a397a4956395a195619521955491a971a9519051)) = box18909_12_gram225_run0 := by decide +kernel

private def box18909_12_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram225_run0.bind (run row18909Orientation.signs 2 0xa1956194))).map Grid.toRows)
private def box18909_12_gram225_run32 : Option (Grid 12) := box18909_12_gram225_run32Rows.map Grid.ofRows
private theorem box18909_12_gram225_run32_eq : (box18909_12_gram225_run0.bind (run row18909Orientation.signs 2 0xa1956194)) = box18909_12_gram225_run32 := by decide +kernel

private theorem box18909_12_gram225_run : box18909_12_gram221_right.bind (run row18909Orientation.signs 34 0xa195619464a1a691a491a971a95121303210a195a0936152a05260526532a291a971a951a45192515021639021303210a397a4956395a195619521955491a971a9519051) = box18909_12_gram225_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0xa195619464a1a691a491a971a95121303210a195a0936152a05260526532a291a971a951a45192515021639021303210a397a4956395a195619521955491a971a9519051 box18909_12_gram225_run0_eq (box18909_12_gram225_run32_eq)

private def box18909_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram225_run32 0 0 1 9 (70450766768023) false).map Grid.toRows)
private def box18909_12_gram225_left : Option (Grid 12) := box18909_12_gram225_leftRows.map Grid.ofRows
private theorem box18909_12_gram225_left_eq : splitChild? row18909Orientation.signs box18909_12_gram225_run32 0 0 1 9 (70450766768023) false = box18909_12_gram225_left := by decide +kernel

private def box18909_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram225_run32 0 0 1 9 (70450766768023) true).map Grid.toRows)
private def box18909_12_gram225_right : Option (Grid 12) := box18909_12_gram225_rightRows.map Grid.ofRows
private theorem box18909_12_gram225_right_eq : splitChild? row18909Orientation.signs box18909_12_gram225_run32 0 0 1 9 (70450766768023) true = box18909_12_gram225_right := by decide +kernel

private def box18909_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram225_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951))).map Grid.toRows)
private def box18909_12_gram226_run0 : Option (Grid 12) := box18909_12_gram226_run0Rows.map Grid.ofRows
private theorem box18909_12_gram226_run0_eq : (box18909_12_gram225_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951)) = box18909_12_gram226_run0 := by decide +kernel

private theorem box18909_12_gram226_run : box18909_12_gram225_left.bind (run row18909Orientation.signs 7 0x953153a993a7a397a391a971a951) = box18909_12_gram226_run0 :=
  box18909_12_gram226_run0_eq

def box18909_12_gram226 : Tree 12 := .close 7 0x953153a993a7a397a391a971a951
private theorem box18909_12_gram226_checked : box18909_12_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram225_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram226_run (by decide +kernel)

private def box18909_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram225_right.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1a6917591a49163914391a291a9719261a951a45143519841a0316390a397a1956194819371936152a052653264a160a1a691a49154916391a291a95190316390))).map Grid.toRows)
private def box18909_12_gram227_run0 : Option (Grid 12) := box18909_12_gram227_run0Rows.map Grid.ofRows
private theorem box18909_12_gram227_run0_eq : (box18909_12_gram225_right.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1a6917591a49163914391a291a9719261a951a45143519841a0316390a397a1956194819371936152a052653264a160a1a691a49154916391a291a95190316390)) = box18909_12_gram227_run0 := by decide +kernel

private def box18909_12_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram227_run0.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1))).map Grid.toRows)
private def box18909_12_gram227_run32 : Option (Grid 12) := box18909_12_gram227_run32Rows.map Grid.ofRows
private theorem box18909_12_gram227_run32_eq : (box18909_12_gram227_run0.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1)) = box18909_12_gram227_run32 := by decide +kernel

private def box18909_12_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram227_run32.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052))).map Grid.toRows)
private def box18909_12_gram227_run64 : Option (Grid 12) := box18909_12_gram227_run64Rows.map Grid.ofRows
private theorem box18909_12_gram227_run64_eq : (box18909_12_gram227_run32.bind (run row18909Orientation.signs 32 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052)) = box18909_12_gram227_run64 := by decide +kernel

private def box18909_12_gram227_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram227_run64.bind (run row18909Orientation.signs 3 0xa0b8a8b6b084))).map Grid.toRows)
private def box18909_12_gram227_run96 : Option (Grid 12) := box18909_12_gram227_run96Rows.map Grid.ofRows
private theorem box18909_12_gram227_run96_eq : (box18909_12_gram227_run64.bind (run row18909Orientation.signs 3 0xa0b8a8b6b084)) = box18909_12_gram227_run96 := by decide +kernel

private theorem box18909_12_gram227_run : box18909_12_gram225_right.bind (run row18909Orientation.signs 99 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1a6917591a49163914391a291a9719261a951a45143519841a0316390a397a1956194819371936152a052653264a160a1a691a49154916391a291a95190316390) = box18909_12_gram227_run96 :=
  run_from_eq row18909Orientation.signs 32 67 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1a6917591a49163914391a291a9719261a951a45143519841a0316390a397a1956194819371936152a052653264a160a1a691a49154916391a291a95190316390 box18909_12_gram227_run0_eq (run_from_eq row18909Orientation.signs 32 35 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1 box18909_12_gram227_run32_eq (run_from_eq row18909Orientation.signs 32 3 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052 box18909_12_gram227_run64_eq (box18909_12_gram227_run96_eq)))

def box18909_12_gram227 : Tree 12 := .close 99 0xa0b8a8b6b084b4a3b062a052605243a160a1a6918691a491a971a05140515031a6219840a2402130a31086bab3a8a3975397b2a6429692a5a1952195a293814350626152a052653275a163a143a190a160a1a691a491a3916391a291a971a95140514231a0315031a6213290a840a397539792a5a19550626152a052653275a190a160a140a1a6917591a49163914391a291a9719261a951a45143519841a0316390a397a1956194819371936152a052653264a160a1a691a49154916391a291a95190316390
private theorem box18909_12_gram227_checked : box18909_12_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram225_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram227_run (by decide +kernel)

def box18909_12_gram225 : Tree 12 := .split 34 0xa195619464a1a691a491a971a95121303210a195a0936152a05260526532a291a971a951a45192515021639021303210a397a4956395a195619521955491a971a9519051 1 9 (70450766768023) box18909_12_gram226 box18909_12_gram227
private theorem box18909_12_gram225_checked : box18909_12_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram221_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram225_run box18909_12_gram225_left_eq box18909_12_gram225_right_eq box18909_12_gram226_checked box18909_12_gram227_checked

def box18909_12_gram221 : Tree 12 := .split 8 0xa195a971a195a971a195659371939031 5 9 (116260583546955) box18909_12_gram222 box18909_12_gram225
private theorem box18909_12_gram221_checked : box18909_12_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram215_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram221_run box18909_12_gram221_left_eq box18909_12_gram221_right_eq box18909_12_gram222_checked box18909_12_gram225_checked

def box18909_12_gram215 : Tree 12 := .split 1 0x9051 3 9 (-94839057151027) box18909_12_gram216 box18909_12_gram221
private theorem box18909_12_gram215_checked : box18909_12_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram211_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram215_run box18909_12_gram215_left_eq box18909_12_gram215_right_eq box18909_12_gram216_checked box18909_12_gram221_checked

def box18909_12_gram211 : Tree 12 := .split 0 0x0 1 9 (55829898340168) box18909_12_gram212 box18909_12_gram215
theorem box18909_12_gram211_checked : box18909_12_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram183_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram211_run box18909_12_gram211_left_eq box18909_12_gram211_right_eq box18909_12_gram212_checked box18909_12_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
