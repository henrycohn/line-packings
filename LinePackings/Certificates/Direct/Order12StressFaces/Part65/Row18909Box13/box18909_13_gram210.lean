module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram194_right.bind (run row18909Orientation.signs 4 0x43515491a9719051))).map Grid.toRows)
private def box18909_13_gram210_run0 : Option (Grid 12) := box18909_13_gram210_run0Rows.map Grid.ofRows
private theorem box18909_13_gram210_run0_eq : (box18909_13_gram194_right.bind (run row18909Orientation.signs 4 0x43515491a9719051)) = box18909_13_gram210_run0 := by decide +kernel

private theorem box18909_13_gram210_run : box18909_13_gram194_right.bind (run row18909Orientation.signs 4 0x43515491a9719051) = box18909_13_gram210_run0 :=
  box18909_13_gram210_run0_eq

private def box18909_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram210_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18909_13_gram210_left : Option (Grid 12) := box18909_13_gram210_leftRows.map Grid.ofRows
private theorem box18909_13_gram210_left_eq : splitChild? row18909Orientation.signs box18909_13_gram210_run0 0 0 3 9 (-95661427252296) false = box18909_13_gram210_left := by decide +kernel

private def box18909_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram210_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18909_13_gram210_right : Option (Grid 12) := box18909_13_gram210_rightRows.map Grid.ofRows
private theorem box18909_13_gram210_right_eq : splitChild? row18909Orientation.signs box18909_13_gram210_run0 0 0 3 9 (-95661427252296) true = box18909_13_gram210_right := by decide +kernel

private def box18909_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram210_left.bind (run row18909Orientation.signs 6 0x21535341a397639743919031))).map Grid.toRows)
private def box18909_13_gram211_run0 : Option (Grid 12) := box18909_13_gram211_run0Rows.map Grid.ofRows
private theorem box18909_13_gram211_run0_eq : (box18909_13_gram210_left.bind (run row18909Orientation.signs 6 0x21535341a397639743919031)) = box18909_13_gram211_run0 := by decide +kernel

private theorem box18909_13_gram211_run : box18909_13_gram210_left.bind (run row18909Orientation.signs 6 0x21535341a397639743919031) = box18909_13_gram211_run0 :=
  box18909_13_gram211_run0_eq

private def box18909_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram211_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram211_left : Option (Grid 12) := box18909_13_gram211_leftRows.map Grid.ofRows
private theorem box18909_13_gram211_left_eq : splitChild? row18909Orientation.signs box18909_13_gram211_run0 0 0 5 9 (85414504669205) false = box18909_13_gram211_left := by decide +kernel

private def box18909_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram211_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram211_right : Option (Grid 12) := box18909_13_gram211_rightRows.map Grid.ofRows
private theorem box18909_13_gram211_right_eq : splitChild? row18909Orientation.signs box18909_13_gram211_run0 0 0 5 9 (85414504669205) true = box18909_13_gram211_right := by decide +kernel

private def box18909_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram211_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561959165619464539253653263912130321021966395619561946453925365326391639561946453615265326390549153919051))).map Grid.toRows)
private def box18909_13_gram212_run0 : Option (Grid 12) := box18909_13_gram212_run0Rows.map Grid.ofRows
private theorem box18909_13_gram212_run0_eq : (box18909_13_gram211_left.bind (run row18909Orientation.signs 32 0x653265916321213032102196639561959165619464539253653263912130321021966395619561946453925365326391639561946453615265326390549153919051)) = box18909_13_gram212_run0 := by decide +kernel

private def box18909_13_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram212_run0.bind (run row18909Orientation.signs 1 0x6532))).map Grid.toRows)
private def box18909_13_gram212_run32 : Option (Grid 12) := box18909_13_gram212_run32Rows.map Grid.ofRows
private theorem box18909_13_gram212_run32_eq : (box18909_13_gram212_run0.bind (run row18909Orientation.signs 1 0x6532)) = box18909_13_gram212_run32 := by decide +kernel

private theorem box18909_13_gram212_run : box18909_13_gram211_left.bind (run row18909Orientation.signs 33 0x653265916321213032102196639561959165619464539253653263912130321021966395619561946453925365326391639561946453615265326390549153919051) = box18909_13_gram212_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x653265916321213032102196639561959165619464539253653263912130321021966395619561946453925365326391639561946453615265326390549153919051 box18909_13_gram212_run0_eq (box18909_13_gram212_run32_eq)

def box18909_13_gram212 : Tree 12 := .close 33 0x653265916321213032102196639561959165619464539253653263912130321021966395619561946453925365326391639561946453615265326390549153919051
private theorem box18909_13_gram212_checked : box18909_13_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram211_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram212_run (by decide +kernel)

private def box18909_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram211_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a195a971a195a971a195615260526532a97150216390213032106395a195a97575932153605275919051502121303210))).map Grid.toRows)
private def box18909_13_gram213_run0 : Option (Grid 12) := box18909_13_gram213_run0Rows.map Grid.ofRows
private theorem box18909_13_gram213_run0_eq : (box18909_13_gram211_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a195a971a195a971a195615260526532a97150216390213032106395a195a97575932153605275919051502121303210)) = box18909_13_gram213_run0 := by decide +kernel

private theorem box18909_13_gram213_run : box18909_13_gram211_right.bind (run row18909Orientation.signs 30 0xa195a971a195a971a195a971a195a971a195a971a195615260526532a97150216390213032106395a195a97575932153605275919051502121303210) = box18909_13_gram213_run0 :=
  box18909_13_gram213_run0_eq

private def box18909_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram213_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram213_left : Option (Grid 12) := box18909_13_gram213_leftRows.map Grid.ofRows
private theorem box18909_13_gram213_left_eq : splitChild? row18909Orientation.signs box18909_13_gram213_run0 0 0 1 9 (71126324172602) false = box18909_13_gram213_left := by decide +kernel

private def box18909_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram213_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram213_right : Option (Grid 12) := box18909_13_gram213_rightRows.map Grid.ofRows
private theorem box18909_13_gram213_right_eq : splitChild? row18909Orientation.signs box18909_13_gram213_run0 0 0 1 9 (71126324172602) true = box18909_13_gram213_right := by decide +kernel

private def box18909_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram213_left.bind (run row18909Orientation.signs 32 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391a971a2519251213032106395a195619421536152653264a1a691a491a971a45153416390213032106395a1956194719364532153549153914391a97190519031))).map Grid.toRows)
private def box18909_13_gram214_run0 : Option (Grid 12) := box18909_13_gram214_run0Rows.map Grid.ofRows
private theorem box18909_13_gram214_run0_eq : (box18909_13_gram213_left.bind (run row18909Orientation.signs 32 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391a971a2519251213032106395a195619421536152653264a1a691a491a971a45153416390213032106395a1956194719364532153549153914391a97190519031)) = box18909_13_gram214_run0 := by decide +kernel

private def box18909_13_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram214_run0.bind (run row18909Orientation.signs 32 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391))).map Grid.toRows)
private def box18909_13_gram214_run32 : Option (Grid 12) := box18909_13_gram214_run32Rows.map Grid.ofRows
private theorem box18909_13_gram214_run32_eq : (box18909_13_gram214_run0.bind (run row18909Orientation.signs 32 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391)) = box18909_13_gram214_run32 := by decide +kernel

private def box18909_13_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram214_run32.bind (run row18909Orientation.signs 11 0x60536392536250626052653260a165919261a0315031))).map Grid.toRows)
private def box18909_13_gram214_run64 : Option (Grid 12) := box18909_13_gram214_run64Rows.map Grid.ofRows
private theorem box18909_13_gram214_run64_eq : (box18909_13_gram214_run32.bind (run row18909Orientation.signs 11 0x60536392536250626052653260a165919261a0315031)) = box18909_13_gram214_run64 := by decide +kernel

private theorem box18909_13_gram214_run : box18909_13_gram213_left.bind (run row18909Orientation.signs 75 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391a971a2519251213032106395a195619421536152653264a1a691a491a971a45153416390213032106395a1956194719364532153549153914391a97190519031) = box18909_13_gram214_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391a971a2519251213032106395a195619421536152653264a1a691a491a971a45153416390213032106395a1956194719364532153549153914391a97190519031 box18909_13_gram214_run0_eq (run_from_eq row18909Orientation.signs 32 11 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391 box18909_13_gram214_run32_eq (box18909_13_gram214_run64_eq))

def box18909_13_gram214 : Tree 12 := .close 75 0x60536392536250626052653260a165919261a0315031a6216321213032105397219692a56395a19561956194a052653275a16391a291a9719261645121303210219692a56395a19561956194653264a1a691a4916391a971a2519251213032106395a195619421536152653264a1a691a491a971a45153416390213032106395a1956194719364532153549153914391a97190519031
private theorem box18909_13_gram214_checked : box18909_13_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram214_run (by decide +kernel)

private def box18909_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram213_right.bind (run row18909Orientation.signs 26 0x60535362506260526532659163916051639061956194645360526532639150316390321061946453215354915391439190519031))).map Grid.toRows)
private def box18909_13_gram215_run0 : Option (Grid 12) := box18909_13_gram215_run0Rows.map Grid.ofRows
private theorem box18909_13_gram215_run0_eq : (box18909_13_gram213_right.bind (run row18909Orientation.signs 26 0x60535362506260526532659163916051639061956194645360526532639150316390321061946453215354915391439190519031)) = box18909_13_gram215_run0 := by decide +kernel

private theorem box18909_13_gram215_run : box18909_13_gram213_right.bind (run row18909Orientation.signs 26 0x60535362506260526532659163916051639061956194645360526532639150316390321061946453215354915391439190519031) = box18909_13_gram215_run0 :=
  box18909_13_gram215_run0_eq

def box18909_13_gram215 : Tree 12 := .close 26 0x60535362506260526532659163916051639061956194645360526532639150316390321061946453215354915391439190519031
private theorem box18909_13_gram215_checked : box18909_13_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram215_run (by decide +kernel)

def box18909_13_gram213 : Tree 12 := .split 30 0xa195a971a195a971a195a971a195a971a195a971a195615260526532a97150216390213032106395a195a97575932153605275919051502121303210 1 9 (71126324172602) box18909_13_gram214 box18909_13_gram215
private theorem box18909_13_gram213_checked : box18909_13_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram211_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram213_run box18909_13_gram213_left_eq box18909_13_gram213_right_eq box18909_13_gram214_checked box18909_13_gram215_checked

def box18909_13_gram211 : Tree 12 := .split 6 0x21535341a397639743919031 5 9 (85414504669205) box18909_13_gram212 box18909_13_gram213
private theorem box18909_13_gram211_checked : box18909_13_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram210_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram211_run box18909_13_gram211_left_eq box18909_13_gram211_right_eq box18909_13_gram212_checked box18909_13_gram213_checked

private def box18909_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram210_right.bind (run row18909Orientation.signs 3 0x659371936390))).map Grid.toRows)
private def box18909_13_gram216_run0 : Option (Grid 12) := box18909_13_gram216_run0Rows.map Grid.ofRows
private theorem box18909_13_gram216_run0_eq : (box18909_13_gram210_right.bind (run row18909Orientation.signs 3 0x659371936390)) = box18909_13_gram216_run0 := by decide +kernel

private theorem box18909_13_gram216_run : box18909_13_gram210_right.bind (run row18909Orientation.signs 3 0x659371936390) = box18909_13_gram216_run0 :=
  box18909_13_gram216_run0_eq

private def box18909_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram216_run0 0 0 5 9 (85414504669205) false).map Grid.toRows)
private def box18909_13_gram216_left : Option (Grid 12) := box18909_13_gram216_leftRows.map Grid.ofRows
private theorem box18909_13_gram216_left_eq : splitChild? row18909Orientation.signs box18909_13_gram216_run0 0 0 5 9 (85414504669205) false = box18909_13_gram216_left := by decide +kernel

private def box18909_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram216_run0 0 0 5 9 (85414504669205) true).map Grid.toRows)
private def box18909_13_gram216_right : Option (Grid 12) := box18909_13_gram216_rightRows.map Grid.ofRows
private theorem box18909_13_gram216_right_eq : splitChild? row18909Orientation.signs box18909_13_gram216_run0 0 0 5 9 (85414504669205) true = box18909_13_gram216_right := by decide +kernel

private def box18909_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram216_left.bind (run row18909Orientation.signs 6 0x653243516390639554919051))).map Grid.toRows)
private def box18909_13_gram217_run0 : Option (Grid 12) := box18909_13_gram217_run0Rows.map Grid.ofRows
private theorem box18909_13_gram217_run0_eq : (box18909_13_gram216_left.bind (run row18909Orientation.signs 6 0x653243516390639554919051)) = box18909_13_gram217_run0 := by decide +kernel

private theorem box18909_13_gram217_run : box18909_13_gram216_left.bind (run row18909Orientation.signs 6 0x653243516390639554919051) = box18909_13_gram217_run0 :=
  box18909_13_gram217_run0_eq

private def box18909_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram217_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram217_left : Option (Grid 12) := box18909_13_gram217_leftRows.map Grid.ofRows
private theorem box18909_13_gram217_left_eq : splitChild? row18909Orientation.signs box18909_13_gram217_run0 0 0 1 9 (71126324172602) false = box18909_13_gram217_left := by decide +kernel

private def box18909_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram217_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram217_right : Option (Grid 12) := box18909_13_gram217_rightRows.map Grid.ofRows
private theorem box18909_13_gram217_right_eq : splitChild? row18909Orientation.signs box18909_13_gram217_run0 0 0 1 9 (71126324172602) true = box18909_13_gram217_right := by decide +kernel

private def box18909_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram217_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253653263912130321021966395619561946453925361526532639161946453653253416390549143919031))).map Grid.toRows)
private def box18909_13_gram218_run0 : Option (Grid 12) := box18909_13_gram218_run0Rows.map Grid.ofRows
private theorem box18909_13_gram218_run0_eq : (box18909_13_gram217_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253653263912130321021966395619561946453925361526532639161946453653253416390549143919031)) = box18909_13_gram218_run0 := by decide +kernel

private theorem box18909_13_gram218_run : box18909_13_gram217_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253653263912130321021966395619561946453925361526532639161946453653253416390549143919031) = box18909_13_gram218_run0 :=
  box18909_13_gram218_run0_eq

def box18909_13_gram218 : Tree 12 := .close 30 0x926192512130321021966195619464539253653263912130321021966395619561946453925361526532639161946453653253416390549143919031
private theorem box18909_13_gram218_checked : box18909_13_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram217_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram218_run (by decide +kernel)

private def box18909_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram217_right.bind (run row18909Orientation.signs 20 0x92612130321021966195619464539253615265326391639032106194645321535491539143919051))).map Grid.toRows)
private def box18909_13_gram219_run0 : Option (Grid 12) := box18909_13_gram219_run0Rows.map Grid.ofRows
private theorem box18909_13_gram219_run0_eq : (box18909_13_gram217_right.bind (run row18909Orientation.signs 20 0x92612130321021966195619464539253615265326391639032106194645321535491539143919051)) = box18909_13_gram219_run0 := by decide +kernel

private theorem box18909_13_gram219_run : box18909_13_gram217_right.bind (run row18909Orientation.signs 20 0x92612130321021966195619464539253615265326391639032106194645321535491539143919051) = box18909_13_gram219_run0 :=
  box18909_13_gram219_run0_eq

def box18909_13_gram219 : Tree 12 := .close 20 0x92612130321021966195619464539253615265326391639032106194645321535491539143919051
private theorem box18909_13_gram219_checked : box18909_13_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram217_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram219_run (by decide +kernel)

def box18909_13_gram217 : Tree 12 := .split 6 0x653243516390639554919051 1 9 (71126324172602) box18909_13_gram218 box18909_13_gram219
private theorem box18909_13_gram217_checked : box18909_13_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram217_run box18909_13_gram217_left_eq box18909_13_gram217_right_eq box18909_13_gram218_checked box18909_13_gram219_checked

private def box18909_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram216_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051))).map Grid.toRows)
private def box18909_13_gram220_run0 : Option (Grid 12) := box18909_13_gram220_run0Rows.map Grid.ofRows
private theorem box18909_13_gram220_run0_eq : (box18909_13_gram216_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051)) = box18909_13_gram220_run0 := by decide +kernel

private theorem box18909_13_gram220_run : box18909_13_gram216_right.bind (run row18909Orientation.signs 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051) = box18909_13_gram220_run0 :=
  box18909_13_gram220_run0_eq

private def box18909_13_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram220_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram220_left : Option (Grid 12) := box18909_13_gram220_leftRows.map Grid.ofRows
private theorem box18909_13_gram220_left_eq : splitChild? row18909Orientation.signs box18909_13_gram220_run0 0 0 1 9 (71126324172602) false = box18909_13_gram220_left := by decide +kernel

private def box18909_13_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram220_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram220_right : Option (Grid 12) := box18909_13_gram220_rightRows.map Grid.ofRows
private theorem box18909_13_gram220_right_eq : splitChild? row18909Orientation.signs box18909_13_gram220_run0 0 0 1 9 (71126324172602) true = box18909_13_gram220_right := by decide +kernel

private def box18909_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram220_left.bind (run row18909Orientation.signs 32 0x615265326591632121303210219692a5639561956194653264a16391a29121303210219692a561946152653264a1a691a4916391a971a251a19561946152653264a1a691a491a971a4516390213032106497a195619571932153769174915391a9719031))).map Grid.toRows)
private def box18909_13_gram221_run0 : Option (Grid 12) := box18909_13_gram221_run0Rows.map Grid.ofRows
private theorem box18909_13_gram221_run0_eq : (box18909_13_gram220_left.bind (run row18909Orientation.signs 32 0x615265326591632121303210219692a5639561956194653264a16391a29121303210219692a561946152653264a1a691a4916391a971a251a19561946152653264a1a691a491a971a4516390213032106497a195619571932153769174915391a9719031)) = box18909_13_gram221_run0 := by decide +kernel

private def box18909_13_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram221_run0.bind (run row18909Orientation.signs 18 0x615265326591632121303210219692a5639561956194653264a16391a291213032102196))).map Grid.toRows)
private def box18909_13_gram221_run32 : Option (Grid 12) := box18909_13_gram221_run32Rows.map Grid.ofRows
private theorem box18909_13_gram221_run32_eq : (box18909_13_gram221_run0.bind (run row18909Orientation.signs 18 0x615265326591632121303210219692a5639561956194653264a16391a291213032102196)) = box18909_13_gram221_run32 := by decide +kernel

private theorem box18909_13_gram221_run : box18909_13_gram220_left.bind (run row18909Orientation.signs 50 0x615265326591632121303210219692a5639561956194653264a16391a29121303210219692a561946152653264a1a691a4916391a971a251a19561946152653264a1a691a491a971a4516390213032106497a195619571932153769174915391a9719031) = box18909_13_gram221_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x615265326591632121303210219692a5639561956194653264a16391a29121303210219692a561946152653264a1a691a4916391a971a251a19561946152653264a1a691a491a971a4516390213032106497a195619571932153769174915391a9719031 box18909_13_gram221_run0_eq (box18909_13_gram221_run32_eq)

def box18909_13_gram221 : Tree 12 := .close 50 0x615265326591632121303210219692a5639561956194653264a16391a29121303210219692a561946152653264a1a691a4916391a971a251a19561946152653264a1a691a491a971a4516390213032106497a195619571932153769174915391a9719031
private theorem box18909_13_gram221_checked : box18909_13_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram220_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram221_run (by decide +kernel)

private def box18909_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram220_right.bind (run row18909Orientation.signs 32 0x6321213063103210219663956195619492536052653265916391926164516031502121303210219663956195619465326391647132106194645392532153615265327691749163915341639021303210619471936453215354915391439190519031))).map Grid.toRows)
private def box18909_13_gram222_run0 : Option (Grid 12) := box18909_13_gram222_run0Rows.map Grid.ofRows
private theorem box18909_13_gram222_run0_eq : (box18909_13_gram220_right.bind (run row18909Orientation.signs 32 0x6321213063103210219663956195619492536052653265916391926164516031502121303210219663956195619465326391647132106194645392532153615265327691749163915341639021303210619471936453215354915391439190519031)) = box18909_13_gram222_run0 := by decide +kernel

private def box18909_13_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram222_run0.bind (run row18909Orientation.signs 17 0x63212130631032102196639561956194925360526532659163919261645160315021))).map Grid.toRows)
private def box18909_13_gram222_run32 : Option (Grid 12) := box18909_13_gram222_run32Rows.map Grid.ofRows
private theorem box18909_13_gram222_run32_eq : (box18909_13_gram222_run0.bind (run row18909Orientation.signs 17 0x63212130631032102196639561956194925360526532659163919261645160315021)) = box18909_13_gram222_run32 := by decide +kernel

private theorem box18909_13_gram222_run : box18909_13_gram220_right.bind (run row18909Orientation.signs 49 0x6321213063103210219663956195619492536052653265916391926164516031502121303210219663956195619465326391647132106194645392532153615265327691749163915341639021303210619471936453215354915391439190519031) = box18909_13_gram222_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x6321213063103210219663956195619492536052653265916391926164516031502121303210219663956195619465326391647132106194645392532153615265327691749163915341639021303210619471936453215354915391439190519031 box18909_13_gram222_run0_eq (box18909_13_gram222_run32_eq)

def box18909_13_gram222 : Tree 12 := .close 49 0x6321213063103210219663956195619492536052653265916391926164516031502121303210219663956195619465326391647132106194645392532153615265327691749163915341639021303210619471936453215354915391439190519031
private theorem box18909_13_gram222_checked : box18909_13_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram220_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram222_run (by decide +kernel)

def box18909_13_gram220 : Tree 12 := .split 14 0x76a1a195a971a195a971a195619561526532a97163906395a1959051 1 9 (71126324172602) box18909_13_gram221 box18909_13_gram222
private theorem box18909_13_gram220_checked : box18909_13_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram216_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram220_run box18909_13_gram220_left_eq box18909_13_gram220_right_eq box18909_13_gram221_checked box18909_13_gram222_checked

def box18909_13_gram216 : Tree 12 := .split 3 0x659371936390 5 9 (85414504669205) box18909_13_gram217 box18909_13_gram220
private theorem box18909_13_gram216_checked : box18909_13_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram210_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram216_run box18909_13_gram216_left_eq box18909_13_gram216_right_eq box18909_13_gram217_checked box18909_13_gram220_checked

def box18909_13_gram210 : Tree 12 := .split 4 0x43515491a9719051 3 9 (-95661427252296) box18909_13_gram211 box18909_13_gram216
theorem box18909_13_gram210_checked : box18909_13_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram194_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram210_run box18909_13_gram210_left_eq box18909_13_gram210_right_eq box18909_13_gram211_checked box18909_13_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
