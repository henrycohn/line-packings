module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram207_run : box18909_11_gram179_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram179_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram179_right

private def box18909_11_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram179_right 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram207_left : Option (Grid 12) := box18909_11_gram207_leftRows.map Grid.ofRows
private theorem box18909_11_gram207_left_eq : splitChild? row18909Orientation.signs box18909_11_gram179_right 0 0 1 9 (55013483816505) false = box18909_11_gram207_left := by decide +kernel

private def box18909_11_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram179_right 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram207_right : Option (Grid 12) := box18909_11_gram207_rightRows.map Grid.ofRows
private theorem box18909_11_gram207_right_eq : splitChild? row18909Orientation.signs box18909_11_gram179_right 0 0 1 9 (55013483816505) true = box18909_11_gram207_right := by decide +kernel

private def box18909_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram207_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a951a19592519051))).map Grid.toRows)
private def box18909_11_gram208_run0 : Option (Grid 12) := box18909_11_gram208_run0Rows.map Grid.ofRows
private theorem box18909_11_gram208_run0_eq : (box18909_11_gram207_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a951a19592519051)) = box18909_11_gram208_run0 := by decide +kernel

private theorem box18909_11_gram208_run : box18909_11_gram207_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a951a19592519051) = box18909_11_gram208_run0 :=
  box18909_11_gram208_run0_eq

private def box18909_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram208_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram208_left : Option (Grid 12) := box18909_11_gram208_leftRows.map Grid.ofRows
private theorem box18909_11_gram208_left_eq : splitChild? row18909Orientation.signs box18909_11_gram208_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram208_left := by decide +kernel

private def box18909_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram208_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram208_right : Option (Grid 12) := box18909_11_gram208_rightRows.map Grid.ofRows
private theorem box18909_11_gram208_right_eq : splitChild? row18909Orientation.signs box18909_11_gram208_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram208_right := by decide +kernel

private def box18909_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram208_left.bind (run row18909Orientation.signs 9 0x5021213032a5a291a3975397759375a1a951))).map Grid.toRows)
private def box18909_11_gram209_run0 : Option (Grid 12) := box18909_11_gram209_run0Rows.map Grid.ofRows
private theorem box18909_11_gram209_run0_eq : (box18909_11_gram208_left.bind (run row18909Orientation.signs 9 0x5021213032a5a291a3975397759375a1a951)) = box18909_11_gram209_run0 := by decide +kernel

private theorem box18909_11_gram209_run : box18909_11_gram208_left.bind (run row18909Orientation.signs 9 0x5021213032a5a291a3975397759375a1a951) = box18909_11_gram209_run0 :=
  box18909_11_gram209_run0_eq

def box18909_11_gram209 : Tree 12 := .close 9 0x5021213032a5a291a3975397759375a1a951
private theorem box18909_11_gram209_checked : box18909_11_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram209_run (by decide +kernel)

private def box18909_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram208_right.bind (run row18909Orientation.signs 16 0x6194649363926192915261526532329192519231639021303210219392319031))).map Grid.toRows)
private def box18909_11_gram210_run0 : Option (Grid 12) := box18909_11_gram210_run0Rows.map Grid.ofRows
private theorem box18909_11_gram210_run0_eq : (box18909_11_gram208_right.bind (run row18909Orientation.signs 16 0x6194649363926192915261526532329192519231639021303210219392319031)) = box18909_11_gram210_run0 := by decide +kernel

private theorem box18909_11_gram210_run : box18909_11_gram208_right.bind (run row18909Orientation.signs 16 0x6194649363926192915261526532329192519231639021303210219392319031) = box18909_11_gram210_run0 :=
  box18909_11_gram210_run0_eq

def box18909_11_gram210 : Tree 12 := .close 16 0x6194649363926192915261526532329192519231639021303210219392319031
private theorem box18909_11_gram210_checked : box18909_11_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram210_run (by decide +kernel)

def box18909_11_gram208 : Tree 12 := .split 15 0xa195a971a951a195a971a951a195a971a951a195a971a951a19592519051 3 9 (-94017899261327) box18909_11_gram209 box18909_11_gram210
private theorem box18909_11_gram208_checked : box18909_11_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram207_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram208_run box18909_11_gram208_left_eq box18909_11_gram208_right_eq box18909_11_gram209_checked box18909_11_gram210_checked

private def box18909_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram207_right.bind (run row18909Orientation.signs 4 0xa195a971a1959051))).map Grid.toRows)
private def box18909_11_gram211_run0 : Option (Grid 12) := box18909_11_gram211_run0Rows.map Grid.ofRows
private theorem box18909_11_gram211_run0_eq : (box18909_11_gram207_right.bind (run row18909Orientation.signs 4 0xa195a971a1959051)) = box18909_11_gram211_run0 := by decide +kernel

private theorem box18909_11_gram211_run : box18909_11_gram207_right.bind (run row18909Orientation.signs 4 0xa195a971a1959051) = box18909_11_gram211_run0 :=
  box18909_11_gram211_run0_eq

private def box18909_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram211_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram211_left : Option (Grid 12) := box18909_11_gram211_leftRows.map Grid.ofRows
private theorem box18909_11_gram211_left_eq : splitChild? row18909Orientation.signs box18909_11_gram211_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram211_left := by decide +kernel

private def box18909_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram211_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram211_right : Option (Grid 12) := box18909_11_gram211_rightRows.map Grid.ofRows
private theorem box18909_11_gram211_right_eq : splitChild? row18909Orientation.signs box18909_11_gram211_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram211_right := by decide +kernel

private def box18909_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram211_left.bind (run row18909Orientation.signs 10 0xa19575a1a971a195a971a195a971a1954391a971))).map Grid.toRows)
private def box18909_11_gram212_run0 : Option (Grid 12) := box18909_11_gram212_run0Rows.map Grid.ofRows
private theorem box18909_11_gram212_run0_eq : (box18909_11_gram211_left.bind (run row18909Orientation.signs 10 0xa19575a1a971a195a971a195a971a1954391a971)) = box18909_11_gram212_run0 := by decide +kernel

private theorem box18909_11_gram212_run : box18909_11_gram211_left.bind (run row18909Orientation.signs 10 0xa19575a1a971a195a971a195a971a1954391a971) = box18909_11_gram212_run0 :=
  box18909_11_gram212_run0_eq

private def box18909_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram212_run0 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram212_left : Option (Grid 12) := box18909_11_gram212_leftRows.map Grid.ofRows
private theorem box18909_11_gram212_left_eq : splitChild? row18909Orientation.signs box18909_11_gram212_run0 0 0 5 9 (115692189374333) false = box18909_11_gram212_left := by decide +kernel

private def box18909_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram212_run0 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram212_right : Option (Grid 12) := box18909_11_gram212_rightRows.map Grid.ofRows
private theorem box18909_11_gram212_right_eq : splitChild? row18909Orientation.signs box18909_11_gram212_run0 0 0 5 9 (115692189374333) true = box18909_11_gram212_right := by decide +kernel

private def box18909_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram212_left.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a19561946453215361526052653275a1a971a9519051503163902130321053976395a19521536052653275a1a971a9519051503163905397a19575a1a971a9516395a195659354919051))).map Grid.toRows)
private def box18909_11_gram213_run0 : Option (Grid 12) := box18909_11_gram213_run0Rows.map Grid.ofRows
private theorem box18909_11_gram213_run0_eq : (box18909_11_gram212_left.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a19561946453215361526052653275a1a971a9519051503163902130321053976395a19521536052653275a1a971a9519051503163905397a19575a1a971a9516395a195659354919051)) = box18909_11_gram213_run0 := by decide +kernel

private def box18909_11_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram213_run0.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a1956194645321536152))).map Grid.toRows)
private def box18909_11_gram213_run32 : Option (Grid 12) := box18909_11_gram213_run32Rows.map Grid.ofRows
private theorem box18909_11_gram213_run32_eq : (box18909_11_gram213_run0.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a1956194645321536152)) = box18909_11_gram213_run32 := by decide +kernel

private def box18909_11_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram213_run32.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a163902130))).map Grid.toRows)
private def box18909_11_gram213_run64 : Option (Grid 12) := box18909_11_gram213_run64Rows.map Grid.ofRows
private theorem box18909_11_gram213_run64_eq : (box18909_11_gram213_run32.bind (run row18909Orientation.signs 32 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a163902130)) = box18909_11_gram213_run64 := by decide +kernel

private def box18909_11_gram213_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram213_run64.bind (run row18909Orientation.signs 23 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a1905160516390))).map Grid.toRows)
private def box18909_11_gram213_run96 : Option (Grid 12) := box18909_11_gram213_run96Rows.map Grid.ofRows
private theorem box18909_11_gram213_run96_eq : (box18909_11_gram213_run64.bind (run row18909Orientation.signs 23 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a1905160516390)) = box18909_11_gram213_run96 := by decide +kernel

private theorem box18909_11_gram213_run : box18909_11_gram212_left.bind (run row18909Orientation.signs 119 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a19561946453215361526052653275a1a971a9519051503163902130321053976395a19521536052653275a1a971a9519051503163905397a19575a1a971a9516395a195659354919051) = box18909_11_gram213_run96 :=
  run_from_eq row18909Orientation.signs 32 87 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a19561946453215361526052653275a1a971a9519051503163902130321053976395a19521536052653275a1a971a9519051503163905397a19575a1a971a9516395a195659354919051 box18909_11_gram213_run0_eq (run_from_eq row18909Orientation.signs 32 55 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a1956194645321536152 box18909_11_gram213_run32_eq (run_from_eq row18909Orientation.signs 32 23 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a163902130 box18909_11_gram213_run64_eq (box18909_11_gram213_run96_eq)))

private def box18909_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram213_run96 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram213_left : Option (Grid 12) := box18909_11_gram213_leftRows.map Grid.ofRows
private theorem box18909_11_gram213_left_eq : splitChild? row18909Orientation.signs box18909_11_gram213_run96 0 0 1 9 (69772240522209) false = box18909_11_gram213_left := by decide +kernel

private def box18909_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram213_run96 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram213_right : Option (Grid 12) := box18909_11_gram213_rightRows.map Grid.ofRows
private theorem box18909_11_gram213_right_eq : splitChild? row18909Orientation.signs box18909_11_gram213_run96 0 0 1 9 (69772240522209) true = box18909_11_gram213_right := by decide +kernel

private def box18909_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram213_left.bind (run row18909Orientation.signs 29 0x10a3a06260a1a691a971a951a0316170a397a395a195619471937093a0526052653276916391a291a9719261a951905160519031639021303210))).map Grid.toRows)
private def box18909_11_gram214_run0 : Option (Grid 12) := box18909_11_gram214_run0Rows.map Grid.ofRows
private theorem box18909_11_gram214_run0_eq : (box18909_11_gram213_left.bind (run row18909Orientation.signs 29 0x10a3a06260a1a691a971a951a0316170a397a395a195619471937093a0526052653276916391a291a9719261a951905160519031639021303210)) = box18909_11_gram214_run0 := by decide +kernel

private theorem box18909_11_gram214_run : box18909_11_gram213_left.bind (run row18909Orientation.signs 29 0x10a3a06260a1a691a971a951a0316170a397a395a195619471937093a0526052653276916391a291a9719261a951905160519031639021303210) = box18909_11_gram214_run0 :=
  box18909_11_gram214_run0_eq

def box18909_11_gram214 : Tree 12 := .close 29 0x10a3a06260a1a691a971a951a0316170a397a395a195619471937093a0526052653276916391a291a9719261a951905160519031639021303210
private theorem box18909_11_gram214_checked : box18909_11_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram213_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram214_run (by decide +kernel)

private def box18909_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram213_right.bind (run row18909Orientation.signs 7 0x5062659160516195619465326391))).map Grid.toRows)
private def box18909_11_gram215_run0 : Option (Grid 12) := box18909_11_gram215_run0Rows.map Grid.ofRows
private theorem box18909_11_gram215_run0_eq : (box18909_11_gram213_right.bind (run row18909Orientation.signs 7 0x5062659160516195619465326391)) = box18909_11_gram215_run0 := by decide +kernel

private theorem box18909_11_gram215_run : box18909_11_gram213_right.bind (run row18909Orientation.signs 7 0x5062659160516195619465326391) = box18909_11_gram215_run0 :=
  box18909_11_gram215_run0_eq

def box18909_11_gram215 : Tree 12 := .close 7 0x5062659160516195619465326391
private theorem box18909_11_gram215_checked : box18909_11_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram213_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram215_run (by decide +kernel)

def box18909_11_gram213 : Tree 12 := .split 119 0xa19521535062615260526532a971a9519051605150316390213032105397215350626152653275a190516051639021303210a19521535062615260526532a971a9519051605163905062615260526532905160515031639021303210539792a5215361526052653275a1639021303210a195215360526391a971a951905160515031213032105397a195619421536152653275a16391a971a95164516390213032105397a19561946453215361526052653275a1a971a9519051503163902130321053976395a19521536052653275a1a971a9519051503163905397a19575a1a971a9516395a195659354919051 1 9 (69772240522209) box18909_11_gram214 box18909_11_gram215
private theorem box18909_11_gram213_checked : box18909_11_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram212_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram213_run box18909_11_gram213_left_eq box18909_11_gram213_right_eq box18909_11_gram214_checked box18909_11_gram215_checked

private def box18909_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram212_right.bind (run row18909Orientation.signs 20 0xa253a352a29192513251532121303210a39732a5a293a95392532153a951a3975397a1957593a951))).map Grid.toRows)
private def box18909_11_gram216_run0 : Option (Grid 12) := box18909_11_gram216_run0Rows.map Grid.ofRows
private theorem box18909_11_gram216_run0_eq : (box18909_11_gram212_right.bind (run row18909Orientation.signs 20 0xa253a352a29192513251532121303210a39732a5a293a95392532153a951a3975397a1957593a951)) = box18909_11_gram216_run0 := by decide +kernel

private theorem box18909_11_gram216_run : box18909_11_gram212_right.bind (run row18909Orientation.signs 20 0xa253a352a29192513251532121303210a39732a5a293a95392532153a951a3975397a1957593a951) = box18909_11_gram216_run0 :=
  box18909_11_gram216_run0_eq

def box18909_11_gram216 : Tree 12 := .close 20 0xa253a352a29192513251532121303210a39732a5a293a95392532153a951a3975397a1957593a951
private theorem box18909_11_gram216_checked : box18909_11_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram212_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram216_run (by decide +kernel)

def box18909_11_gram212 : Tree 12 := .split 10 0xa19575a1a971a195a971a195a971a1954391a971 5 9 (115692189374333) box18909_11_gram213 box18909_11_gram216
private theorem box18909_11_gram212_checked : box18909_11_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram211_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram212_run box18909_11_gram212_left_eq box18909_11_gram212_right_eq box18909_11_gram213_checked box18909_11_gram216_checked

private def box18909_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram211_right.bind (run row18909Orientation.signs 3 0x659371939031))).map Grid.toRows)
private def box18909_11_gram217_run0 : Option (Grid 12) := box18909_11_gram217_run0Rows.map Grid.ofRows
private theorem box18909_11_gram217_run0_eq : (box18909_11_gram211_right.bind (run row18909Orientation.signs 3 0x659371939031)) = box18909_11_gram217_run0 := by decide +kernel

private theorem box18909_11_gram217_run : box18909_11_gram211_right.bind (run row18909Orientation.signs 3 0x659371939031) = box18909_11_gram217_run0 :=
  box18909_11_gram217_run0_eq

private def box18909_11_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram217_run0 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram217_left : Option (Grid 12) := box18909_11_gram217_leftRows.map Grid.ofRows
private theorem box18909_11_gram217_left_eq : splitChild? row18909Orientation.signs box18909_11_gram217_run0 0 0 5 9 (115692189374333) false = box18909_11_gram217_left := by decide +kernel

private def box18909_11_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram217_run0 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram217_right : Option (Grid 12) := box18909_11_gram217_rightRows.map Grid.ofRows
private theorem box18909_11_gram217_right_eq : splitChild? row18909Orientation.signs box18909_11_gram217_run0 0 0 5 9 (115692189374333) true = box18909_11_gram217_right := by decide +kernel

private def box18909_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram217_left.bind (run row18909Orientation.signs 15 0xa19576a1a9716152653275a16390a4956395a195619575935491a9719051))).map Grid.toRows)
private def box18909_11_gram218_run0 : Option (Grid 12) := box18909_11_gram218_run0Rows.map Grid.ofRows
private theorem box18909_11_gram218_run0_eq : (box18909_11_gram217_left.bind (run row18909Orientation.signs 15 0xa19576a1a9716152653275a16390a4956395a195619575935491a9719051)) = box18909_11_gram218_run0 := by decide +kernel

private theorem box18909_11_gram218_run : box18909_11_gram217_left.bind (run row18909Orientation.signs 15 0xa19576a1a9716152653275a16390a4956395a195619575935491a9719051) = box18909_11_gram218_run0 :=
  box18909_11_gram218_run0_eq

private def box18909_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram218_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram218_left : Option (Grid 12) := box18909_11_gram218_leftRows.map Grid.ofRows
private theorem box18909_11_gram218_left_eq : splitChild? row18909Orientation.signs box18909_11_gram218_run0 0 0 1 9 (69772240522209) false = box18909_11_gram218_left := by decide +kernel

private def box18909_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram218_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram218_right : Option (Grid 12) := box18909_11_gram218_rightRows.map Grid.ofRows
private theorem box18909_11_gram218_right_eq : splitChild? row18909Orientation.signs box18909_11_gram218_run0 0 0 1 9 (69772240522209) true = box18909_11_gram218_right := by decide +kernel

private def box18909_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram218_left.bind (run row18909Orientation.signs 32 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390213032104296219692a5a195619461526052653264a1a49163914391a291a9715021213032104395a195619471939253215364a1a691a49154915391a971a951))).map Grid.toRows)
private def box18909_11_gram219_run0 : Option (Grid 12) := box18909_11_gram219_run0Rows.map Grid.ofRows
private theorem box18909_11_gram219_run0_eq : (box18909_11_gram218_left.bind (run row18909Orientation.signs 32 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390213032104296219692a5a195619461526052653264a1a49163914391a291a9715021213032104395a195619471939253215364a1a691a49154915391a971a951)) = box18909_11_gram219_run0 := by decide +kernel

private def box18909_11_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram219_run0.bind (run row18909Orientation.signs 16 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390))).map Grid.toRows)
private def box18909_11_gram219_run32 : Option (Grid 12) := box18909_11_gram219_run32Rows.map Grid.ofRows
private theorem box18909_11_gram219_run32_eq : (box18909_11_gram219_run0.bind (run row18909Orientation.signs 16 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390)) = box18909_11_gram219_run32 := by decide +kernel

private theorem box18909_11_gram219_run : box18909_11_gram218_left.bind (run row18909Orientation.signs 48 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390213032104296219692a5a195619461526052653264a1a49163914391a291a9715021213032104395a195619471939253215364a1a691a49154915391a971a951) = box18909_11_gram219_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390213032104296219692a5a195619461526052653264a1a49163914391a291a9715021213032104395a195619471939253215364a1a691a49154915391a971a951 box18909_11_gram219_run0_eq (box18909_11_gram219_run32_eq)

def box18909_11_gram219 : Tree 12 := .close 48 0x85b6b5a68653854363926532a6916391a971926185415341a621632143216390213032104296219692a5a195619461526052653264a1a49163914391a291a9715021213032104395a195619471939253215364a1a691a49154915391a971a951
private theorem box18909_11_gram219_checked : box18909_11_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram218_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram219_run (by decide +kernel)

private def box18909_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram218_right.bind (run row18909Orientation.signs 32 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691a4916391a291a97121303210219692a5a19561946152653264a1a691a4914391a971a4514351a2516390a19564756194719364537691749154914391a9719031))).map Grid.toRows)
private def box18909_11_gram220_run0 : Option (Grid 12) := box18909_11_gram220_run0Rows.map Grid.ofRows
private theorem box18909_11_gram220_run0_eq : (box18909_11_gram218_right.bind (run row18909Orientation.signs 32 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691a4916391a291a97121303210219692a5a19561946152653264a1a691a4914391a971a4514351a2516390a19564756194719364537691749154914391a9719031)) = box18909_11_gram220_run0 := by decide +kernel

private def box18909_11_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram220_run0.bind (run row18909Orientation.signs 25 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691))).map Grid.toRows)
private def box18909_11_gram220_run32 : Option (Grid 12) := box18909_11_gram220_run32Rows.map Grid.ofRows
private theorem box18909_11_gram220_run32_eq : (box18909_11_gram220_run0.bind (run row18909Orientation.signs 25 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691)) = box18909_11_gram220_run32 := by decide +kernel

private theorem box18909_11_gram220_run : box18909_11_gram218_right.bind (run row18909Orientation.signs 57 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691a4916391a291a97121303210219692a5a19561946152653264a1a691a4914391a971a4514351a2516390a19564756194719364537691749154914391a9719031) = box18909_11_gram220_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691a4916391a291a97121303210219692a5a19561946152653264a1a691a4914391a971a4514351a2516390a19564756194719364537691749154914391a9719031 box18909_11_gram220_run0_eq (box18909_11_gram220_run32_eq)

def box18909_11_gram220 : Tree 12 := .close 57 0x3120219692a56194926363929162615265326391a97192616431632121303210219692a56395a19561946152653264a1a691a4916391a291a97121303210219692a5a19561946152653264a1a691a4914391a971a4514351a2516390a19564756194719364537691749154914391a9719031
private theorem box18909_11_gram220_checked : box18909_11_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram218_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram220_run (by decide +kernel)

def box18909_11_gram218 : Tree 12 := .split 15 0xa19576a1a9716152653275a16390a4956395a195619575935491a9719051 1 9 (69772240522209) box18909_11_gram219 box18909_11_gram220
private theorem box18909_11_gram218_checked : box18909_11_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram217_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram218_run box18909_11_gram218_left_eq box18909_11_gram218_right_eq box18909_11_gram219_checked box18909_11_gram220_checked

private def box18909_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram217_right.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951a03150312130a397539792a5a395a1956152a052653275a1a291a971a951639032106395a1952195a971a951a45192519051a495a195619575935491a971a951))).map Grid.toRows)
private def box18909_11_gram221_run0 : Option (Grid 12) := box18909_11_gram221_run0Rows.map Grid.ofRows
private theorem box18909_11_gram221_run0_eq : (box18909_11_gram217_right.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951a03150312130a397539792a5a395a1956152a052653275a1a291a971a951639032106395a1952195a971a951a45192519051a495a195619575935491a971a951)) = box18909_11_gram221_run0 := by decide +kernel

private def box18909_11_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram221_run0.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951))).map Grid.toRows)
private def box18909_11_gram221_run32 : Option (Grid 12) := box18909_11_gram221_run32Rows.map Grid.ofRows
private theorem box18909_11_gram221_run32_eq : (box18909_11_gram221_run0.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951)) = box18909_11_gram221_run32 := by decide +kernel

private def box18909_11_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram221_run32.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951))).map Grid.toRows)
private def box18909_11_gram221_run64 : Option (Grid 12) := box18909_11_gram221_run64Rows.map Grid.ofRows
private theorem box18909_11_gram221_run64_eq : (box18909_11_gram221_run32.bind (run row18909Orientation.signs 32 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951)) = box18909_11_gram221_run64 := by decide +kernel

private def box18909_11_gram221_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram221_run64.bind (run row18909Orientation.signs 2 0x605290a1))).map Grid.toRows)
private def box18909_11_gram221_run96 : Option (Grid 12) := box18909_11_gram221_run96Rows.map Grid.ofRows
private theorem box18909_11_gram221_run96_eq : (box18909_11_gram221_run64.bind (run row18909Orientation.signs 2 0x605290a1)) = box18909_11_gram221_run96 := by decide +kernel

private theorem box18909_11_gram221_run : box18909_11_gram217_right.bind (run row18909Orientation.signs 98 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951a03150312130a397539792a5a395a1956152a052653275a1a291a971a951639032106395a1952195a971a951a45192519051a495a195619575935491a971a951) = box18909_11_gram221_run96 :=
  run_from_eq row18909Orientation.signs 32 66 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951a03150312130a397539792a5a395a1956152a052653275a1a291a971a951639032106395a1952195a971a951a45192519051a495a195619575935491a971a951 box18909_11_gram221_run0_eq (run_from_eq row18909Orientation.signs 32 34 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951 box18909_11_gram221_run32_eq (run_from_eq row18909Orientation.signs 32 2 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951 box18909_11_gram221_run64_eq (box18909_11_gram221_run96_eq)))

private def box18909_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram221_run96 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram221_left : Option (Grid 12) := box18909_11_gram221_leftRows.map Grid.ofRows
private theorem box18909_11_gram221_left_eq : splitChild? row18909Orientation.signs box18909_11_gram221_run96 0 0 1 9 (69772240522209) false = box18909_11_gram221_left := by decide +kernel

private def box18909_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram221_run96 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram221_right : Option (Grid 12) := box18909_11_gram221_rightRows.map Grid.ofRows
private theorem box18909_11_gram221_right_eq : splitChild? row18909Orientation.signs box18909_11_gram221_run96 0 0 1 9 (69772240522209) true = box18909_11_gram221_right := by decide +kernel

private def box18909_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram221_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a951a931))).map Grid.toRows)
private def box18909_11_gram222_run0 : Option (Grid 12) := box18909_11_gram222_run0Rows.map Grid.ofRows
private theorem box18909_11_gram222_run0_eq : (box18909_11_gram221_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a951a931)) = box18909_11_gram222_run0 := by decide +kernel

private theorem box18909_11_gram222_run : box18909_11_gram221_left.bind (run row18909Orientation.signs 6 0x953153a993a7a391a951a931) = box18909_11_gram222_run0 :=
  box18909_11_gram222_run0_eq

def box18909_11_gram222 : Tree 12 := .close 6 0x953153a993a7a391a951a931
private theorem box18909_11_gram222_checked : box18909_11_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram221_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram222_run (by decide +kernel)

private def box18909_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram221_right.bind (run row18909Orientation.signs 32 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491a39163914391a291a9719261a951a4514351a0313290a840a39792a5a195619471936152a052653264a190a1a49154916391a291a95198319031639021303210))).map Grid.toRows)
private def box18909_11_gram223_run0 : Option (Grid 12) := box18909_11_gram223_run0Rows.map Grid.ofRows
private theorem box18909_11_gram223_run0_eq : (box18909_11_gram221_right.bind (run row18909Orientation.signs 32 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491a39163914391a291a9719261a951a4514351a0313290a840a39792a5a195619471936152a052653264a190a1a49154916391a291a95198319031639021303210)) = box18909_11_gram223_run0 := by decide +kernel

private def box18909_11_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram223_run0.bind (run row18909Orientation.signs 32 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491))).map Grid.toRows)
private def box18909_11_gram223_run32 : Option (Grid 12) := box18909_11_gram223_run32Rows.map Grid.ofRows
private theorem box18909_11_gram223_run32_eq : (box18909_11_gram223_run0.bind (run row18909Orientation.signs 32 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491)) = box18909_11_gram223_run32 := by decide +kernel

private def box18909_11_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram223_run32.bind (run row18909Orientation.signs 18 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261))).map Grid.toRows)
private def box18909_11_gram223_run64 : Option (Grid 12) := box18909_11_gram223_run64Rows.map Grid.ofRows
private theorem box18909_11_gram223_run64_eq : (box18909_11_gram223_run32.bind (run row18909Orientation.signs 18 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261)) = box18909_11_gram223_run64 := by decide +kernel

private theorem box18909_11_gram223_run : box18909_11_gram221_right.bind (run row18909Orientation.signs 82 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491a39163914391a291a9719261a951a4514351a0313290a840a39792a5a195619471936152a052653264a190a1a49154916391a291a95198319031639021303210) = box18909_11_gram223_run64 :=
  run_from_eq row18909Orientation.signs 32 50 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491a39163914391a291a9719261a951a4514351a0313290a840a39792a5a195619471936152a052653264a190a1a49154916391a291a95198319031639021303210 box18909_11_gram223_run0_eq (run_from_eq row18909Orientation.signs 32 18 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491 box18909_11_gram223_run32_eq (box18909_11_gram223_run64_eq))

def box18909_11_gram223 : Tree 12 := .close 82 0x80baa0b8a8b6b0a6b084b4a3b062a052605243a160a1a6918691a491a391a291a9719261a951a0514051a0315031a621a84098402130321086bab3a8a3975397219692a5a195b265b065814350626152a052653275a163a143a190a160a140a1a691a491a39163914391a291a9719261a951a4514351a0313290a840a39792a5a195619471936152a052653264a190a1a49154916391a291a95198319031639021303210
private theorem box18909_11_gram223_checked : box18909_11_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram223_run (by decide +kernel)

def box18909_11_gram221 : Tree 12 := .split 98 0x605290a160a1a691a9714051a031503121303210a397539792a5a19521956194a293a05275a1a971a951645121303210a39792a5a395a1956194a29361526532a971a951645163902130321092a5a19521956194a2936152605265325031639021303210a397539792a5a39563952195a293605275a164a190a160a1a691a491a971a951a03150312130a397539792a5a395a1956152a052653275a1a291a971a951639032106395a1952195a971a951a45192519051a495a195619575935491a971a951 1 9 (69772240522209) box18909_11_gram222 box18909_11_gram223
private theorem box18909_11_gram221_checked : box18909_11_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram217_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram221_run box18909_11_gram221_left_eq box18909_11_gram221_right_eq box18909_11_gram222_checked box18909_11_gram223_checked

def box18909_11_gram217 : Tree 12 := .split 3 0x659371939031 5 9 (115692189374333) box18909_11_gram218 box18909_11_gram221
private theorem box18909_11_gram217_checked : box18909_11_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram211_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram217_run box18909_11_gram217_left_eq box18909_11_gram217_right_eq box18909_11_gram218_checked box18909_11_gram221_checked

def box18909_11_gram211 : Tree 12 := .split 4 0xa195a971a1959051 3 9 (-94017899261327) box18909_11_gram212 box18909_11_gram217
private theorem box18909_11_gram211_checked : box18909_11_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram207_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram211_run box18909_11_gram211_left_eq box18909_11_gram211_right_eq box18909_11_gram212_checked box18909_11_gram217_checked

def box18909_11_gram207 : Tree 12 := .split 0 0x0 1 9 (55013483816505) box18909_11_gram208 box18909_11_gram211
theorem box18909_11_gram207_checked : box18909_11_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram179_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram207_run box18909_11_gram207_left_eq box18909_11_gram207_right_eq box18909_11_gram208_checked box18909_11_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
