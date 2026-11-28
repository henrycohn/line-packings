module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram0_right.bind (run row19941Orientation.signs 23 0x657163206120605275326032502182302130321072536153215321306320321021532130321021536052b3515021))).map Grid.toRows)
private def box19941_10_gram206_run0 : Option (Grid 12) := box19941_10_gram206_run0Rows.map Grid.ofRows
private theorem box19941_10_gram206_run0_eq : (box19941_10_gram0_right.bind (run row19941Orientation.signs 23 0x657163206120605275326032502182302130321072536153215321306320321021532130321021536052b3515021)) = box19941_10_gram206_run0 := by decide +kernel

private theorem box19941_10_gram206_run : box19941_10_gram0_right.bind (run row19941Orientation.signs 23 0x657163206120605275326032502182302130321072536153215321306320321021532130321021536052b3515021) = box19941_10_gram206_run0 :=
  box19941_10_gram206_run0_eq

private def box19941_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_run0 0 0 4 11 (112401667432164) false).map Grid.toRows)
private def box19941_10_gram206_left : Option (Grid 12) := box19941_10_gram206_leftRows.map Grid.ofRows
private theorem box19941_10_gram206_left_eq : splitChild? row19941Orientation.signs box19941_10_gram206_run0 0 0 4 11 (112401667432164) false = box19941_10_gram206_left := by decide +kernel

private def box19941_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_run0 0 0 4 11 (112401667432164) true).map Grid.toRows)
private def box19941_10_gram206_right : Option (Grid 12) := box19941_10_gram206_rightRows.map Grid.ofRows
private theorem box19941_10_gram206_right_eq : splitChild? row19941Orientation.signs box19941_10_gram206_run0 0 0 4 11 (112401667432164) true = box19941_10_gram206_right := by decide +kernel

private theorem box19941_10_gram207_run : box19941_10_gram206_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram206_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram206_left

private def box19941_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_left 0 0 3 11 (-81076862121096) false).map Grid.toRows)
private def box19941_10_gram207_left : Option (Grid 12) := box19941_10_gram207_leftRows.map Grid.ofRows
private theorem box19941_10_gram207_left_eq : splitChild? row19941Orientation.signs box19941_10_gram206_left 0 0 3 11 (-81076862121096) false = box19941_10_gram207_left := by decide +kernel

private def box19941_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_left 0 0 3 11 (-81076862121096) true).map Grid.toRows)
private def box19941_10_gram207_right : Option (Grid 12) := box19941_10_gram207_rightRows.map Grid.ofRows
private theorem box19941_10_gram207_right_eq : splitChild? row19941Orientation.signs box19941_10_gram206_left 0 0 3 11 (-81076862121096) true = box19941_10_gram207_right := by decide +kernel

private theorem box19941_10_gram208_run : box19941_10_gram207_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram207_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram207_left

private def box19941_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram207_left 0 0 4 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram208_left : Option (Grid 12) := box19941_10_gram208_leftRows.map Grid.ofRows
private theorem box19941_10_gram208_left_eq : splitChild? row19941Orientation.signs box19941_10_gram207_left 0 0 4 11 (65692610834925) false = box19941_10_gram208_left := by decide +kernel

private def box19941_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram207_left 0 0 4 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram208_right : Option (Grid 12) := box19941_10_gram208_rightRows.map Grid.ofRows
private theorem box19941_10_gram208_right_eq : splitChild? row19941Orientation.signs box19941_10_gram207_left 0 0 4 11 (65692610834925) true = box19941_10_gram208_right := by decide +kernel

private def box19941_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram208_left.bind (run row19941Orientation.signs 2 0xa1b4b041))).map Grid.toRows)
private def box19941_10_gram209_run0 : Option (Grid 12) := box19941_10_gram209_run0Rows.map Grid.ofRows
private theorem box19941_10_gram209_run0_eq : (box19941_10_gram208_left.bind (run row19941Orientation.signs 2 0xa1b4b041)) = box19941_10_gram209_run0 := by decide +kernel

private theorem box19941_10_gram209_run : box19941_10_gram208_left.bind (run row19941Orientation.signs 2 0xa1b4b041) = box19941_10_gram209_run0 :=
  box19941_10_gram209_run0_eq

private def box19941_10_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram209_run0 0 0 1 11 (147383336728113) false).map Grid.toRows)
private def box19941_10_gram209_left : Option (Grid 12) := box19941_10_gram209_leftRows.map Grid.ofRows
private theorem box19941_10_gram209_left_eq : splitChild? row19941Orientation.signs box19941_10_gram209_run0 0 0 1 11 (147383336728113) false = box19941_10_gram209_left := by decide +kernel

private def box19941_10_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram209_run0 0 0 1 11 (147383336728113) true).map Grid.toRows)
private def box19941_10_gram209_right : Option (Grid 12) := box19941_10_gram209_rightRows.map Grid.ofRows
private theorem box19941_10_gram209_right_eq : splitChild? row19941Orientation.signs box19941_10_gram209_run0 0 0 1 11 (147383336728113) true = box19941_10_gram209_right := by decide +kernel

private def box19941_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram209_left.bind (run row19941Orientation.signs 9 0xa341743043517541a2b5a5b154b1b251b051))).map Grid.toRows)
private def box19941_10_gram210_run0 : Option (Grid 12) := box19941_10_gram210_run0Rows.map Grid.ofRows
private theorem box19941_10_gram210_run0_eq : (box19941_10_gram209_left.bind (run row19941Orientation.signs 9 0xa341743043517541a2b5a5b154b1b251b051)) = box19941_10_gram210_run0 := by decide +kernel

private theorem box19941_10_gram210_run : box19941_10_gram209_left.bind (run row19941Orientation.signs 9 0xa341743043517541a2b5a5b154b1b251b051) = box19941_10_gram210_run0 :=
  box19941_10_gram210_run0_eq

private def box19941_10_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram210_run0 0 0 3 11 (-106226382141437) false).map Grid.toRows)
private def box19941_10_gram210_left : Option (Grid 12) := box19941_10_gram210_leftRows.map Grid.ofRows
private theorem box19941_10_gram210_left_eq : splitChild? row19941Orientation.signs box19941_10_gram210_run0 0 0 3 11 (-106226382141437) false = box19941_10_gram210_left := by decide +kernel

private def box19941_10_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram210_run0 0 0 3 11 (-106226382141437) true).map Grid.toRows)
private def box19941_10_gram210_right : Option (Grid 12) := box19941_10_gram210_rightRows.map Grid.ofRows
private theorem box19941_10_gram210_right_eq : splitChild? row19941Orientation.signs box19941_10_gram210_run0 0 0 3 11 (-106226382141437) true = box19941_10_gram210_right := by decide +kernel

private def box19941_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram210_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram211_run0 : Option (Grid 12) := box19941_10_gram211_run0Rows.map Grid.ofRows
private theorem box19941_10_gram211_run0_eq : (box19941_10_gram210_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram211_run0 := by decide +kernel

private theorem box19941_10_gram211_run : box19941_10_gram210_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram211_run0 :=
  box19941_10_gram211_run0_eq

def box19941_10_gram211 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram211_checked : box19941_10_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram210_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram211_run (by decide +kernel)

private def box19941_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram210_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_10_gram212_run0 : Option (Grid 12) := box19941_10_gram212_run0Rows.map Grid.ofRows
private theorem box19941_10_gram212_run0_eq : (box19941_10_gram210_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253)) = box19941_10_gram212_run0 := by decide +kernel

private theorem box19941_10_gram212_run : box19941_10_gram210_right.bind (run row19941Orientation.signs 5 0xa5b3a532a2b372b3b253) = box19941_10_gram212_run0 :=
  box19941_10_gram212_run0_eq

private def box19941_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram212_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram212_left : Option (Grid 12) := box19941_10_gram212_leftRows.map Grid.ofRows
private theorem box19941_10_gram212_left_eq : splitChild? row19941Orientation.signs box19941_10_gram212_run0 0 0 4 11 (42338082536305) false = box19941_10_gram212_left := by decide +kernel

private def box19941_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram212_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram212_right : Option (Grid 12) := box19941_10_gram212_rightRows.map Grid.ofRows
private theorem box19941_10_gram212_right_eq : splitChild? row19941Orientation.signs box19941_10_gram212_run0 0 0 4 11 (42338082536305) true = box19941_10_gram212_right := by decide +kernel

private def box19941_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram212_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_10_gram213_run0 : Option (Grid 12) := box19941_10_gram213_run0Rows.map Grid.ofRows
private theorem box19941_10_gram213_run0_eq : (box19941_10_gram212_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_10_gram213_run0 := by decide +kernel

private theorem box19941_10_gram213_run : box19941_10_gram212_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_10_gram213_run0 :=
  box19941_10_gram213_run0_eq

def box19941_10_gram213 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_10_gram213_checked : box19941_10_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram212_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram213_run (by decide +kernel)

private def box19941_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram212_right.bind (run row19941Orientation.signs 19 0x74a575b4b754a65360526532632074a575b450b4b7546052b041403143ba74a5a5b450b454b1))).map Grid.toRows)
private def box19941_10_gram214_run0 : Option (Grid 12) := box19941_10_gram214_run0Rows.map Grid.ofRows
private theorem box19941_10_gram214_run0_eq : (box19941_10_gram212_right.bind (run row19941Orientation.signs 19 0x74a575b4b754a65360526532632074a575b450b4b7546052b041403143ba74a5a5b450b454b1)) = box19941_10_gram214_run0 := by decide +kernel

private theorem box19941_10_gram214_run : box19941_10_gram212_right.bind (run row19941Orientation.signs 19 0x74a575b4b754a65360526532632074a575b450b4b7546052b041403143ba74a5a5b450b454b1) = box19941_10_gram214_run0 :=
  box19941_10_gram214_run0_eq

private def box19941_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram214_run0 0 0 1 11 (129892502080138) false).map Grid.toRows)
private def box19941_10_gram214_left : Option (Grid 12) := box19941_10_gram214_leftRows.map Grid.ofRows
private theorem box19941_10_gram214_left_eq : splitChild? row19941Orientation.signs box19941_10_gram214_run0 0 0 1 11 (129892502080138) false = box19941_10_gram214_left := by decide +kernel

private def box19941_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram214_run0 0 0 1 11 (129892502080138) true).map Grid.toRows)
private def box19941_10_gram214_right : Option (Grid 12) := box19941_10_gram214_rightRows.map Grid.ofRows
private theorem box19941_10_gram214_right_eq : splitChild? row19941Orientation.signs box19941_10_gram214_run0 0 0 1 11 (129892502080138) true = box19941_10_gram214_right := by decide +kernel

private def box19941_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram214_left.bind (run row19941Orientation.signs 32 0xa36263b060b3b632b6a7a675637575b4a632653274baa276637575b4b754a253a6326532a34174ba637575b4b75474534351a27675b4a1b4b754653254b1b0516320))).map Grid.toRows)
private def box19941_10_gram215_run0 : Option (Grid 12) := box19941_10_gram215_run0Rows.map Grid.ofRows
private theorem box19941_10_gram215_run0_eq : (box19941_10_gram214_left.bind (run row19941Orientation.signs 32 0xa36263b060b3b632b6a7a675637575b4a632653274baa276637575b4b754a253a6326532a34174ba637575b4b75474534351a27675b4a1b4b754653254b1b0516320)) = box19941_10_gram215_run0 := by decide +kernel

private def box19941_10_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram215_run0.bind (run row19941Orientation.signs 1 0xa362))).map Grid.toRows)
private def box19941_10_gram215_run32 : Option (Grid 12) := box19941_10_gram215_run32Rows.map Grid.ofRows
private theorem box19941_10_gram215_run32_eq : (box19941_10_gram215_run0.bind (run row19941Orientation.signs 1 0xa362)) = box19941_10_gram215_run32 := by decide +kernel

private theorem box19941_10_gram215_run : box19941_10_gram214_left.bind (run row19941Orientation.signs 33 0xa36263b060b3b632b6a7a675637575b4a632653274baa276637575b4b754a253a6326532a34174ba637575b4b75474534351a27675b4a1b4b754653254b1b0516320) = box19941_10_gram215_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa36263b060b3b632b6a7a675637575b4a632653274baa276637575b4b754a253a6326532a34174ba637575b4b75474534351a27675b4a1b4b754653254b1b0516320 box19941_10_gram215_run0_eq (box19941_10_gram215_run32_eq)

def box19941_10_gram215 : Tree 12 := .close 33 0xa36263b060b3b632b6a7a675637575b4a632653274baa276637575b4b754a253a6326532a34174ba637575b4b75474534351a27675b4a1b4b754653254b1b0516320
private theorem box19941_10_gram215_checked : box19941_10_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram215_run (by decide +kernel)

private def box19941_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram214_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram216_run0 : Option (Grid 12) := box19941_10_gram216_run0Rows.map Grid.ofRows
private theorem box19941_10_gram216_run0_eq : (box19941_10_gram214_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram216_run0 := by decide +kernel

private theorem box19941_10_gram216_run : box19941_10_gram214_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram216_run0 :=
  box19941_10_gram216_run0_eq

def box19941_10_gram216 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram216_checked : box19941_10_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram216_run (by decide +kernel)

def box19941_10_gram214 : Tree 12 := .split 19 0x74a575b4b754a65360526532632074a575b450b4b7546052b041403143ba74a5a5b450b454b1 1 11 (129892502080138) box19941_10_gram215 box19941_10_gram216
private theorem box19941_10_gram214_checked : box19941_10_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram214_run box19941_10_gram214_left_eq box19941_10_gram214_right_eq box19941_10_gram215_checked box19941_10_gram216_checked

def box19941_10_gram212 : Tree 12 := .split 5 0xa5b3a532a2b372b3b253 4 11 (42338082536305) box19941_10_gram213 box19941_10_gram214
private theorem box19941_10_gram212_checked : box19941_10_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram212_run box19941_10_gram212_left_eq box19941_10_gram212_right_eq box19941_10_gram213_checked box19941_10_gram214_checked

def box19941_10_gram210 : Tree 12 := .split 9 0xa341743043517541a2b5a5b154b1b251b051 3 11 (-106226382141437) box19941_10_gram211 box19941_10_gram212
private theorem box19941_10_gram210_checked : box19941_10_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram210_run box19941_10_gram210_left_eq box19941_10_gram210_right_eq box19941_10_gram211_checked box19941_10_gram212_checked

private def box19941_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram209_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram217_run0 : Option (Grid 12) := box19941_10_gram217_run0Rows.map Grid.ofRows
private theorem box19941_10_gram217_run0_eq : (box19941_10_gram209_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram217_run0 := by decide +kernel

private theorem box19941_10_gram217_run : box19941_10_gram209_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram217_run0 :=
  box19941_10_gram217_run0_eq

def box19941_10_gram217 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram217_checked : box19941_10_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram217_run (by decide +kernel)

def box19941_10_gram209 : Tree 12 := .split 2 0xa1b4b041 1 11 (147383336728113) box19941_10_gram210 box19941_10_gram217
private theorem box19941_10_gram209_checked : box19941_10_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram209_run box19941_10_gram209_left_eq box19941_10_gram209_right_eq box19941_10_gram210_checked box19941_10_gram217_checked

private def box19941_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram208_right.bind (run row19941Orientation.signs 3 0x74bab251b731))).map Grid.toRows)
private def box19941_10_gram218_run0 : Option (Grid 12) := box19941_10_gram218_run0Rows.map Grid.ofRows
private theorem box19941_10_gram218_run0_eq : (box19941_10_gram208_right.bind (run row19941Orientation.signs 3 0x74bab251b731)) = box19941_10_gram218_run0 := by decide +kernel

private theorem box19941_10_gram218_run : box19941_10_gram208_right.bind (run row19941Orientation.signs 3 0x74bab251b731) = box19941_10_gram218_run0 :=
  box19941_10_gram218_run0_eq

private def box19941_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram218_run0 0 0 1 11 (145674008576140) false).map Grid.toRows)
private def box19941_10_gram218_left : Option (Grid 12) := box19941_10_gram218_leftRows.map Grid.ofRows
private theorem box19941_10_gram218_left_eq : splitChild? row19941Orientation.signs box19941_10_gram218_run0 0 0 1 11 (145674008576140) false = box19941_10_gram218_left := by decide +kernel

private def box19941_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram218_run0 0 0 1 11 (145674008576140) true).map Grid.toRows)
private def box19941_10_gram218_right : Option (Grid 12) := box19941_10_gram218_rightRows.map Grid.ofRows
private theorem box19941_10_gram218_right_eq : splitChild? row19941Orientation.signs box19941_10_gram218_run0 0 0 1 11 (145674008576140) true = box19941_10_gram218_right := by decide +kernel

private def box19941_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram218_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731))).map Grid.toRows)
private def box19941_10_gram219_run0 : Option (Grid 12) := box19941_10_gram219_run0Rows.map Grid.ofRows
private theorem box19941_10_gram219_run0_eq : (box19941_10_gram218_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731)) = box19941_10_gram219_run0 := by decide +kernel

private theorem box19941_10_gram219_run : box19941_10_gram218_left.bind (run row19941Orientation.signs 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731) = box19941_10_gram219_run0 :=
  box19941_10_gram219_run0_eq

private def box19941_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram219_run0 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram219_left : Option (Grid 12) := box19941_10_gram219_leftRows.map Grid.ofRows
private theorem box19941_10_gram219_left_eq : splitChild? row19941Orientation.signs box19941_10_gram219_run0 0 0 4 11 (89047139133544) false = box19941_10_gram219_left := by decide +kernel

private def box19941_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram219_run0 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram219_right : Option (Grid 12) := box19941_10_gram219_rightRows.map Grid.ofRows
private theorem box19941_10_gram219_right_eq : splitChild? row19941Orientation.signs box19941_10_gram219_run0 0 0 4 11 (89047139133544) true = box19941_10_gram219_right := by decide +kernel

private def box19941_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram219_left.bind (run row19941Orientation.signs 8 0x74ba75b4b75474bab75475b4a35454b1))).map Grid.toRows)
private def box19941_10_gram220_run0 : Option (Grid 12) := box19941_10_gram220_run0Rows.map Grid.ofRows
private theorem box19941_10_gram220_run0_eq : (box19941_10_gram219_left.bind (run row19941Orientation.signs 8 0x74ba75b4b75474bab75475b4a35454b1)) = box19941_10_gram220_run0 := by decide +kernel

private theorem box19941_10_gram220_run : box19941_10_gram219_left.bind (run row19941Orientation.signs 8 0x74ba75b4b75474bab75475b4a35454b1) = box19941_10_gram220_run0 :=
  box19941_10_gram220_run0_eq

private def box19941_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram220_run0 0 0 1 11 (129037838004152) false).map Grid.toRows)
private def box19941_10_gram220_left : Option (Grid 12) := box19941_10_gram220_leftRows.map Grid.ofRows
private theorem box19941_10_gram220_left_eq : splitChild? row19941Orientation.signs box19941_10_gram220_run0 0 0 1 11 (129037838004152) false = box19941_10_gram220_left := by decide +kernel

private def box19941_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram220_run0 0 0 1 11 (129037838004152) true).map Grid.toRows)
private def box19941_10_gram220_right : Option (Grid 12) := box19941_10_gram220_rightRows.map Grid.ofRows
private theorem box19941_10_gram220_right_eq : splitChild? row19941Orientation.signs box19941_10_gram220_run0 0 0 1 11 (129037838004152) true = box19941_10_gram220_right := by decide +kernel

private def box19941_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram220_left.bind (run row19941Orientation.signs 29 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a6536532632074baa375a5b475b4b754605254b150b1b341))).map Grid.toRows)
private def box19941_10_gram221_run0 : Option (Grid 12) := box19941_10_gram221_run0Rows.map Grid.ofRows
private theorem box19941_10_gram221_run0_eq : (box19941_10_gram220_left.bind (run row19941Orientation.signs 29 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a6536532632074baa375a5b475b4b754605254b150b1b341)) = box19941_10_gram221_run0 := by decide +kernel

private theorem box19941_10_gram221_run : box19941_10_gram220_left.bind (run row19941Orientation.signs 29 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a6536532632074baa375a5b475b4b754605254b150b1b341) = box19941_10_gram221_run0 :=
  box19941_10_gram221_run0_eq

def box19941_10_gram221 : Tree 12 := .close 29 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a6536532632074baa375a5b475b4b754605254b150b1b341
private theorem box19941_10_gram221_checked : box19941_10_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram221_run (by decide +kernel)

private def box19941_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram220_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram222_run0 : Option (Grid 12) := box19941_10_gram222_run0Rows.map Grid.ofRows
private theorem box19941_10_gram222_run0_eq : (box19941_10_gram220_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram222_run0 := by decide +kernel

private theorem box19941_10_gram222_run : box19941_10_gram220_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram222_run0 :=
  box19941_10_gram222_run0_eq

def box19941_10_gram222 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram222_checked : box19941_10_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram222_run (by decide +kernel)

def box19941_10_gram220 : Tree 12 := .split 8 0x74ba75b4b75474bab75475b4a35454b1 1 11 (129037838004152) box19941_10_gram221 box19941_10_gram222
private theorem box19941_10_gram220_checked : box19941_10_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram220_run box19941_10_gram220_left_eq box19941_10_gram220_right_eq box19941_10_gram221_checked box19941_10_gram222_checked

private def box19941_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram219_right.bind (run row19941Orientation.signs 32 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b19081b741904164b074bab6a7a6749174b74164b074bab6a7907697b491a4b974a974a67481b370b3b073b253b671b741b34174bab74174baa5b4a1b470b454b1))).map Grid.toRows)
private def box19941_10_gram223_run0 : Option (Grid 12) := box19941_10_gram223_run0Rows.map Grid.ofRows
private theorem box19941_10_gram223_run0_eq : (box19941_10_gram219_right.bind (run row19941Orientation.signs 32 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b19081b741904164b074bab6a7a6749174b74164b074bab6a7907697b491a4b974a974a67481b370b3b073b253b671b741b34174bab74174baa5b4a1b470b454b1)) = box19941_10_gram223_run0 := by decide +kernel

private def box19941_10_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram223_run0.bind (run row19941Orientation.signs 32 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b1))).map Grid.toRows)
private def box19941_10_gram223_run32 : Option (Grid 12) := box19941_10_gram223_run32Rows.map Grid.ofRows
private theorem box19941_10_gram223_run32_eq : (box19941_10_gram223_run0.bind (run row19941Orientation.signs 32 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b1)) = box19941_10_gram223_run32 := by decide +kernel

private def box19941_10_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram223_run32.bind (run row19941Orientation.signs 4 0x32a6a29663b5a675))).map Grid.toRows)
private def box19941_10_gram223_run64 : Option (Grid 12) := box19941_10_gram223_run64Rows.map Grid.ofRows
private theorem box19941_10_gram223_run64_eq : (box19941_10_gram223_run32.bind (run row19941Orientation.signs 4 0x32a6a29663b5a675)) = box19941_10_gram223_run64 := by decide +kernel

private theorem box19941_10_gram223_run : box19941_10_gram219_right.bind (run row19941Orientation.signs 68 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b19081b741904164b074bab6a7a6749174b74164b074bab6a7907697b491a4b974a974a67481b370b3b073b253b671b741b34174bab74174baa5b4a1b470b454b1) = box19941_10_gram223_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b19081b741904164b074bab6a7a6749174b74164b074bab6a7907697b491a4b974a974a67481b370b3b073b253b671b741b34174bab74174baa5b4a1b470b454b1 box19941_10_gram223_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b1 box19941_10_gram223_run32_eq (box19941_10_gram223_run64_eq))

def box19941_10_gram223 : Tree 12 := .close 68 0x32a6a29663b5a675a37565b3a2b3b263b653a653b2535362b63265326391612093106094b6749174907490626052908164b092b074baa3b7b6a765a764a797b475b4a674917492b19081b741904164b074bab6a7a6749174b74164b074bab6a7907697b491a4b974a974a67481b370b3b073b253b671b741b34174bab74174baa5b4a1b470b454b1
private theorem box19941_10_gram223_checked : box19941_10_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram219_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram223_run (by decide +kernel)

def box19941_10_gram219 : Tree 12 := .split 13 0xb073b34170b4b073435174baa2b5a5b470b454b1b051b341b731 4 11 (89047139133544) box19941_10_gram220 box19941_10_gram223
private theorem box19941_10_gram219_checked : box19941_10_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram219_run box19941_10_gram219_left_eq box19941_10_gram219_right_eq box19941_10_gram220_checked box19941_10_gram223_checked

private def box19941_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram218_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram224_run0 : Option (Grid 12) := box19941_10_gram224_run0Rows.map Grid.ofRows
private theorem box19941_10_gram224_run0_eq : (box19941_10_gram218_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram224_run0 := by decide +kernel

private theorem box19941_10_gram224_run : box19941_10_gram218_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram224_run0 :=
  box19941_10_gram224_run0_eq

def box19941_10_gram224 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram224_checked : box19941_10_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram224_run (by decide +kernel)

def box19941_10_gram218 : Tree 12 := .split 3 0x74bab251b731 1 11 (145674008576140) box19941_10_gram219 box19941_10_gram224
private theorem box19941_10_gram218_checked : box19941_10_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram218_run box19941_10_gram218_left_eq box19941_10_gram218_right_eq box19941_10_gram219_checked box19941_10_gram224_checked

def box19941_10_gram208 : Tree 12 := .split 0 0x0 4 11 (65692610834925) box19941_10_gram209 box19941_10_gram218
private theorem box19941_10_gram208_checked : box19941_10_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram208_run box19941_10_gram208_left_eq box19941_10_gram208_right_eq box19941_10_gram209_checked box19941_10_gram218_checked

private def box19941_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram207_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_10_gram225_run0 : Option (Grid 12) := box19941_10_gram225_run0Rows.map Grid.ofRows
private theorem box19941_10_gram225_run0_eq : (box19941_10_gram207_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_10_gram225_run0 := by decide +kernel

private theorem box19941_10_gram225_run : box19941_10_gram207_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_10_gram225_run0 :=
  box19941_10_gram225_run0_eq

private def box19941_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram225_run0 0 0 1 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram225_left : Option (Grid 12) := box19941_10_gram225_leftRows.map Grid.ofRows
private theorem box19941_10_gram225_left_eq : splitChild? row19941Orientation.signs box19941_10_gram225_run0 0 0 1 11 (159110724029403) false = box19941_10_gram225_left := by decide +kernel

private def box19941_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram225_run0 0 0 1 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram225_right : Option (Grid 12) := box19941_10_gram225_rightRows.map Grid.ofRows
private theorem box19941_10_gram225_right_eq : splitChild? row19941Orientation.signs box19941_10_gram225_run0 0 0 1 11 (159110724029403) true = box19941_10_gram225_right := by decide +kernel

private def box19941_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram225_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_10_gram226_run0 : Option (Grid 12) := box19941_10_gram226_run0Rows.map Grid.ofRows
private theorem box19941_10_gram226_run0_eq : (box19941_10_gram225_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_10_gram226_run0 := by decide +kernel

private theorem box19941_10_gram226_run : box19941_10_gram225_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_10_gram226_run0 :=
  box19941_10_gram226_run0_eq

private def box19941_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram226_run0 0 0 4 11 (65692610834925) false).map Grid.toRows)
private def box19941_10_gram226_left : Option (Grid 12) := box19941_10_gram226_leftRows.map Grid.ofRows
private theorem box19941_10_gram226_left_eq : splitChild? row19941Orientation.signs box19941_10_gram226_run0 0 0 4 11 (65692610834925) false = box19941_10_gram226_left := by decide +kernel

private def box19941_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram226_run0 0 0 4 11 (65692610834925) true).map Grid.toRows)
private def box19941_10_gram226_right : Option (Grid 12) := box19941_10_gram226_rightRows.map Grid.ofRows
private theorem box19941_10_gram226_right_eq : splitChild? row19941Orientation.signs box19941_10_gram226_run0 0 0 4 11 (65692610834925) true = box19941_10_gram226_right := by decide +kernel

private def box19941_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram226_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b7a3a653a25365326320b4a574a5a5b475b4b754b354a5b36052a351504154baa5b3a341743143b5a1b454b1))).map Grid.toRows)
private def box19941_10_gram227_run0 : Option (Grid 12) := box19941_10_gram227_run0Rows.map Grid.ofRows
private theorem box19941_10_gram227_run0_eq : (box19941_10_gram226_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b7a3a653a25365326320b4a574a5a5b475b4b754b354a5b36052a351504154baa5b3a341743143b5a1b454b1)) = box19941_10_gram227_run0 := by decide +kernel

private theorem box19941_10_gram227_run : box19941_10_gram226_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b7a3a653a25365326320b4a574a5a5b475b4b754b354a5b36052a351504154baa5b3a341743143b5a1b454b1) = box19941_10_gram227_run0 :=
  box19941_10_gram227_run0_eq

def box19941_10_gram227 : Tree 12 := .close 26 0x32a6a675637575b4b7a3a653a25365326320b4a574a5a5b475b4b754b354a5b36052a351504154baa5b3a341743143b5a1b454b1
private theorem box19941_10_gram227_checked : box19941_10_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram226_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram227_run (by decide +kernel)

private def box19941_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram226_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_10_gram228_run0 : Option (Grid 12) := box19941_10_gram228_run0Rows.map Grid.ofRows
private theorem box19941_10_gram228_run0_eq : (box19941_10_gram226_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_10_gram228_run0 := by decide +kernel

private theorem box19941_10_gram228_run : box19941_10_gram226_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_10_gram228_run0 :=
  box19941_10_gram228_run0_eq

private def box19941_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram228_run0 0 0 3 11 (-50030208179391) false).map Grid.toRows)
private def box19941_10_gram228_left : Option (Grid 12) := box19941_10_gram228_leftRows.map Grid.ofRows
private theorem box19941_10_gram228_left_eq : splitChild? row19941Orientation.signs box19941_10_gram228_run0 0 0 3 11 (-50030208179391) false = box19941_10_gram228_left := by decide +kernel

private def box19941_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram228_run0 0 0 3 11 (-50030208179391) true).map Grid.toRows)
private def box19941_10_gram228_right : Option (Grid 12) := box19941_10_gram228_rightRows.map Grid.ofRows
private theorem box19941_10_gram228_right_eq : splitChild? row19941Orientation.signs box19941_10_gram228_run0 0 0 3 11 (-50030208179391) true = box19941_10_gram228_right := by decide +kernel

private def box19941_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram228_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_10_gram229_run0 : Option (Grid 12) := box19941_10_gram229_run0Rows.map Grid.ofRows
private theorem box19941_10_gram229_run0_eq : (box19941_10_gram228_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_10_gram229_run0 := by decide +kernel

private theorem box19941_10_gram229_run : box19941_10_gram228_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_10_gram229_run0 :=
  box19941_10_gram229_run0_eq

private def box19941_10_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram229_run0 0 0 1 11 (135756195730783) false).map Grid.toRows)
private def box19941_10_gram229_left : Option (Grid 12) := box19941_10_gram229_leftRows.map Grid.ofRows
private theorem box19941_10_gram229_left_eq : splitChild? row19941Orientation.signs box19941_10_gram229_run0 0 0 1 11 (135756195730783) false = box19941_10_gram229_left := by decide +kernel

private def box19941_10_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram229_run0 0 0 1 11 (135756195730783) true).map Grid.toRows)
private def box19941_10_gram229_right : Option (Grid 12) := box19941_10_gram229_rightRows.map Grid.ofRows
private theorem box19941_10_gram229_right_eq : splitChild? row19941Orientation.signs box19941_10_gram229_run0 0 0 1 11 (135756195730783) true = box19941_10_gram229_right := by decide +kernel

private def box19941_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram229_left.bind (run row19941Orientation.signs 32 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074baa354a5b3708143517541a341b72143b081b02130321021b5a5b487b354b1b051b721))).map Grid.toRows)
private def box19941_10_gram230_run0 : Option (Grid 12) := box19941_10_gram230_run0Rows.map Grid.ofRows
private theorem box19941_10_gram230_run0_eq : (box19941_10_gram229_left.bind (run row19941Orientation.signs 32 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074baa354a5b3708143517541a341b72143b081b02130321021b5a5b487b354b1b051b721)) = box19941_10_gram230_run0 := by decide +kernel

private def box19941_10_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram230_run0.bind (run row19941Orientation.signs 20 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b730))).map Grid.toRows)
private def box19941_10_gram230_run32 : Option (Grid 12) := box19941_10_gram230_run32Rows.map Grid.ofRows
private theorem box19941_10_gram230_run32_eq : (box19941_10_gram230_run0.bind (run row19941Orientation.signs 20 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b730)) = box19941_10_gram230_run32 := by decide +kernel

private theorem box19941_10_gram230_run : box19941_10_gram229_left.bind (run row19941Orientation.signs 52 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074baa354a5b3708143517541a341b72143b081b02130321021b5a5b487b354b1b051b721) = box19941_10_gram230_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074baa354a5b3708143517541a341b72143b081b02130321021b5a5b487b354b1b051b721 box19941_10_gram230_run0_eq (box19941_10_gram230_run32_eq)

def box19941_10_gram230 : Tree 12 := .close 52 0x321032baa276a375a5b3a2b372b3a653b253725321535362321065a7a37575b4a5b3a6536532b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074baa354a5b3708143517541a341b72143b081b02130321021b5a5b487b354b1b051b721
private theorem box19941_10_gram230_checked : box19941_10_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram229_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram230_run (by decide +kernel)

private def box19941_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram229_right.bind (run row19941Orientation.signs 5 0xa35474ba435154b1b731))).map Grid.toRows)
private def box19941_10_gram231_run0 : Option (Grid 12) := box19941_10_gram231_run0Rows.map Grid.ofRows
private theorem box19941_10_gram231_run0_eq : (box19941_10_gram229_right.bind (run row19941Orientation.signs 5 0xa35474ba435154b1b731)) = box19941_10_gram231_run0 := by decide +kernel

private theorem box19941_10_gram231_run : box19941_10_gram229_right.bind (run row19941Orientation.signs 5 0xa35474ba435154b1b731) = box19941_10_gram231_run0 :=
  box19941_10_gram231_run0_eq

private def box19941_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram231_run0 0 0 4 11 (89047139133544) false).map Grid.toRows)
private def box19941_10_gram231_left : Option (Grid 12) := box19941_10_gram231_leftRows.map Grid.ofRows
private theorem box19941_10_gram231_left_eq : splitChild? row19941Orientation.signs box19941_10_gram231_run0 0 0 4 11 (89047139133544) false = box19941_10_gram231_left := by decide +kernel

private def box19941_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram231_run0 0 0 4 11 (89047139133544) true).map Grid.toRows)
private def box19941_10_gram231_right : Option (Grid 12) := box19941_10_gram231_rightRows.map Grid.ofRows
private theorem box19941_10_gram231_right_eq : splitChild? row19941Orientation.signs box19941_10_gram231_run0 0 0 4 11 (89047139133544) true = box19941_10_gram231_right := by decide +kernel

private def box19941_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram231_left.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3a6536532a351b0414031652043ba74a5a5b475b4a1b450b4b75454b1b041))).map Grid.toRows)
private def box19941_10_gram232_run0 : Option (Grid 12) := box19941_10_gram232_run0Rows.map Grid.ofRows
private theorem box19941_10_gram232_run0_eq : (box19941_10_gram231_left.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3a6536532a351b0414031652043ba74a5a5b475b4a1b450b4b75454b1b041)) = box19941_10_gram232_run0 := by decide +kernel

private theorem box19941_10_gram232_run : box19941_10_gram231_left.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3a6536532a351b0414031652043ba74a5a5b475b4a1b450b4b75454b1b041) = box19941_10_gram232_run0 :=
  box19941_10_gram232_run0_eq

def box19941_10_gram232 : Tree 12 := .close 23 0x30626352605265a775b450b4b754a5b3a6536532a351b0414031652043ba74a5a5b475b4a1b450b4b75454b1b041
private theorem box19941_10_gram232_checked : box19941_10_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram231_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram232_run (by decide +kernel)

private def box19941_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram231_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a653653265716320612074baa37575b4b754a5b360525041403174ba43ba54b1))).map Grid.toRows)
private def box19941_10_gram233_run0 : Option (Grid 12) := box19941_10_gram233_run0Rows.map Grid.ofRows
private theorem box19941_10_gram233_run0_eq : (box19941_10_gram231_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a653653265716320612074baa37575b4b754a5b360525041403174ba43ba54b1)) = box19941_10_gram233_run0 := by decide +kernel

private theorem box19941_10_gram233_run : box19941_10_gram231_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a653653265716320612074baa37575b4b754a5b360525041403174ba43ba54b1) = box19941_10_gram233_run0 :=
  box19941_10_gram233_run0_eq

def box19941_10_gram233 : Tree 12 := .close 22 0x30626352605265a775b4a5b3a653653265716320612074baa37575b4b754a5b360525041403174ba43ba54b1
private theorem box19941_10_gram233_checked : box19941_10_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram231_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram233_run (by decide +kernel)

def box19941_10_gram231 : Tree 12 := .split 5 0xa35474ba435154b1b731 4 11 (89047139133544) box19941_10_gram232 box19941_10_gram233
private theorem box19941_10_gram231_checked : box19941_10_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram229_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram231_run box19941_10_gram231_left_eq box19941_10_gram231_right_eq box19941_10_gram232_checked box19941_10_gram233_checked

def box19941_10_gram229 : Tree 12 := .split 1 0xb253 1 11 (135756195730783) box19941_10_gram230 box19941_10_gram231
private theorem box19941_10_gram229_checked : box19941_10_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram229_run box19941_10_gram229_left_eq box19941_10_gram229_right_eq box19941_10_gram230_checked box19941_10_gram231_checked

private def box19941_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram228_right.bind (run row19941Orientation.signs 19 0xa076a05454b360b37063a65363b260b2b65265326032a05132b0a5b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_10_gram234_run0 : Option (Grid 12) := box19941_10_gram234_run0Rows.map Grid.ofRows
private theorem box19941_10_gram234_run0_eq : (box19941_10_gram228_right.bind (run row19941Orientation.signs 19 0xa076a05454b360b37063a65363b260b2b65265326032a05132b0a5b3b683b083b253a34143b0)) = box19941_10_gram234_run0 := by decide +kernel

private theorem box19941_10_gram234_run : box19941_10_gram228_right.bind (run row19941Orientation.signs 19 0xa076a05454b360b37063a65363b260b2b65265326032a05132b0a5b3b683b083b253a34143b0) = box19941_10_gram234_run0 :=
  box19941_10_gram234_run0_eq

def box19941_10_gram234 : Tree 12 := .close 19 0xa076a05454b360b37063a65363b260b2b65265326032a05132b0a5b3b683b083b253a34143b0
private theorem box19941_10_gram234_checked : box19941_10_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram234_run (by decide +kernel)

def box19941_10_gram228 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-50030208179391) box19941_10_gram229 box19941_10_gram234
private theorem box19941_10_gram228_checked : box19941_10_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram226_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram228_run box19941_10_gram228_left_eq box19941_10_gram228_right_eq box19941_10_gram229_checked box19941_10_gram234_checked

def box19941_10_gram226 : Tree 12 := .split 1 0xb051 4 11 (65692610834925) box19941_10_gram227 box19941_10_gram228
private theorem box19941_10_gram226_checked : box19941_10_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram226_run box19941_10_gram226_left_eq box19941_10_gram226_right_eq box19941_10_gram227_checked box19941_10_gram228_checked

private def box19941_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram225_right.bind (run row19941Orientation.signs 18 0x70816320612081b2605250b4b081873181b0821082b381b3b25354b1b451b351b051b041))).map Grid.toRows)
private def box19941_10_gram235_run0 : Option (Grid 12) := box19941_10_gram235_run0Rows.map Grid.ofRows
private theorem box19941_10_gram235_run0_eq : (box19941_10_gram225_right.bind (run row19941Orientation.signs 18 0x70816320612081b2605250b4b081873181b0821082b381b3b25354b1b451b351b051b041)) = box19941_10_gram235_run0 := by decide +kernel

private theorem box19941_10_gram235_run : box19941_10_gram225_right.bind (run row19941Orientation.signs 18 0x70816320612081b2605250b4b081873181b0821082b381b3b25354b1b451b351b051b041) = box19941_10_gram235_run0 :=
  box19941_10_gram235_run0_eq

private def box19941_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram235_run0 0 0 3 11 (-46773728275918) false).map Grid.toRows)
private def box19941_10_gram235_left : Option (Grid 12) := box19941_10_gram235_leftRows.map Grid.ofRows
private theorem box19941_10_gram235_left_eq : splitChild? row19941Orientation.signs box19941_10_gram235_run0 0 0 3 11 (-46773728275918) false = box19941_10_gram235_left := by decide +kernel

private def box19941_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram235_run0 0 0 3 11 (-46773728275918) true).map Grid.toRows)
private def box19941_10_gram235_right : Option (Grid 12) := box19941_10_gram235_rightRows.map Grid.ofRows
private theorem box19941_10_gram235_right_eq : splitChild? row19941Orientation.signs box19941_10_gram235_run0 0 0 3 11 (-46773728275918) true = box19941_10_gram235_right := by decide +kernel

private def box19941_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram235_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram236_run0 : Option (Grid 12) := box19941_10_gram236_run0Rows.map Grid.ofRows
private theorem box19941_10_gram236_run0_eq : (box19941_10_gram235_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram236_run0 := by decide +kernel

private theorem box19941_10_gram236_run : box19941_10_gram235_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram236_run0 :=
  box19941_10_gram236_run0_eq

def box19941_10_gram236 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram236_checked : box19941_10_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram236_run (by decide +kernel)

private def box19941_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram235_right.bind (run row19941Orientation.signs 17 0x206363b260b2b682b062b65265326381b0818671821087b382b381b3b683b253b730))).map Grid.toRows)
private def box19941_10_gram237_run0 : Option (Grid 12) := box19941_10_gram237_run0Rows.map Grid.ofRows
private theorem box19941_10_gram237_run0_eq : (box19941_10_gram235_right.bind (run row19941Orientation.signs 17 0x206363b260b2b682b062b65265326381b0818671821087b382b381b3b683b253b730)) = box19941_10_gram237_run0 := by decide +kernel

private theorem box19941_10_gram237_run : box19941_10_gram235_right.bind (run row19941Orientation.signs 17 0x206363b260b2b682b062b65265326381b0818671821087b382b381b3b683b253b730) = box19941_10_gram237_run0 :=
  box19941_10_gram237_run0_eq

def box19941_10_gram237 : Tree 12 := .close 17 0x206363b260b2b682b062b65265326381b0818671821087b382b381b3b683b253b730
private theorem box19941_10_gram237_checked : box19941_10_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram237_run (by decide +kernel)

def box19941_10_gram235 : Tree 12 := .split 18 0x70816320612081b2605250b4b081873181b0821082b381b3b25354b1b451b351b051b041 3 11 (-46773728275918) box19941_10_gram236 box19941_10_gram237
private theorem box19941_10_gram235_checked : box19941_10_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram225_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram235_run box19941_10_gram235_left_eq box19941_10_gram235_right_eq box19941_10_gram236_checked box19941_10_gram237_checked

def box19941_10_gram225 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (159110724029403) box19941_10_gram226 box19941_10_gram235
private theorem box19941_10_gram225_checked : box19941_10_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram207_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram225_run box19941_10_gram225_left_eq box19941_10_gram225_right_eq box19941_10_gram226_checked box19941_10_gram235_checked

def box19941_10_gram207 : Tree 12 := .split 0 0x0 3 11 (-81076862121096) box19941_10_gram208 box19941_10_gram225
private theorem box19941_10_gram207_checked : box19941_10_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram207_run box19941_10_gram207_left_eq box19941_10_gram207_right_eq box19941_10_gram208_checked box19941_10_gram225_checked

private theorem box19941_10_gram238_run : box19941_10_gram206_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram206_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram206_right

private def box19941_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_right 0 0 3 11 (-81076862121096) false).map Grid.toRows)
private def box19941_10_gram238_left : Option (Grid 12) := box19941_10_gram238_leftRows.map Grid.ofRows
private theorem box19941_10_gram238_left_eq : splitChild? row19941Orientation.signs box19941_10_gram206_right 0 0 3 11 (-81076862121096) false = box19941_10_gram238_left := by decide +kernel

private def box19941_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram206_right 0 0 3 11 (-81076862121096) true).map Grid.toRows)
private def box19941_10_gram238_right : Option (Grid 12) := box19941_10_gram238_rightRows.map Grid.ofRows
private theorem box19941_10_gram238_right_eq : splitChild? row19941Orientation.signs box19941_10_gram206_right 0 0 3 11 (-81076862121096) true = box19941_10_gram238_right := by decide +kernel

private def box19941_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram238_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_10_gram239_run0 : Option (Grid 12) := box19941_10_gram239_run0Rows.map Grid.ofRows
private theorem box19941_10_gram239_run0_eq : (box19941_10_gram238_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_10_gram239_run0 := by decide +kernel

private theorem box19941_10_gram239_run : box19941_10_gram238_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_10_gram239_run0 :=
  box19941_10_gram239_run0_eq

private def box19941_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram239_run0 0 0 4 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram239_left : Option (Grid 12) := box19941_10_gram239_leftRows.map Grid.ofRows
private theorem box19941_10_gram239_left_eq : splitChild? row19941Orientation.signs box19941_10_gram239_run0 0 0 4 11 (159110724029403) false = box19941_10_gram239_left := by decide +kernel

private def box19941_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram239_run0 0 0 4 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram239_right : Option (Grid 12) := box19941_10_gram239_rightRows.map Grid.ofRows
private theorem box19941_10_gram239_right_eq : splitChild? row19941Orientation.signs box19941_10_gram239_run0 0 0 4 11 (159110724029403) true = box19941_10_gram239_right := by decide +kernel

private def box19941_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram239_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_10_gram240_run0 : Option (Grid 12) := box19941_10_gram240_run0Rows.map Grid.ofRows
private theorem box19941_10_gram240_run0_eq : (box19941_10_gram239_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_10_gram240_run0 := by decide +kernel

private theorem box19941_10_gram240_run : box19941_10_gram239_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_10_gram240_run0 :=
  box19941_10_gram240_run0_eq

private def box19941_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram240_run0 0 0 1 11 (147462999701127) false).map Grid.toRows)
private def box19941_10_gram240_left : Option (Grid 12) := box19941_10_gram240_leftRows.map Grid.ofRows
private theorem box19941_10_gram240_left_eq : splitChild? row19941Orientation.signs box19941_10_gram240_run0 0 0 1 11 (147462999701127) false = box19941_10_gram240_left := by decide +kernel

private def box19941_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram240_run0 0 0 1 11 (147462999701127) true).map Grid.toRows)
private def box19941_10_gram240_right : Option (Grid 12) := box19941_10_gram240_rightRows.map Grid.ofRows
private theorem box19941_10_gram240_right_eq : splitChild? row19941Orientation.signs box19941_10_gram240_run0 0 0 1 11 (147462999701127) true = box19941_10_gram240_right := by decide +kernel

private def box19941_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram240_left.bind (run row19941Orientation.signs 32 0x917471929172976272919761926172619231612061b960b9b6a7b974a67491749074906264b1b6919081b671937192719761b741904174bab6a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab051b741))).map Grid.toRows)
private def box19941_10_gram241_run0 : Option (Grid 12) := box19941_10_gram241_run0Rows.map Grid.ofRows
private theorem box19941_10_gram241_run0_eq : (box19941_10_gram240_left.bind (run row19941Orientation.signs 32 0x917471929172976272919761926172619231612061b960b9b6a7b974a67491749074906264b1b6919081b671937192719761b741904174bab6a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab051b741)) = box19941_10_gram241_run0 := by decide +kernel

private def box19941_10_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram241_run0.bind (run row19941Orientation.signs 13 0x917471929172976272919761926172619231612061b960b9b6a7))).map Grid.toRows)
private def box19941_10_gram241_run32 : Option (Grid 12) := box19941_10_gram241_run32Rows.map Grid.ofRows
private theorem box19941_10_gram241_run32_eq : (box19941_10_gram241_run0.bind (run row19941Orientation.signs 13 0x917471929172976272919761926172619231612061b960b9b6a7)) = box19941_10_gram241_run32 := by decide +kernel

private theorem box19941_10_gram241_run : box19941_10_gram240_left.bind (run row19941Orientation.signs 45 0x917471929172976272919761926172619231612061b960b9b6a7b974a67491749074906264b1b6919081b671937192719761b741904174bab6a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab051b741) = box19941_10_gram241_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x917471929172976272919761926172619231612061b960b9b6a7b974a67491749074906264b1b6919081b671937192719761b741904174bab6a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab051b741 box19941_10_gram241_run0_eq (box19941_10_gram241_run32_eq)

def box19941_10_gram241 : Tree 12 := .close 45 0x917471929172976272919761926172619231612061b960b9b6a7b974a67491749074906264b1b6919081b671937192719761b741904174bab6a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab051b741
private theorem box19941_10_gram241_checked : box19941_10_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram240_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram241_run (by decide +kernel)

private def box19941_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram240_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram242_run0 : Option (Grid 12) := box19941_10_gram242_run0Rows.map Grid.ofRows
private theorem box19941_10_gram242_run0_eq : (box19941_10_gram240_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram242_run0 := by decide +kernel

private theorem box19941_10_gram242_run : box19941_10_gram240_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram242_run0 :=
  box19941_10_gram242_run0_eq

def box19941_10_gram242 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram242_checked : box19941_10_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram242_run (by decide +kernel)

def box19941_10_gram240 : Tree 12 := .split 1 0x74ba 1 11 (147462999701127) box19941_10_gram241 box19941_10_gram242
private theorem box19941_10_gram240_checked : box19941_10_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram240_run box19941_10_gram240_left_eq box19941_10_gram240_right_eq box19941_10_gram241_checked box19941_10_gram242_checked

private def box19941_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram239_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_10_gram243_run0 : Option (Grid 12) := box19941_10_gram243_run0Rows.map Grid.ofRows
private theorem box19941_10_gram243_run0_eq : (box19941_10_gram239_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0)) = box19941_10_gram243_run0 := by decide +kernel

private theorem box19941_10_gram243_run : box19941_10_gram239_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0) = box19941_10_gram243_run0 :=
  box19941_10_gram243_run0_eq

def box19941_10_gram243 : Tree 12 := .close 16 0xb198b19797b4b9749174b7839783874174ba84b993b8b7a4b974b783874184b0
private theorem box19941_10_gram243_checked : box19941_10_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram243_run (by decide +kernel)

def box19941_10_gram239 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (159110724029403) box19941_10_gram240 box19941_10_gram243
private theorem box19941_10_gram239_checked : box19941_10_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram238_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram239_run box19941_10_gram239_left_eq box19941_10_gram239_right_eq box19941_10_gram240_checked box19941_10_gram243_checked

private def box19941_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram238_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_10_gram244_run0 : Option (Grid 12) := box19941_10_gram244_run0Rows.map Grid.ofRows
private theorem box19941_10_gram244_run0_eq : (box19941_10_gram238_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_10_gram244_run0 := by decide +kernel

private theorem box19941_10_gram244_run : box19941_10_gram238_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_10_gram244_run0 :=
  box19941_10_gram244_run0_eq

private def box19941_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram244_run0 0 0 1 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram244_left : Option (Grid 12) := box19941_10_gram244_leftRows.map Grid.ofRows
private theorem box19941_10_gram244_left_eq : splitChild? row19941Orientation.signs box19941_10_gram244_run0 0 0 1 11 (159110724029403) false = box19941_10_gram244_left := by decide +kernel

private def box19941_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram244_run0 0 0 1 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram244_right : Option (Grid 12) := box19941_10_gram244_rightRows.map Grid.ofRows
private theorem box19941_10_gram244_right_eq : splitChild? row19941Orientation.signs box19941_10_gram244_run0 0 0 1 11 (159110724029403) true = box19941_10_gram244_right := by decide +kernel

private def box19941_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram244_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721))).map Grid.toRows)
private def box19941_10_gram245_run0 : Option (Grid 12) := box19941_10_gram245_run0Rows.map Grid.ofRows
private theorem box19941_10_gram245_run0_eq : (box19941_10_gram244_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721)) = box19941_10_gram245_run0 := by decide +kernel

private theorem box19941_10_gram245_run : box19941_10_gram244_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721) = box19941_10_gram245_run0 :=
  box19941_10_gram245_run0_eq

private def box19941_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram245_run0 0 0 4 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram245_left : Option (Grid 12) := box19941_10_gram245_leftRows.map Grid.ofRows
private theorem box19941_10_gram245_left_eq : splitChild? row19941Orientation.signs box19941_10_gram245_run0 0 0 4 11 (159110724029403) false = box19941_10_gram245_left := by decide +kernel

private def box19941_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram245_run0 0 0 4 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram245_right : Option (Grid 12) := box19941_10_gram245_rightRows.map Grid.ofRows
private theorem box19941_10_gram245_right_eq : splitChild? row19941Orientation.signs box19941_10_gram245_run0 0 0 4 11 (159110724029403) true = box19941_10_gram245_right := by decide +kernel

private def box19941_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram245_left.bind (run row19941Orientation.signs 32 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3906261526532639193719271b7419041973174ba93b864a76194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_10_gram246_run0 : Option (Grid 12) := box19941_10_gram246_run0Rows.map Grid.ofRows
private theorem box19941_10_gram246_run0_eq : (box19941_10_gram245_left.bind (run row19941Orientation.signs 32 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3906261526532639193719271b7419041973174ba93b864a76194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741)) = box19941_10_gram246_run0 := by decide +kernel

private def box19941_10_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram246_run0.bind (run row19941Orientation.signs 23 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3))).map Grid.toRows)
private def box19941_10_gram246_run32 : Option (Grid 12) := box19941_10_gram246_run32Rows.map Grid.ofRows
private theorem box19941_10_gram246_run32_eq : (box19941_10_gram246_run0.bind (run row19941Orientation.signs 23 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3)) = box19941_10_gram246_run32 := by decide +kernel

private theorem box19941_10_gram246_run : box19941_10_gram245_left.bind (run row19941Orientation.signs 55 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3906261526532639193719271b7419041973174ba93b864a76194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741) = box19941_10_gram246_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3906261526532639193719271b7419041973174ba93b864a76194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741 box19941_10_gram246_run0_eq (box19941_10_gram246_run32_eq)

def box19941_10_gram246 : Tree 12 := .close 55 0x7163615363b271926372b3625362b63263917291974021303210b6a772962196b7a461947094a6749174907492b3906261526532639193719271b7419041973174ba93b864a76194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741
private theorem box19941_10_gram246_checked : box19941_10_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram246_run (by decide +kernel)

private def box19941_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram245_right.bind (run row19941Orientation.signs 17 0x974174ba91b8b194b97491749783b741874174ba93b8b7a4b974b74174bab74184b0))).map Grid.toRows)
private def box19941_10_gram247_run0 : Option (Grid 12) := box19941_10_gram247_run0Rows.map Grid.ofRows
private theorem box19941_10_gram247_run0_eq : (box19941_10_gram245_right.bind (run row19941Orientation.signs 17 0x974174ba91b8b194b97491749783b741874174ba93b8b7a4b974b74174bab74184b0)) = box19941_10_gram247_run0 := by decide +kernel

private theorem box19941_10_gram247_run : box19941_10_gram245_right.bind (run row19941Orientation.signs 17 0x974174ba91b8b194b97491749783b741874174ba93b8b7a4b974b74174bab74184b0) = box19941_10_gram247_run0 :=
  box19941_10_gram247_run0_eq

def box19941_10_gram247 : Tree 12 := .close 17 0x974174ba91b8b194b97491749783b741874174ba93b8b7a4b974b74174bab74184b0
private theorem box19941_10_gram247_checked : box19941_10_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram247_run (by decide +kernel)

def box19941_10_gram245 : Tree 12 := .split 4 0x81b074bab051b721 4 11 (159110724029403) box19941_10_gram246 box19941_10_gram247
private theorem box19941_10_gram245_checked : box19941_10_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram245_run box19941_10_gram245_left_eq box19941_10_gram245_right_eq box19941_10_gram246_checked box19941_10_gram247_checked

private def box19941_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram244_right.bind (run row19941Orientation.signs 16 0x81b2b081b730821081b2b0817081821074ba87b382b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_10_gram248_run0 : Option (Grid 12) := box19941_10_gram248_run0Rows.map Grid.ofRows
private theorem box19941_10_gram248_run0_eq : (box19941_10_gram244_right.bind (run row19941Orientation.signs 16 0x81b2b081b730821081b2b0817081821074ba87b382b381b3b253b351b051b731)) = box19941_10_gram248_run0 := by decide +kernel

private theorem box19941_10_gram248_run : box19941_10_gram244_right.bind (run row19941Orientation.signs 16 0x81b2b081b730821081b2b0817081821074ba87b382b381b3b253b351b051b731) = box19941_10_gram248_run0 :=
  box19941_10_gram248_run0_eq

private def box19941_10_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram248_run0 0 0 4 11 (159110724029403) false).map Grid.toRows)
private def box19941_10_gram248_left : Option (Grid 12) := box19941_10_gram248_leftRows.map Grid.ofRows
private theorem box19941_10_gram248_left_eq : splitChild? row19941Orientation.signs box19941_10_gram248_run0 0 0 4 11 (159110724029403) false = box19941_10_gram248_left := by decide +kernel

private def box19941_10_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram248_run0 0 0 4 11 (159110724029403) true).map Grid.toRows)
private def box19941_10_gram248_right : Option (Grid 12) := box19941_10_gram248_rightRows.map Grid.ofRows
private theorem box19941_10_gram248_right_eq : splitChild? row19941Orientation.signs box19941_10_gram248_run0 0 0 4 11 (159110724029403) true = box19941_10_gram248_right := by decide +kernel

private def box19941_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram248_left.bind (run row19941Orientation.signs 13 0xa5b3a3b77081b73081b2708182b381b3b253b3414351a5b454b1))).map Grid.toRows)
private def box19941_10_gram249_run0 : Option (Grid 12) := box19941_10_gram249_run0Rows.map Grid.ofRows
private theorem box19941_10_gram249_run0_eq : (box19941_10_gram248_left.bind (run row19941Orientation.signs 13 0xa5b3a3b77081b73081b2708182b381b3b253b3414351a5b454b1)) = box19941_10_gram249_run0 := by decide +kernel

private theorem box19941_10_gram249_run : box19941_10_gram248_left.bind (run row19941Orientation.signs 13 0xa5b3a3b77081b73081b2708182b381b3b253b3414351a5b454b1) = box19941_10_gram249_run0 :=
  box19941_10_gram249_run0_eq

private def box19941_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram249_run0 0 0 1 11 (182465252328023) false).map Grid.toRows)
private def box19941_10_gram249_left : Option (Grid 12) := box19941_10_gram249_leftRows.map Grid.ofRows
private theorem box19941_10_gram249_left_eq : splitChild? row19941Orientation.signs box19941_10_gram249_run0 0 0 1 11 (182465252328023) false = box19941_10_gram249_left := by decide +kernel

private def box19941_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram249_run0 0 0 1 11 (182465252328023) true).map Grid.toRows)
private def box19941_10_gram249_right : Option (Grid 12) := box19941_10_gram249_rightRows.map Grid.ofRows
private theorem box19941_10_gram249_right_eq : splitChild? row19941Orientation.signs box19941_10_gram249_run0 0 0 1 11 (182465252328023) true = box19941_10_gram249_right := by decide +kernel

private def box19941_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram249_left.bind (run row19941Orientation.signs 26 0xb632b34163b0b6a760b3b683a653b2536052b632653250b16381b081b671435132b081b0b7306120605254b180b150b1b081b051))).map Grid.toRows)
private def box19941_10_gram250_run0 : Option (Grid 12) := box19941_10_gram250_run0Rows.map Grid.ofRows
private theorem box19941_10_gram250_run0_eq : (box19941_10_gram249_left.bind (run row19941Orientation.signs 26 0xb632b34163b0b6a760b3b683a653b2536052b632653250b16381b081b671435132b081b0b7306120605254b180b150b1b081b051)) = box19941_10_gram250_run0 := by decide +kernel

private theorem box19941_10_gram250_run : box19941_10_gram249_left.bind (run row19941Orientation.signs 26 0xb632b34163b0b6a760b3b683a653b2536052b632653250b16381b081b671435132b081b0b7306120605254b180b150b1b081b051) = box19941_10_gram250_run0 :=
  box19941_10_gram250_run0_eq

def box19941_10_gram250 : Tree 12 := .close 26 0xb632b34163b0b6a760b3b683a653b2536052b632653250b16381b081b671435132b081b0b7306120605254b180b150b1b081b051
private theorem box19941_10_gram250_checked : box19941_10_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram249_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram250_run (by decide +kernel)

private def box19941_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram249_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram251_run0 : Option (Grid 12) := box19941_10_gram251_run0Rows.map Grid.ofRows
private theorem box19941_10_gram251_run0_eq : (box19941_10_gram249_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram251_run0 := by decide +kernel

private theorem box19941_10_gram251_run : box19941_10_gram249_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram251_run0 :=
  box19941_10_gram251_run0_eq

def box19941_10_gram251 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram251_checked : box19941_10_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram251_run (by decide +kernel)

def box19941_10_gram249 : Tree 12 := .split 13 0xa5b3a3b77081b73081b2708182b381b3b253b3414351a5b454b1 1 11 (182465252328023) box19941_10_gram250 box19941_10_gram251
private theorem box19941_10_gram249_checked : box19941_10_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram249_run box19941_10_gram249_left_eq box19941_10_gram249_right_eq box19941_10_gram250_checked box19941_10_gram251_checked

private def box19941_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram248_right.bind (run row19941Orientation.signs 18 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba70814081874184b0))).map Grid.toRows)
private def box19941_10_gram252_run0 : Option (Grid 12) := box19941_10_gram252_run0Rows.map Grid.ofRows
private theorem box19941_10_gram252_run0_eq : (box19941_10_gram248_right.bind (run row19941Orientation.signs 18 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba70814081874184b0)) = box19941_10_gram252_run0 := by decide +kernel

private theorem box19941_10_gram252_run : box19941_10_gram248_right.bind (run row19941Orientation.signs 18 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba70814081874184b0) = box19941_10_gram252_run0 :=
  box19941_10_gram252_run0_eq

def box19941_10_gram252 : Tree 12 := .close 18 0x41b8849787949784874184b074bab7a474814081874184b0b73074ba70814081874184b0
private theorem box19941_10_gram252_checked : box19941_10_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram252_run (by decide +kernel)

def box19941_10_gram248 : Tree 12 := .split 16 0x81b2b081b730821081b2b0817081821074ba87b382b381b3b253b351b051b731 4 11 (159110724029403) box19941_10_gram249 box19941_10_gram252
private theorem box19941_10_gram248_checked : box19941_10_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram248_run box19941_10_gram248_left_eq box19941_10_gram248_right_eq box19941_10_gram249_checked box19941_10_gram252_checked

def box19941_10_gram244 : Tree 12 := .split 1 0xb253 1 11 (159110724029403) box19941_10_gram245 box19941_10_gram248
private theorem box19941_10_gram244_checked : box19941_10_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram238_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram244_run box19941_10_gram244_left_eq box19941_10_gram244_right_eq box19941_10_gram245_checked box19941_10_gram248_checked

def box19941_10_gram238 : Tree 12 := .split 0 0x0 3 11 (-81076862121096) box19941_10_gram239 box19941_10_gram244
private theorem box19941_10_gram238_checked : box19941_10_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram238_run box19941_10_gram238_left_eq box19941_10_gram238_right_eq box19941_10_gram239_checked box19941_10_gram244_checked

def box19941_10_gram206 : Tree 12 := .split 23 0x657163206120605275326032502182302130321072536153215321306320321021532130321021536052b3515021 4 11 (112401667432164) box19941_10_gram207 box19941_10_gram238
theorem box19941_10_gram206_checked : box19941_10_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram206_run box19941_10_gram206_left_eq box19941_10_gram206_right_eq box19941_10_gram207_checked box19941_10_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
