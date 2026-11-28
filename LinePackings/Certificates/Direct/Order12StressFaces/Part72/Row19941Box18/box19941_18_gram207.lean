module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram206_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_18_gram207_run0 : Option (Grid 12) := box19941_18_gram207_run0Rows.map Grid.ofRows
private theorem box19941_18_gram207_run0_eq : (box19941_18_gram206_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_18_gram207_run0 := by decide +kernel

private theorem box19941_18_gram207_run : box19941_18_gram206_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_18_gram207_run0 :=
  box19941_18_gram207_run0_eq

private def box19941_18_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram207_run0 0 0 3 11 (-92309950884087) false).map Grid.toRows)
private def box19941_18_gram207_left : Option (Grid 12) := box19941_18_gram207_leftRows.map Grid.ofRows
private theorem box19941_18_gram207_left_eq : splitChild? row19941Orientation.signs box19941_18_gram207_run0 0 0 3 11 (-92309950884087) false = box19941_18_gram207_left := by decide +kernel

private def box19941_18_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram207_run0 0 0 3 11 (-92309950884087) true).map Grid.toRows)
private def box19941_18_gram207_right : Option (Grid 12) := box19941_18_gram207_rightRows.map Grid.ofRows
private theorem box19941_18_gram207_right_eq : splitChild? row19941Orientation.signs box19941_18_gram207_run0 0 0 3 11 (-92309950884087) true = box19941_18_gram207_right := by decide +kernel

private def box19941_18_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram207_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_18_gram208_run0 : Option (Grid 12) := box19941_18_gram208_run0Rows.map Grid.ofRows
private theorem box19941_18_gram208_run0_eq : (box19941_18_gram207_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_18_gram208_run0 := by decide +kernel

private theorem box19941_18_gram208_run : box19941_18_gram207_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_18_gram208_run0 :=
  box19941_18_gram208_run0_eq

private def box19941_18_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram208_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram208_left : Option (Grid 12) := box19941_18_gram208_leftRows.map Grid.ofRows
private theorem box19941_18_gram208_left_eq : splitChild? row19941Orientation.signs box19941_18_gram208_run0 0 0 4 11 (46314921535971) false = box19941_18_gram208_left := by decide +kernel

private def box19941_18_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram208_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram208_right : Option (Grid 12) := box19941_18_gram208_rightRows.map Grid.ofRows
private theorem box19941_18_gram208_right_eq : splitChild? row19941Orientation.signs box19941_18_gram208_run0 0 0 4 11 (46314921535971) true = box19941_18_gram208_right := by decide +kernel

private def box19941_18_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram208_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_18_gram209_run0 : Option (Grid 12) := box19941_18_gram209_run0Rows.map Grid.ofRows
private theorem box19941_18_gram209_run0_eq : (box19941_18_gram208_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_18_gram209_run0 := by decide +kernel

private theorem box19941_18_gram209_run : box19941_18_gram208_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_18_gram209_run0 :=
  box19941_18_gram209_run0_eq

private def box19941_18_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram209_run0 0 0 1 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram209_left : Option (Grid 12) := box19941_18_gram209_leftRows.map Grid.ofRows
private theorem box19941_18_gram209_left_eq : splitChild? row19941Orientation.signs box19941_18_gram209_run0 0 0 1 11 (80811193547057) false = box19941_18_gram209_left := by decide +kernel

private def box19941_18_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram209_run0 0 0 1 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram209_right : Option (Grid 12) := box19941_18_gram209_rightRows.map Grid.ofRows
private theorem box19941_18_gram209_right_eq : splitChild? row19941Orientation.signs box19941_18_gram209_run0 0 0 1 11 (80811193547057) true = box19941_18_gram209_right := by decide +kernel

private def box19941_18_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram209_left.bind (run row19941Orientation.signs 7 0x53b1b15353b1534154b354b143b1))).map Grid.toRows)
private def box19941_18_gram210_run0 : Option (Grid 12) := box19941_18_gram210_run0Rows.map Grid.ofRows
private theorem box19941_18_gram210_run0_eq : (box19941_18_gram209_left.bind (run row19941Orientation.signs 7 0x53b1b15353b1534154b354b143b1)) = box19941_18_gram210_run0 := by decide +kernel

private theorem box19941_18_gram210_run : box19941_18_gram209_left.bind (run row19941Orientation.signs 7 0x53b1b15353b1534154b354b143b1) = box19941_18_gram210_run0 :=
  box19941_18_gram210_run0_eq

def box19941_18_gram210 : Tree 12 := .close 7 0x53b1b15353b1534154b354b143b1
private theorem box19941_18_gram210_checked : box19941_18_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram210_run (by decide +kernel)

private def box19941_18_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram209_right.bind (run row19941Orientation.signs 14 0x70b4743070b4a043a341b0417431403165714351a1b454b1b051b731))).map Grid.toRows)
private def box19941_18_gram211_run0 : Option (Grid 12) := box19941_18_gram211_run0Rows.map Grid.ofRows
private theorem box19941_18_gram211_run0_eq : (box19941_18_gram209_right.bind (run row19941Orientation.signs 14 0x70b4743070b4a043a341b0417431403165714351a1b454b1b051b731)) = box19941_18_gram211_run0 := by decide +kernel

private theorem box19941_18_gram211_run : box19941_18_gram209_right.bind (run row19941Orientation.signs 14 0x70b4743070b4a043a341b0417431403165714351a1b454b1b051b731) = box19941_18_gram211_run0 :=
  box19941_18_gram211_run0_eq

private def box19941_18_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram211_run0 0 0 3 11 (-103808708221116) false).map Grid.toRows)
private def box19941_18_gram211_left : Option (Grid 12) := box19941_18_gram211_leftRows.map Grid.ofRows
private theorem box19941_18_gram211_left_eq : splitChild? row19941Orientation.signs box19941_18_gram211_run0 0 0 3 11 (-103808708221116) false = box19941_18_gram211_left := by decide +kernel

private def box19941_18_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram211_run0 0 0 3 11 (-103808708221116) true).map Grid.toRows)
private def box19941_18_gram211_right : Option (Grid 12) := box19941_18_gram211_rightRows.map Grid.ofRows
private theorem box19941_18_gram211_right_eq : splitChild? row19941Orientation.signs box19941_18_gram211_run0 0 0 3 11 (-103808708221116) true = box19941_18_gram211_right := by decide +kernel

private def box19941_18_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram211_left.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b064b0a630b6a780a360526532a5b150b1a051b730a6306320a1b5a5b3a0b3b07360526532a5b1a0b150b14031632043baa8b3a1b370b3b7a3b073605250b1b730))).map Grid.toRows)
private def box19941_18_gram212_run0 : Option (Grid 12) := box19941_18_gram212_run0Rows.map Grid.ofRows
private theorem box19941_18_gram212_run0_eq : (box19941_18_gram211_left.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b064b0a630b6a780a360526532a5b150b1a051b730a6306320a1b5a5b3a0b3b07360526532a5b1a0b150b14031632043baa8b3a1b370b3b7a3b073605250b1b730)) = box19941_18_gram212_run0 := by decide +kernel

private def box19941_18_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram212_run0.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b0))).map Grid.toRows)
private def box19941_18_gram212_run32 : Option (Grid 12) := box19941_18_gram212_run32Rows.map Grid.ofRows
private theorem box19941_18_gram212_run32_eq : (box19941_18_gram212_run0.bind (run row19941Orientation.signs 32 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b0)) = box19941_18_gram212_run32 := by decide +kernel

private def box19941_18_gram212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram212_run32.bind (run row19941Orientation.signs 1 0xb6a3))).map Grid.toRows)
private def box19941_18_gram212_run64 : Option (Grid 12) := box19941_18_gram212_run64Rows.map Grid.ofRows
private theorem box19941_18_gram212_run64_eq : (box19941_18_gram212_run32.bind (run row19941Orientation.signs 1 0xb6a3)) = box19941_18_gram212_run64 := by decide +kernel

private theorem box19941_18_gram212_run : box19941_18_gram211_left.bind (run row19941Orientation.signs 65 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b064b0a630b6a780a360526532a5b150b1a051b730a6306320a1b5a5b3a0b3b07360526532a5b1a0b150b14031632043baa8b3a1b370b3b7a3b073605250b1b730) = box19941_18_gram212_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b064b0a630b6a780a360526532a5b150b1a051b730a6306320a1b5a5b3a0b3b07360526532a5b1a0b150b14031632043baa8b3a1b370b3b7a3b073605250b1b730 box19941_18_gram212_run0_eq (run_from_eq row19941Orientation.signs 32 1 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b0 box19941_18_gram212_run32_eq (box19941_18_gram212_run64_eq))

def box19941_18_gram212 : Tree 12 := .close 65 0xb6a3b653a65353626532a34163b043b0321053b621b5b265b054b6a3b2a3b0a3a263a063b653a65350626052653263b0b63060b464b0b680b6a7869480a3a05184b064b0a630b6a780a360526532a5b150b1a051b730a6306320a1b5a5b3a0b3b07360526532a5b1a0b150b14031632043baa8b3a1b370b3b7a3b073605250b1b730
private theorem box19941_18_gram212_checked : box19941_18_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram212_run (by decide +kernel)

private def box19941_18_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram211_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_18_gram213_run0 : Option (Grid 12) := box19941_18_gram213_run0Rows.map Grid.ofRows
private theorem box19941_18_gram213_run0_eq : (box19941_18_gram211_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_18_gram213_run0 := by decide +kernel

private theorem box19941_18_gram213_run : box19941_18_gram211_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_18_gram213_run0 :=
  box19941_18_gram213_run0_eq

def box19941_18_gram213 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_18_gram213_checked : box19941_18_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram213_run (by decide +kernel)

def box19941_18_gram211 : Tree 12 := .split 14 0x70b4743070b4a043a341b0417431403165714351a1b454b1b051b731 3 11 (-103808708221116) box19941_18_gram212 box19941_18_gram213
private theorem box19941_18_gram211_checked : box19941_18_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram209_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram211_run box19941_18_gram211_left_eq box19941_18_gram211_right_eq box19941_18_gram212_checked box19941_18_gram213_checked

def box19941_18_gram209 : Tree 12 := .split 1 0x43ba 1 11 (80811193547057) box19941_18_gram210 box19941_18_gram211
private theorem box19941_18_gram209_checked : box19941_18_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram209_run box19941_18_gram209_left_eq box19941_18_gram209_right_eq box19941_18_gram210_checked box19941_18_gram211_checked

private def box19941_18_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram208_right.bind (run row19941Orientation.signs 3 0x7430435154b1))).map Grid.toRows)
private def box19941_18_gram214_run0 : Option (Grid 12) := box19941_18_gram214_run0Rows.map Grid.ofRows
private theorem box19941_18_gram214_run0_eq : (box19941_18_gram208_right.bind (run row19941Orientation.signs 3 0x7430435154b1)) = box19941_18_gram214_run0 := by decide +kernel

private theorem box19941_18_gram214_run : box19941_18_gram208_right.bind (run row19941Orientation.signs 3 0x7430435154b1) = box19941_18_gram214_run0 :=
  box19941_18_gram214_run0_eq

private def box19941_18_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram214_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram214_left : Option (Grid 12) := box19941_18_gram214_leftRows.map Grid.ofRows
private theorem box19941_18_gram214_left_eq : splitChild? row19941Orientation.signs box19941_18_gram214_run0 0 0 4 11 (57813678873000) false = box19941_18_gram214_left := by decide +kernel

private def box19941_18_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram214_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram214_right : Option (Grid 12) := box19941_18_gram214_rightRows.map Grid.ofRows
private theorem box19941_18_gram214_right_eq : splitChild? row19941Orientation.signs box19941_18_gram214_run0 0 0 4 11 (57813678873000) true = box19941_18_gram214_right := by decide +kernel

private def box19941_18_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram214_left.bind (run row19941Orientation.signs 11 0x75bab754743075baa5b3435143baa2b5a5b4a3b454b1))).map Grid.toRows)
private def box19941_18_gram215_run0 : Option (Grid 12) := box19941_18_gram215_run0Rows.map Grid.ofRows
private theorem box19941_18_gram215_run0_eq : (box19941_18_gram214_left.bind (run row19941Orientation.signs 11 0x75bab754743075baa5b3435143baa2b5a5b4a3b454b1)) = box19941_18_gram215_run0 := by decide +kernel

private theorem box19941_18_gram215_run : box19941_18_gram214_left.bind (run row19941Orientation.signs 11 0x75bab754743075baa5b3435143baa2b5a5b4a3b454b1) = box19941_18_gram215_run0 :=
  box19941_18_gram215_run0_eq

private def box19941_18_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram215_run0 0 0 1 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram215_left : Option (Grid 12) := box19941_18_gram215_leftRows.map Grid.ofRows
private theorem box19941_18_gram215_left_eq : splitChild? row19941Orientation.signs box19941_18_gram215_run0 0 0 1 11 (80811193547057) false = box19941_18_gram215_left := by decide +kernel

private def box19941_18_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram215_run0 0 0 1 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram215_right : Option (Grid 12) := box19941_18_gram215_rightRows.map Grid.ofRows
private theorem box19941_18_gram215_right_eq : splitChild? row19941Orientation.signs box19941_18_gram215_run0 0 0 1 11 (80811193547057) true = box19941_18_gram215_right := by decide +kernel

private def box19941_18_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram215_left.bind (run row19941Orientation.signs 11 0xb153536253b132506520531050b1b031b0737051b341))).map Grid.toRows)
private def box19941_18_gram216_run0 : Option (Grid 12) := box19941_18_gram216_run0Rows.map Grid.ofRows
private theorem box19941_18_gram216_run0_eq : (box19941_18_gram215_left.bind (run row19941Orientation.signs 11 0xb153536253b132506520531050b1b031b0737051b341)) = box19941_18_gram216_run0 := by decide +kernel

private theorem box19941_18_gram216_run : box19941_18_gram215_left.bind (run row19941Orientation.signs 11 0xb153536253b132506520531050b1b031b0737051b341) = box19941_18_gram216_run0 :=
  box19941_18_gram216_run0_eq

def box19941_18_gram216 : Tree 12 := .close 11 0xb153536253b132506520531050b1b031b0737051b341
private theorem box19941_18_gram216_checked : box19941_18_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram215_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram216_run (by decide +kernel)

private def box19941_18_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram215_right.bind (run row19941Orientation.signs 32 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a63250b14031b730632043ba70b3b073a653a2536052653250b1b341a341632075bab754b073605250b165714351705175ba74baa5b4a1b4b754b07354b1b0517051))).map Grid.toRows)
private def box19941_18_gram217_run0 : Option (Grid 12) := box19941_18_gram217_run0Rows.map Grid.ofRows
private theorem box19941_18_gram217_run0_eq : (box19941_18_gram215_right.bind (run row19941Orientation.signs 32 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a63250b14031b730632043ba70b3b073a653a2536052653250b1b341a341632075bab754b073605250b165714351705175ba74baa5b4a1b4b754b07354b1b0517051)) = box19941_18_gram217_run0 := by decide +kernel

private def box19941_18_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram217_run0.bind (run row19941Orientation.signs 17 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a632))).map Grid.toRows)
private def box19941_18_gram217_run32 : Option (Grid 12) := box19941_18_gram217_run32Rows.map Grid.ofRows
private theorem box19941_18_gram217_run32_eq : (box19941_18_gram217_run0.bind (run row19941Orientation.signs 17 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a632)) = box19941_18_gram217_run32 := by decide +kernel

private theorem box19941_18_gram217_run : box19941_18_gram215_right.bind (run row19941Orientation.signs 49 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a63250b14031b730632043ba70b3b073a653a2536052653250b1b341a341632075bab754b073605250b165714351705175ba74baa5b4a1b4b754b07354b1b0517051) = box19941_18_gram217_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a63250b14031b730632043ba70b3b073a653a2536052653250b1b341a341632075bab754b073605250b165714351705175ba74baa5b4a1b4b754b07354b1b0517051 box19941_18_gram217_run0_eq (box19941_18_gram217_run32_eq)

private def box19941_18_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram217_run32 0 0 3 11 (-105686797507628) false).map Grid.toRows)
private def box19941_18_gram217_left : Option (Grid 12) := box19941_18_gram217_leftRows.map Grid.ofRows
private theorem box19941_18_gram217_left_eq : splitChild? row19941Orientation.signs box19941_18_gram217_run32 0 0 3 11 (-105686797507628) false = box19941_18_gram217_left := by decide +kernel

private def box19941_18_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram217_run32 0 0 3 11 (-105686797507628) true).map Grid.toRows)
private def box19941_18_gram217_right : Option (Grid 12) := box19941_18_gram217_rightRows.map Grid.ofRows
private theorem box19941_18_gram217_right_eq : splitChild? row19941Orientation.signs box19941_18_gram217_run32 0 0 3 11 (-105686797507628) true = box19941_18_gram217_right := by decide +kernel

private def box19941_18_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram217_left.bind (run row19941Orientation.signs 32 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0b63060b4b65460526532a05164b0b680b6a76375869480736052653250b1403184b064b0b680b73043bab6a76375869487b380b370b3b073a653653264b0b730))).map Grid.toRows)
private def box19941_18_gram218_run0 : Option (Grid 12) := box19941_18_gram218_run0Rows.map Grid.ofRows
private theorem box19941_18_gram218_run0_eq : (box19941_18_gram217_left.bind (run row19941Orientation.signs 32 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0b63060b4b65460526532a05164b0b680b6a76375869480736052653250b1403184b064b0b680b73043bab6a76375869487b380b370b3b073a653653264b0b730)) = box19941_18_gram218_run0 := by decide +kernel

private def box19941_18_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram218_run0.bind (run row19941Orientation.signs 29 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0))).map Grid.toRows)
private def box19941_18_gram218_run32 : Option (Grid 12) := box19941_18_gram218_run32Rows.map Grid.ofRows
private theorem box19941_18_gram218_run32_eq : (box19941_18_gram218_run0.bind (run row19941Orientation.signs 29 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0)) = box19941_18_gram218_run32 := by decide +kernel

private theorem box19941_18_gram218_run : box19941_18_gram217_left.bind (run row19941Orientation.signs 61 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0b63060b4b65460526532a05164b0b680b6a76375869480736052653250b1403184b064b0b680b73043bab6a76375869487b380b370b3b073a653653264b0b730) = box19941_18_gram218_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0b63060b4b65460526532a05164b0b680b6a76375869480736052653250b1403184b064b0b680b73043bab6a76375869487b380b370b3b073a653653264b0b730 box19941_18_gram218_run0_eq (box19941_18_gram218_run32_eq)

def box19941_18_gram218 : Tree 12 := .close 61 0xb6a3b653a653536265325361a3b063b061b032a0b6305310a07661b4a0b460b450b4b054a6b3b6a3a263b063b653a65350626052653264b063b0b63060b4b65460526532a05164b0b680b6a76375869480736052653250b1403184b064b0b680b73043bab6a76375869487b380b370b3b073a653653264b0b730
private theorem box19941_18_gram218_checked : box19941_18_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram217_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram218_run (by decide +kernel)

private def box19941_18_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram217_right.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_18_gram219_run0 : Option (Grid 12) := box19941_18_gram219_run0Rows.map Grid.ofRows
private theorem box19941_18_gram219_run0_eq : (box19941_18_gram217_right.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_18_gram219_run0 := by decide +kernel

private theorem box19941_18_gram219_run : box19941_18_gram217_right.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_18_gram219_run0 :=
  box19941_18_gram219_run0_eq

def box19941_18_gram219 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_18_gram219_checked : box19941_18_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram219_run (by decide +kernel)

def box19941_18_gram217 : Tree 12 := .split 49 0x6375653263756532b671637565326375653261206375653284b06320b6a76052a63250b14031b730632043ba70b3b073a653a2536052653250b1b341a341632075bab754b073605250b165714351705175ba74baa5b4a1b4b754b07354b1b0517051 3 11 (-105686797507628) box19941_18_gram218 box19941_18_gram219
private theorem box19941_18_gram217_checked : box19941_18_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram217_run box19941_18_gram217_left_eq box19941_18_gram217_right_eq box19941_18_gram218_checked box19941_18_gram219_checked

def box19941_18_gram215 : Tree 12 := .split 11 0x75bab754743075baa5b3435143baa2b5a5b4a3b454b1 1 11 (80811193547057) box19941_18_gram216 box19941_18_gram217
private theorem box19941_18_gram215_checked : box19941_18_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram215_run box19941_18_gram215_left_eq box19941_18_gram215_right_eq box19941_18_gram216_checked box19941_18_gram217_checked

private def box19941_18_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram214_right.bind (run row19941Orientation.signs 25 0x74bab754b07365326571703175ba74ba71bab754705175ba74ba71bab75475ba74bab75475ba74bab75475baa5b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram220_run0 : Option (Grid 12) := box19941_18_gram220_run0Rows.map Grid.ofRows
private theorem box19941_18_gram220_run0_eq : (box19941_18_gram214_right.bind (run row19941Orientation.signs 25 0x74bab754b07365326571703175ba74ba71bab754705175ba74ba71bab75475ba74bab75475ba74bab75475baa5b4a1b454b1)) = box19941_18_gram220_run0 := by decide +kernel

private theorem box19941_18_gram220_run : box19941_18_gram214_right.bind (run row19941Orientation.signs 25 0x74bab754b07365326571703175ba74ba71bab754705175ba74ba71bab75475ba74bab75475ba74bab75475baa5b4a1b454b1) = box19941_18_gram220_run0 :=
  box19941_18_gram220_run0_eq

private def box19941_18_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram220_run0 0 0 1 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram220_left : Option (Grid 12) := box19941_18_gram220_leftRows.map Grid.ofRows
private theorem box19941_18_gram220_left_eq : splitChild? row19941Orientation.signs box19941_18_gram220_run0 0 0 1 11 (80811193547057) false = box19941_18_gram220_left := by decide +kernel

private def box19941_18_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram220_run0 0 0 1 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram220_right : Option (Grid 12) := box19941_18_gram220_rightRows.map Grid.ofRows
private theorem box19941_18_gram220_right_eq : splitChild? row19941Orientation.signs box19941_18_gram220_run0 0 0 1 11 (80811193547057) true = box19941_18_gram220_right := by decide +kernel

private def box19941_18_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram220_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031))).map Grid.toRows)
private def box19941_18_gram221_run0 : Option (Grid 12) := box19941_18_gram221_run0Rows.map Grid.ofRows
private theorem box19941_18_gram221_run0_eq : (box19941_18_gram220_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031)) = box19941_18_gram221_run0 := by decide +kernel

private theorem box19941_18_gram221_run : box19941_18_gram220_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031) = box19941_18_gram221_run0 :=
  box19941_18_gram221_run0_eq

def box19941_18_gram221 : Tree 12 := .close 9 0xb153536253b13250b310531050b1b051b031
private theorem box19941_18_gram221_checked : box19941_18_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram221_run (by decide +kernel)

private def box19941_18_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram220_right.bind (run row19941Orientation.signs 32 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074bab6a7a6756375b754a6536052653250b140b174ba6375b754b0736532b3416375a3b4653275b143714351632075ba74ba71baa5b4a1b4b754605254b150b1b051))).map Grid.toRows)
private def box19941_18_gram222_run0 : Option (Grid 12) := box19941_18_gram222_run0Rows.map Grid.ofRows
private theorem box19941_18_gram222_run0_eq : (box19941_18_gram220_right.bind (run row19941Orientation.signs 32 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074bab6a7a6756375b754a6536052653250b140b174ba6375b754b0736532b3416375a3b4653275b143714351632075ba74ba71baa5b4a1b4b754605254b150b1b051)) = box19941_18_gram222_run0 := by decide +kernel

private def box19941_18_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram222_run0.bind (run row19941Orientation.signs 19 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074ba))).map Grid.toRows)
private def box19941_18_gram222_run32 : Option (Grid 12) := box19941_18_gram222_run32Rows.map Grid.ofRows
private theorem box19941_18_gram222_run32_eq : (box19941_18_gram222_run0.bind (run row19941Orientation.signs 19 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074ba)) = box19941_18_gram222_run32 := by decide +kernel

private theorem box19941_18_gram222_run : box19941_18_gram220_right.bind (run row19941Orientation.signs 51 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074bab6a7a6756375b754a6536052653250b140b174ba6375b754b0736532b3416375a3b4653275b143714351632075ba74ba71baa5b4a1b4b754605254b150b1b051) = box19941_18_gram222_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074bab6a7a6756375b754a6536052653250b140b174ba6375b754b0736532b3416375a3b4653275b143714351632075ba74ba71baa5b4a1b4b754605254b150b1b051 box19941_18_gram222_run0_eq (box19941_18_gram222_run32_eq)

def box19941_18_gram222 : Tree 12 := .close 51 0x605265b1b6a161ba61a5a675b65350626152653263b0b6a761b460b4b754b654653264b074bab6a7a6756375b754a6536052653250b140b174ba6375b754b0736532b3416375a3b4653275b143714351632075ba74ba71baa5b4a1b4b754605254b150b1b051
private theorem box19941_18_gram222_checked : box19941_18_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram222_run (by decide +kernel)

def box19941_18_gram220 : Tree 12 := .split 25 0x74bab754b07365326571703175ba74ba71bab754705175ba74ba71bab75475ba74bab75475ba74bab75475baa5b4a1b454b1 1 11 (80811193547057) box19941_18_gram221 box19941_18_gram222
private theorem box19941_18_gram220_checked : box19941_18_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram220_run box19941_18_gram220_left_eq box19941_18_gram220_right_eq box19941_18_gram221_checked box19941_18_gram222_checked

def box19941_18_gram214 : Tree 12 := .split 3 0x7430435154b1 4 11 (57813678873000) box19941_18_gram215 box19941_18_gram220
private theorem box19941_18_gram214_checked : box19941_18_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram214_run box19941_18_gram214_left_eq box19941_18_gram214_right_eq box19941_18_gram215_checked box19941_18_gram220_checked

def box19941_18_gram208 : Tree 12 := .split 1 0xb731 4 11 (46314921535971) box19941_18_gram209 box19941_18_gram214
private theorem box19941_18_gram208_checked : box19941_18_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram208_run box19941_18_gram208_left_eq box19941_18_gram208_right_eq box19941_18_gram209_checked box19941_18_gram214_checked

private def box19941_18_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram207_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231))).map Grid.toRows)
private def box19941_18_gram223_run0 : Option (Grid 12) := box19941_18_gram223_run0Rows.map Grid.ofRows
private theorem box19941_18_gram223_run0_eq : (box19941_18_gram207_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231)) = box19941_18_gram223_run0 := by decide +kernel

private theorem box19941_18_gram223_run : box19941_18_gram207_right.bind (run row19941Orientation.signs 4 0x21b3b25353b1b231) = box19941_18_gram223_run0 :=
  box19941_18_gram223_run0_eq

def box19941_18_gram223 : Tree 12 := .close 4 0x21b3b25353b1b231
private theorem box19941_18_gram223_checked : box19941_18_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram207_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram223_run (by decide +kernel)

def box19941_18_gram207 : Tree 12 := .split 1 0xb251 3 11 (-92309950884087) box19941_18_gram208 box19941_18_gram223
theorem box19941_18_gram207_checked : box19941_18_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram206_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram207_run box19941_18_gram207_left_eq box19941_18_gram207_right_eq box19941_18_gram208_checked box19941_18_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
