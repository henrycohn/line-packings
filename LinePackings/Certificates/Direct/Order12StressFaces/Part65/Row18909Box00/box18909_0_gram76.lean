module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram75_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_0_gram76_run0 : Option (Grid 12) := box18909_0_gram76_run0Rows.map Grid.ofRows
private theorem box18909_0_gram76_run0_eq : (box18909_0_gram75_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_0_gram76_run0 := by decide +kernel

private theorem box18909_0_gram76_run : box18909_0_gram75_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_0_gram76_run0 :=
  box18909_0_gram76_run0_eq

private def box18909_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram76_run0 0 0 3 9 (-61246738316794) false).map Grid.toRows)
private def box18909_0_gram76_left : Option (Grid 12) := box18909_0_gram76_leftRows.map Grid.ofRows
private theorem box18909_0_gram76_left_eq : splitChild? row18909Orientation.signs box18909_0_gram76_run0 0 0 3 9 (-61246738316794) false = box18909_0_gram76_left := by decide +kernel

private def box18909_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram76_run0 0 0 3 9 (-61246738316794) true).map Grid.toRows)
private def box18909_0_gram76_right : Option (Grid 12) := box18909_0_gram76_rightRows.map Grid.ofRows
private theorem box18909_0_gram76_right_eq : splitChild? row18909Orientation.signs box18909_0_gram76_run0 0 0 3 9 (-61246738316794) true = box18909_0_gram76_right := by decide +kernel

private def box18909_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram76_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_0_gram77_run0 : Option (Grid 12) := box18909_0_gram77_run0Rows.map Grid.ofRows
private theorem box18909_0_gram77_run0_eq : (box18909_0_gram76_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_0_gram77_run0 := by decide +kernel

private theorem box18909_0_gram77_run : box18909_0_gram76_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_0_gram77_run0 :=
  box18909_0_gram77_run0_eq

private def box18909_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram77_run0 0 0 5 9 (86131158558049) false).map Grid.toRows)
private def box18909_0_gram77_left : Option (Grid 12) := box18909_0_gram77_leftRows.map Grid.ofRows
private theorem box18909_0_gram77_left_eq : splitChild? row18909Orientation.signs box18909_0_gram77_run0 0 0 5 9 (86131158558049) false = box18909_0_gram77_left := by decide +kernel

private def box18909_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram77_run0 0 0 5 9 (86131158558049) true).map Grid.toRows)
private def box18909_0_gram77_right : Option (Grid 12) := box18909_0_gram77_rightRows.map Grid.ofRows
private theorem box18909_0_gram77_right_eq : splitChild? row18909Orientation.signs box18909_0_gram77_run0 0 0 5 9 (86131158558049) true = box18909_0_gram77_right := by decide +kernel

private def box18909_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram77_left.bind (run row18909Orientation.signs 4 0x7253925375919051))).map Grid.toRows)
private def box18909_0_gram78_run0 : Option (Grid 12) := box18909_0_gram78_run0Rows.map Grid.ofRows
private theorem box18909_0_gram78_run0_eq : (box18909_0_gram77_left.bind (run row18909Orientation.signs 4 0x7253925375919051)) = box18909_0_gram78_run0 := by decide +kernel

private theorem box18909_0_gram78_run : box18909_0_gram77_left.bind (run row18909Orientation.signs 4 0x7253925375919051) = box18909_0_gram78_run0 :=
  box18909_0_gram78_run0_eq

private def box18909_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram78_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram78_left : Option (Grid 12) := box18909_0_gram78_leftRows.map Grid.ofRows
private theorem box18909_0_gram78_left_eq : splitChild? row18909Orientation.signs box18909_0_gram78_run0 0 0 1 9 (45967291342151) false = box18909_0_gram78_left := by decide +kernel

private def box18909_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram78_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram78_right : Option (Grid 12) := box18909_0_gram78_rightRows.map Grid.ofRows
private theorem box18909_0_gram78_right_eq : splitChild? row18909Orientation.signs box18909_0_gram78_run0 0 0 1 9 (45967291342151) true = box18909_0_gram78_right := by decide +kernel

private def box18909_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram78_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a195a9714231a4514251a1956194549172919251))).map Grid.toRows)
private def box18909_0_gram79_run0 : Option (Grid 12) := box18909_0_gram79_run0Rows.map Grid.ofRows
private theorem box18909_0_gram79_run0_eq : (box18909_0_gram78_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a195a9714231a4514251a1956194549172919251)) = box18909_0_gram79_run0 := by decide +kernel

private theorem box18909_0_gram79_run : box18909_0_gram78_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a195a9714231a4514251a1956194549172919251) = box18909_0_gram79_run0 :=
  box18909_0_gram79_run0_eq

private def box18909_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram79_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram79_left : Option (Grid 12) := box18909_0_gram79_leftRows.map Grid.ofRows
private theorem box18909_0_gram79_left_eq : splitChild? row18909Orientation.signs box18909_0_gram79_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram79_left := by decide +kernel

private def box18909_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram79_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram79_right : Option (Grid 12) := box18909_0_gram79_rightRows.map Grid.ofRows
private theorem box18909_0_gram79_right_eq : splitChild? row18909Orientation.signs box18909_0_gram79_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram79_right := by decide +kernel

private def box18909_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram79_left.bind (run row18909Orientation.signs 32 0x42966472429664727691a671429664726172769142966172769164916395617276916152a052653292a172a17491a391a291a9716390a39763977293719343919031))).map Grid.toRows)
private def box18909_0_gram80_run0 : Option (Grid 12) := box18909_0_gram80_run0Rows.map Grid.ofRows
private theorem box18909_0_gram80_run0_eq : (box18909_0_gram79_left.bind (run row18909Orientation.signs 32 0x42966472429664727691a671429664726172769142966172769164916395617276916152a052653292a172a17491a391a291a9716390a39763977293719343919031)) = box18909_0_gram80_run0 := by decide +kernel

private def box18909_0_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram80_run0.bind (run row18909Orientation.signs 1 0x4296))).map Grid.toRows)
private def box18909_0_gram80_run32 : Option (Grid 12) := box18909_0_gram80_run32Rows.map Grid.ofRows
private theorem box18909_0_gram80_run32_eq : (box18909_0_gram80_run0.bind (run row18909Orientation.signs 1 0x4296)) = box18909_0_gram80_run32 := by decide +kernel

private theorem box18909_0_gram80_run : box18909_0_gram79_left.bind (run row18909Orientation.signs 33 0x42966472429664727691a671429664726172769142966172769164916395617276916152a052653292a172a17491a391a291a9716390a39763977293719343919031) = box18909_0_gram80_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x42966472429664727691a671429664726172769142966172769164916395617276916152a052653292a172a17491a391a291a9716390a39763977293719343919031 box18909_0_gram80_run0_eq (box18909_0_gram80_run32_eq)

private def box18909_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram80_run32 0 0 5 9 (66460131810150) false).map Grid.toRows)
private def box18909_0_gram80_left : Option (Grid 12) := box18909_0_gram80_leftRows.map Grid.ofRows
private theorem box18909_0_gram80_left_eq : splitChild? row18909Orientation.signs box18909_0_gram80_run32 0 0 5 9 (66460131810150) false = box18909_0_gram80_left := by decide +kernel

private def box18909_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram80_run32 0 0 5 9 (66460131810150) true).map Grid.toRows)
private def box18909_0_gram80_right : Option (Grid 12) := box18909_0_gram80_rightRows.map Grid.ofRows
private theorem box18909_0_gram80_right_eq : splitChild? row18909Orientation.signs box18909_0_gram80_run32 0 0 5 9 (66460131810150) true = box18909_0_gram80_right := by decide +kernel

private def box18909_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram80_left.bind (run row18909Orientation.signs 32 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a05265325432603272a1a691a2917291a971a95192518541603143215021a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321))).map Grid.toRows)
private def box18909_0_gram81_run0 : Option (Grid 12) := box18909_0_gram81_run0Rows.map Grid.ofRows
private theorem box18909_0_gram81_run0_eq : (box18909_0_gram80_left.bind (run row18909Orientation.signs 32 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a05265325432603272a1a691a2917291a971a95192518541603143215021a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321)) = box18909_0_gram81_run0 := by decide +kernel

private def box18909_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram81_run0.bind (run row18909Orientation.signs 16 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a052))).map Grid.toRows)
private def box18909_0_gram81_run32 : Option (Grid 12) := box18909_0_gram81_run32Rows.map Grid.ofRows
private theorem box18909_0_gram81_run32_eq : (box18909_0_gram81_run0.bind (run row18909Orientation.signs 16 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a052)) = box18909_0_gram81_run32 := by decide +kernel

private theorem box18909_0_gram81_run : box18909_0_gram80_left.bind (run row18909Orientation.signs 48 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a05265325432603272a1a691a2917291a971a95192518541603143215021a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321) = box18909_0_gram81_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a05265325432603272a1a691a2917291a971a95192518541603143215021a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321 box18909_0_gram81_run0_eq (box18909_0_gram81_run32_eq)

def box18909_0_gram81 : Tree 12 := .close 48 0x86a1a8618631a680a86086ba81a9a6b8a8b66395a1959853865385436172a05265325432603272a1a691a2917291a971a95192518541603143215021a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321
private theorem box18909_0_gram81_checked : box18909_0_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram80_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram81_run (by decide +kernel)

private def box18909_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram80_right.bind (run row18909Orientation.signs 6 0x953153a993a7a397a391a951))).map Grid.toRows)
private def box18909_0_gram82_run0 : Option (Grid 12) := box18909_0_gram82_run0Rows.map Grid.ofRows
private theorem box18909_0_gram82_run0_eq : (box18909_0_gram80_right.bind (run row18909Orientation.signs 6 0x953153a993a7a397a391a951)) = box18909_0_gram82_run0 := by decide +kernel

private theorem box18909_0_gram82_run : box18909_0_gram80_right.bind (run row18909Orientation.signs 6 0x953153a993a7a397a391a951) = box18909_0_gram82_run0 :=
  box18909_0_gram82_run0_eq

def box18909_0_gram82 : Tree 12 := .close 6 0x953153a993a7a397a391a951
private theorem box18909_0_gram82_checked : box18909_0_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram82_run (by decide +kernel)

def box18909_0_gram80 : Tree 12 := .split 33 0x42966472429664727691a671429664726172769142966172769164916395617276916152a052653292a172a17491a391a291a9716390a39763977293719343919031 5 9 (66460131810150) box18909_0_gram81 box18909_0_gram82
private theorem box18909_0_gram80_checked : box18909_0_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram79_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram80_run box18909_0_gram80_left_eq box18909_0_gram80_right_eq box18909_0_gram81_checked box18909_0_gram82_checked

private def box18909_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram79_right.bind (run row18909Orientation.signs 28 0x9632926192316321213032102196619461729132769164919251923121303210729621966192615265329231213032102193539192316390))).map Grid.toRows)
private def box18909_0_gram83_run0 : Option (Grid 12) := box18909_0_gram83_run0Rows.map Grid.ofRows
private theorem box18909_0_gram83_run0_eq : (box18909_0_gram79_right.bind (run row18909Orientation.signs 28 0x9632926192316321213032102196619461729132769164919251923121303210729621966192615265329231213032102193539192316390)) = box18909_0_gram83_run0 := by decide +kernel

private theorem box18909_0_gram83_run : box18909_0_gram79_right.bind (run row18909Orientation.signs 28 0x9632926192316321213032102196619461729132769164919251923121303210729621966192615265329231213032102193539192316390) = box18909_0_gram83_run0 :=
  box18909_0_gram83_run0_eq

def box18909_0_gram83 : Tree 12 := .close 28 0x9632926192316321213032102196619461729132769164919251923121303210729621966192615265329231213032102193539192316390
private theorem box18909_0_gram83_checked : box18909_0_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram83_run (by decide +kernel)

def box18909_0_gram79 : Tree 12 := .split 15 0xa195a971a951a195a971a195a9714231a4514251a1956194549172919251 3 9 (-85065168438236) box18909_0_gram80 box18909_0_gram83
private theorem box18909_0_gram79_checked : box18909_0_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram79_run box18909_0_gram79_left_eq box18909_0_gram79_right_eq box18909_0_gram80_checked box18909_0_gram83_checked

private def box18909_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram78_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_0_gram84_run0 : Option (Grid 12) := box18909_0_gram84_run0Rows.map Grid.ofRows
private theorem box18909_0_gram84_run0_eq : (box18909_0_gram78_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_0_gram84_run0 := by decide +kernel

private theorem box18909_0_gram84_run : box18909_0_gram78_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_0_gram84_run0 :=
  box18909_0_gram84_run0_eq

private def box18909_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram84_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram84_left : Option (Grid 12) := box18909_0_gram84_leftRows.map Grid.ofRows
private theorem box18909_0_gram84_left_eq : splitChild? row18909Orientation.signs box18909_0_gram84_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram84_left := by decide +kernel

private def box18909_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram84_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram84_right : Option (Grid 12) := box18909_0_gram84_rightRows.map Grid.ofRows
private theorem box18909_0_gram84_right_eq : splitChild? row18909Orientation.signs box18909_0_gram84_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram84_right := by decide +kernel

private def box18909_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram84_left.bind (run row18909Orientation.signs 12 0x926121303210219661956194645361526532639743916390))).map Grid.toRows)
private def box18909_0_gram85_run0 : Option (Grid 12) := box18909_0_gram85_run0Rows.map Grid.ofRows
private theorem box18909_0_gram85_run0_eq : (box18909_0_gram84_left.bind (run row18909Orientation.signs 12 0x926121303210219661956194645361526532639743916390)) = box18909_0_gram85_run0 := by decide +kernel

private theorem box18909_0_gram85_run : box18909_0_gram84_left.bind (run row18909Orientation.signs 12 0x926121303210219661956194645361526532639743916390) = box18909_0_gram85_run0 :=
  box18909_0_gram85_run0_eq

def box18909_0_gram85 : Tree 12 := .close 12 0x926121303210219661956194645361526532639743916390
private theorem box18909_0_gram85_checked : box18909_0_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram85_run (by decide +kernel)

private def box18909_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram84_right.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_0_gram86_run0 : Option (Grid 12) := box18909_0_gram86_run0Rows.map Grid.ofRows
private theorem box18909_0_gram86_run0_eq : (box18909_0_gram84_right.bind (run row18909Orientation.signs 1 0x6390)) = box18909_0_gram86_run0 := by decide +kernel

private theorem box18909_0_gram86_run : box18909_0_gram84_right.bind (run row18909Orientation.signs 1 0x6390) = box18909_0_gram86_run0 :=
  box18909_0_gram86_run0_eq

private def box18909_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram86_run0 0 0 5 9 (66460131810150) false).map Grid.toRows)
private def box18909_0_gram86_left : Option (Grid 12) := box18909_0_gram86_leftRows.map Grid.ofRows
private theorem box18909_0_gram86_left_eq : splitChild? row18909Orientation.signs box18909_0_gram86_run0 0 0 5 9 (66460131810150) false = box18909_0_gram86_left := by decide +kernel

private def box18909_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram86_run0 0 0 5 9 (66460131810150) true).map Grid.toRows)
private def box18909_0_gram86_right : Option (Grid 12) := box18909_0_gram86_rightRows.map Grid.ofRows
private theorem box18909_0_gram86_right_eq : splitChild? row18909Orientation.signs box18909_0_gram86_run0 0 0 5 9 (66460131810150) true = box18909_0_gram86_right := by decide +kernel

private def box18909_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram86_left.bind (run row18909Orientation.signs 19 0x9165659461946453653263913210219661946493619363926390609243914395925354919051))).map Grid.toRows)
private def box18909_0_gram87_run0 : Option (Grid 12) := box18909_0_gram87_run0Rows.map Grid.ofRows
private theorem box18909_0_gram87_run0_eq : (box18909_0_gram86_left.bind (run row18909Orientation.signs 19 0x9165659461946453653263913210219661946493619363926390609243914395925354919051)) = box18909_0_gram87_run0 := by decide +kernel

private theorem box18909_0_gram87_run : box18909_0_gram86_left.bind (run row18909Orientation.signs 19 0x9165659461946453653263913210219661946493619363926390609243914395925354919051) = box18909_0_gram87_run0 :=
  box18909_0_gram87_run0_eq

def box18909_0_gram87 : Tree 12 := .close 19 0x9165659461946453653263913210219661946493619363926390609243914395925354919051
private theorem box18909_0_gram87_checked : box18909_0_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram86_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram87_run (by decide +kernel)

private def box18909_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram86_right.bind (run row18909Orientation.signs 21 0x219661956194645392536392653221303210219663956194645361526532439163904395659392539051))).map Grid.toRows)
private def box18909_0_gram88_run0 : Option (Grid 12) := box18909_0_gram88_run0Rows.map Grid.ofRows
private theorem box18909_0_gram88_run0_eq : (box18909_0_gram86_right.bind (run row18909Orientation.signs 21 0x219661956194645392536392653221303210219663956194645361526532439163904395659392539051)) = box18909_0_gram88_run0 := by decide +kernel

private theorem box18909_0_gram88_run : box18909_0_gram86_right.bind (run row18909Orientation.signs 21 0x219661956194645392536392653221303210219663956194645361526532439163904395659392539051) = box18909_0_gram88_run0 :=
  box18909_0_gram88_run0_eq

def box18909_0_gram88 : Tree 12 := .close 21 0x219661956194645392536392653221303210219663956194645361526532439163904395659392539051
private theorem box18909_0_gram88_checked : box18909_0_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram86_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram88_run (by decide +kernel)

def box18909_0_gram86 : Tree 12 := .split 1 0x6390 5 9 (66460131810150) box18909_0_gram87 box18909_0_gram88
private theorem box18909_0_gram86_checked : box18909_0_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram86_run box18909_0_gram86_left_eq box18909_0_gram86_right_eq box18909_0_gram87_checked box18909_0_gram88_checked

def box18909_0_gram84 : Tree 12 := .split 2 0x54919051 3 9 (-85065168438236) box18909_0_gram85 box18909_0_gram86
private theorem box18909_0_gram84_checked : box18909_0_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram84_run box18909_0_gram84_left_eq box18909_0_gram84_right_eq box18909_0_gram85_checked box18909_0_gram86_checked

def box18909_0_gram78 : Tree 12 := .split 4 0x7253925375919051 1 9 (45967291342151) box18909_0_gram79 box18909_0_gram84
private theorem box18909_0_gram78_checked : box18909_0_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram78_run box18909_0_gram78_left_eq box18909_0_gram78_right_eq box18909_0_gram79_checked box18909_0_gram84_checked

private def box18909_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram77_right.bind (run row18909Orientation.signs 6 0xa971a195a971a195a971a195))).map Grid.toRows)
private def box18909_0_gram89_run0 : Option (Grid 12) := box18909_0_gram89_run0Rows.map Grid.ofRows
private theorem box18909_0_gram89_run0_eq : (box18909_0_gram77_right.bind (run row18909Orientation.signs 6 0xa971a195a971a195a971a195)) = box18909_0_gram89_run0 := by decide +kernel

private theorem box18909_0_gram89_run : box18909_0_gram77_right.bind (run row18909Orientation.signs 6 0xa971a195a971a195a971a195) = box18909_0_gram89_run0 :=
  box18909_0_gram89_run0_eq

private def box18909_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram89_run0 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram89_left : Option (Grid 12) := box18909_0_gram89_leftRows.map Grid.ofRows
private theorem box18909_0_gram89_left_eq : splitChild? row18909Orientation.signs box18909_0_gram89_run0 0 0 1 9 (45967291342151) false = box18909_0_gram89_left := by decide +kernel

private def box18909_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram89_run0 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram89_right : Option (Grid 12) := box18909_0_gram89_rightRows.map Grid.ofRows
private theorem box18909_0_gram89_right_eq : splitChild? row18909Orientation.signs box18909_0_gram89_run0 0 0 1 9 (45967291342151) true = box18909_0_gram89_right := by decide +kernel

private def box18909_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram89_left.bind (run row18909Orientation.signs 5 0xa951a19791a5a971a951))).map Grid.toRows)
private def box18909_0_gram90_run0 : Option (Grid 12) := box18909_0_gram90_run0Rows.map Grid.ofRows
private theorem box18909_0_gram90_run0_eq : (box18909_0_gram89_left.bind (run row18909Orientation.signs 5 0xa951a19791a5a971a951)) = box18909_0_gram90_run0 := by decide +kernel

private theorem box18909_0_gram90_run : box18909_0_gram89_left.bind (run row18909Orientation.signs 5 0xa951a19791a5a971a951) = box18909_0_gram90_run0 :=
  box18909_0_gram90_run0_eq

def box18909_0_gram90 : Tree 12 := .close 5 0xa951a19791a5a971a951
private theorem box18909_0_gram90_checked : box18909_0_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram90_run (by decide +kernel)

private def box18909_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram89_right.bind (run row18909Orientation.signs 14 0x75a1729192a5a195a291a971a951a195725375915491a95192519051))).map Grid.toRows)
private def box18909_0_gram91_run0 : Option (Grid 12) := box18909_0_gram91_run0Rows.map Grid.ofRows
private theorem box18909_0_gram91_run0_eq : (box18909_0_gram89_right.bind (run row18909Orientation.signs 14 0x75a1729192a5a195a291a971a951a195725375915491a95192519051)) = box18909_0_gram91_run0 := by decide +kernel

private theorem box18909_0_gram91_run : box18909_0_gram89_right.bind (run row18909Orientation.signs 14 0x75a1729192a5a195a291a971a951a195725375915491a95192519051) = box18909_0_gram91_run0 :=
  box18909_0_gram91_run0_eq

private def box18909_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram91_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram91_left : Option (Grid 12) := box18909_0_gram91_leftRows.map Grid.ofRows
private theorem box18909_0_gram91_left_eq : splitChild? row18909Orientation.signs box18909_0_gram91_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram91_left := by decide +kernel

private def box18909_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram91_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram91_right : Option (Grid 12) := box18909_0_gram91_rightRows.map Grid.ofRows
private theorem box18909_0_gram91_right_eq : splitChild? row18909Orientation.signs box18909_0_gram91_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram91_right := by decide +kernel

private def box18909_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram91_left.bind (run row18909Orientation.signs 32 0x2196619492736472617272a176914271926121303210429621966194645361526532639092a5605265327491a971a2719051503163906397539772a575937293719343919031))).map Grid.toRows)
private def box18909_0_gram92_run0 : Option (Grid 12) := box18909_0_gram92_run0Rows.map Grid.ofRows
private theorem box18909_0_gram92_run0_eq : (box18909_0_gram91_left.bind (run row18909Orientation.signs 32 0x2196619492736472617272a176914271926121303210429621966194645361526532639092a5605265327491a971a2719051503163906397539772a575937293719343919031)) = box18909_0_gram92_run0 := by decide +kernel

private def box18909_0_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram92_run0.bind (run row18909Orientation.signs 3 0x219661949273))).map Grid.toRows)
private def box18909_0_gram92_run32 : Option (Grid 12) := box18909_0_gram92_run32Rows.map Grid.ofRows
private theorem box18909_0_gram92_run32_eq : (box18909_0_gram92_run0.bind (run row18909Orientation.signs 3 0x219661949273)) = box18909_0_gram92_run32 := by decide +kernel

private theorem box18909_0_gram92_run : box18909_0_gram91_left.bind (run row18909Orientation.signs 35 0x2196619492736472617272a176914271926121303210429621966194645361526532639092a5605265327491a971a2719051503163906397539772a575937293719343919031) = box18909_0_gram92_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x2196619492736472617272a176914271926121303210429621966194645361526532639092a5605265327491a971a2719051503163906397539772a575937293719343919031 box18909_0_gram92_run0_eq (box18909_0_gram92_run32_eq)

def box18909_0_gram92 : Tree 12 := .close 35 0x2196619492736472617272a176914271926121303210429621966194645361526532639092a5605265327491a971a2719051503163906397539772a575937293719343919031
private theorem box18909_0_gram92_checked : box18909_0_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram92_run (by decide +kernel)

private def box18909_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram91_right.bind (run row18909Orientation.signs 28 0x926192312130321021966194617264716497619476916475617272a1769176a1a69172936152653274916390923075936593719390316390))).map Grid.toRows)
private def box18909_0_gram93_run0 : Option (Grid 12) := box18909_0_gram93_run0Rows.map Grid.ofRows
private theorem box18909_0_gram93_run0_eq : (box18909_0_gram91_right.bind (run row18909Orientation.signs 28 0x926192312130321021966194617264716497619476916475617272a1769176a1a69172936152653274916390923075936593719390316390)) = box18909_0_gram93_run0 := by decide +kernel

private theorem box18909_0_gram93_run : box18909_0_gram91_right.bind (run row18909Orientation.signs 28 0x926192312130321021966194617264716497619476916475617272a1769176a1a69172936152653274916390923075936593719390316390) = box18909_0_gram93_run0 :=
  box18909_0_gram93_run0_eq

def box18909_0_gram93 : Tree 12 := .close 28 0x926192312130321021966194617264716497619476916475617272a1769176a1a69172936152653274916390923075936593719390316390
private theorem box18909_0_gram93_checked : box18909_0_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram91_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram93_run (by decide +kernel)

def box18909_0_gram91 : Tree 12 := .split 14 0x75a1729192a5a195a291a971a951a195725375915491a95192519051 3 9 (-85065168438236) box18909_0_gram92 box18909_0_gram93
private theorem box18909_0_gram91_checked : box18909_0_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram89_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram91_run box18909_0_gram91_left_eq box18909_0_gram91_right_eq box18909_0_gram92_checked box18909_0_gram93_checked

def box18909_0_gram89 : Tree 12 := .split 6 0xa971a195a971a195a971a195 1 9 (45967291342151) box18909_0_gram90 box18909_0_gram91
private theorem box18909_0_gram89_checked : box18909_0_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram89_run box18909_0_gram89_left_eq box18909_0_gram89_right_eq box18909_0_gram90_checked box18909_0_gram91_checked

def box18909_0_gram77 : Tree 12 := .split 1 0x6397 5 9 (86131158558049) box18909_0_gram78 box18909_0_gram89
private theorem box18909_0_gram77_checked : box18909_0_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram77_run box18909_0_gram77_left_eq box18909_0_gram77_right_eq box18909_0_gram78_checked box18909_0_gram89_checked

private theorem box18909_0_gram94_run : box18909_0_gram76_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram76_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram76_right

private def box18909_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram76_right 0 0 5 9 (86131158558049) false).map Grid.toRows)
private def box18909_0_gram94_left : Option (Grid 12) := box18909_0_gram94_leftRows.map Grid.ofRows
private theorem box18909_0_gram94_left_eq : splitChild? row18909Orientation.signs box18909_0_gram76_right 0 0 5 9 (86131158558049) false = box18909_0_gram94_left := by decide +kernel

private def box18909_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram76_right 0 0 5 9 (86131158558049) true).map Grid.toRows)
private def box18909_0_gram94_right : Option (Grid 12) := box18909_0_gram94_rightRows.map Grid.ofRows
private theorem box18909_0_gram94_right_eq : splitChild? row18909Orientation.signs box18909_0_gram76_right 0 0 5 9 (86131158558049) true = box18909_0_gram94_right := by decide +kernel

private theorem box18909_0_gram95_run : box18909_0_gram94_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram94_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram94_left

private def box18909_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram94_left 0 0 1 9 (45967291342151) false).map Grid.toRows)
private def box18909_0_gram95_left : Option (Grid 12) := box18909_0_gram95_leftRows.map Grid.ofRows
private theorem box18909_0_gram95_left_eq : splitChild? row18909Orientation.signs box18909_0_gram94_left 0 0 1 9 (45967291342151) false = box18909_0_gram95_left := by decide +kernel

private def box18909_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram94_left 0 0 1 9 (45967291342151) true).map Grid.toRows)
private def box18909_0_gram95_right : Option (Grid 12) := box18909_0_gram95_rightRows.map Grid.ofRows
private theorem box18909_0_gram95_right_eq : splitChild? row18909Orientation.signs box18909_0_gram94_left 0 0 1 9 (45967291342151) true = box18909_0_gram95_right := by decide +kernel

private def box18909_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram95_left.bind (run row18909Orientation.signs 15 0x953232919251923193215321213032102193925391325391329192519231))).map Grid.toRows)
private def box18909_0_gram96_run0 : Option (Grid 12) := box18909_0_gram96_run0Rows.map Grid.ofRows
private theorem box18909_0_gram96_run0_eq : (box18909_0_gram95_left.bind (run row18909Orientation.signs 15 0x953232919251923193215321213032102193925391325391329192519231)) = box18909_0_gram96_run0 := by decide +kernel

private theorem box18909_0_gram96_run : box18909_0_gram95_left.bind (run row18909Orientation.signs 15 0x953232919251923193215321213032102193925391325391329192519231) = box18909_0_gram96_run0 :=
  box18909_0_gram96_run0_eq

def box18909_0_gram96 : Tree 12 := .close 15 0x953232919251923193215321213032102193925391325391329192519231
private theorem box18909_0_gram96_checked : box18909_0_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram95_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram96_run (by decide +kernel)

private def box18909_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram95_right.bind (run row18909Orientation.signs 14 0x92532153213032102153905121303210213032104395215354915391))).map Grid.toRows)
private def box18909_0_gram97_run0 : Option (Grid 12) := box18909_0_gram97_run0Rows.map Grid.ofRows
private theorem box18909_0_gram97_run0_eq : (box18909_0_gram95_right.bind (run row18909Orientation.signs 14 0x92532153213032102153905121303210213032104395215354915391)) = box18909_0_gram97_run0 := by decide +kernel

private theorem box18909_0_gram97_run : box18909_0_gram95_right.bind (run row18909Orientation.signs 14 0x92532153213032102153905121303210213032104395215354915391) = box18909_0_gram97_run0 :=
  box18909_0_gram97_run0_eq

private def box18909_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram97_run0 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram97_left : Option (Grid 12) := box18909_0_gram97_leftRows.map Grid.ofRows
private theorem box18909_0_gram97_left_eq : splitChild? row18909Orientation.signs box18909_0_gram97_run0 0 0 3 9 (-37428308195352) false = box18909_0_gram97_left := by decide +kernel

private def box18909_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram97_run0 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram97_right : Option (Grid 12) := box18909_0_gram97_rightRows.map Grid.ofRows
private theorem box18909_0_gram97_right_eq : splitChild? row18909Orientation.signs box18909_0_gram97_run0 0 0 3 9 (-37428308195352) true = box18909_0_gram97_right := by decide +kernel

private def box18909_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram97_left.bind (run row18909Orientation.signs 23 0x92619241423143212130321021966152653263914296619465936493639242316390925360524391903150213210))).map Grid.toRows)
private def box18909_0_gram98_run0 : Option (Grid 12) := box18909_0_gram98_run0Rows.map Grid.ofRows
private theorem box18909_0_gram98_run0_eq : (box18909_0_gram97_left.bind (run row18909Orientation.signs 23 0x92619241423143212130321021966152653263914296619465936493639242316390925360524391903150213210)) = box18909_0_gram98_run0 := by decide +kernel

private theorem box18909_0_gram98_run : box18909_0_gram97_left.bind (run row18909Orientation.signs 23 0x92619241423143212130321021966152653263914296619465936493639242316390925360524391903150213210) = box18909_0_gram98_run0 :=
  box18909_0_gram98_run0_eq

def box18909_0_gram98 : Tree 12 := .close 23 0x92619241423143212130321021966152653263914296619465936493639242316390925360524391903150213210
private theorem box18909_0_gram98_checked : box18909_0_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram98_run (by decide +kernel)

private def box18909_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram97_right.bind (run row18909Orientation.signs 11 0x43213210429664932153639253914391923142316390))).map Grid.toRows)
private def box18909_0_gram99_run0 : Option (Grid 12) := box18909_0_gram99_run0Rows.map Grid.ofRows
private theorem box18909_0_gram99_run0_eq : (box18909_0_gram97_right.bind (run row18909Orientation.signs 11 0x43213210429664932153639253914391923142316390)) = box18909_0_gram99_run0 := by decide +kernel

private theorem box18909_0_gram99_run : box18909_0_gram97_right.bind (run row18909Orientation.signs 11 0x43213210429664932153639253914391923142316390) = box18909_0_gram99_run0 :=
  box18909_0_gram99_run0_eq

def box18909_0_gram99 : Tree 12 := .close 11 0x43213210429664932153639253914391923142316390
private theorem box18909_0_gram99_checked : box18909_0_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram97_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram99_run (by decide +kernel)

def box18909_0_gram97 : Tree 12 := .split 14 0x92532153213032102153905121303210213032104395215354915391 3 9 (-37428308195352) box18909_0_gram98 box18909_0_gram99
private theorem box18909_0_gram97_checked : box18909_0_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram97_run box18909_0_gram97_left_eq box18909_0_gram97_right_eq box18909_0_gram98_checked box18909_0_gram99_checked

def box18909_0_gram95 : Tree 12 := .split 0 0x0 1 9 (45967291342151) box18909_0_gram96 box18909_0_gram97
private theorem box18909_0_gram95_checked : box18909_0_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram95_run box18909_0_gram95_left_eq box18909_0_gram95_right_eq box18909_0_gram96_checked box18909_0_gram97_checked

private def box18909_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram94_right.bind (run row18909Orientation.signs 25 0x6194649363924392619261529132925192314231932121306320321021939253659260529132923150212130321021939253))).map Grid.toRows)
private def box18909_0_gram100_run0 : Option (Grid 12) := box18909_0_gram100_run0Rows.map Grid.ofRows
private theorem box18909_0_gram100_run0_eq : (box18909_0_gram94_right.bind (run row18909Orientation.signs 25 0x6194649363924392619261529132925192314231932121306320321021939253659260529132923150212130321021939253)) = box18909_0_gram100_run0 := by decide +kernel

private theorem box18909_0_gram100_run : box18909_0_gram94_right.bind (run row18909Orientation.signs 25 0x6194649363924392619261529132925192314231932121306320321021939253659260529132923150212130321021939253) = box18909_0_gram100_run0 :=
  box18909_0_gram100_run0_eq

def box18909_0_gram100 : Tree 12 := .close 25 0x6194649363924392619261529132925192314231932121306320321021939253659260529132923150212130321021939253
private theorem box18909_0_gram100_checked : box18909_0_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram100_run (by decide +kernel)

def box18909_0_gram94 : Tree 12 := .split 0 0x0 5 9 (86131158558049) box18909_0_gram95 box18909_0_gram100
private theorem box18909_0_gram94_checked : box18909_0_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram94_run box18909_0_gram94_left_eq box18909_0_gram94_right_eq box18909_0_gram95_checked box18909_0_gram100_checked

def box18909_0_gram76 : Tree 12 := .split 1 0x6194 3 9 (-61246738316794) box18909_0_gram77 box18909_0_gram94
theorem box18909_0_gram76_checked : box18909_0_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram76_run box18909_0_gram76_left_eq box18909_0_gram76_right_eq box18909_0_gram77_checked box18909_0_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
