module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram91_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_1_gram92_run0 : Option (Grid 12) := box18909_1_gram92_run0Rows.map Grid.ofRows
private theorem box18909_1_gram92_run0_eq : (box18909_1_gram91_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_1_gram92_run0 := by decide +kernel

private theorem box18909_1_gram92_run : box18909_1_gram91_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_1_gram92_run0 :=
  box18909_1_gram92_run0_eq

private def box18909_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram92_run0 0 0 3 9 (-62142239410325) false).map Grid.toRows)
private def box18909_1_gram92_left : Option (Grid 12) := box18909_1_gram92_leftRows.map Grid.ofRows
private theorem box18909_1_gram92_left_eq : splitChild? row18909Orientation.signs box18909_1_gram92_run0 0 0 3 9 (-62142239410325) false = box18909_1_gram92_left := by decide +kernel

private def box18909_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram92_run0 0 0 3 9 (-62142239410325) true).map Grid.toRows)
private def box18909_1_gram92_right : Option (Grid 12) := box18909_1_gram92_rightRows.map Grid.ofRows
private theorem box18909_1_gram92_right_eq : splitChild? row18909Orientation.signs box18909_1_gram92_run0 0 0 3 9 (-62142239410325) true = box18909_1_gram92_right := by decide +kernel

private def box18909_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram92_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_1_gram93_run0 : Option (Grid 12) := box18909_1_gram93_run0Rows.map Grid.ofRows
private theorem box18909_1_gram93_run0_eq : (box18909_1_gram92_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_1_gram93_run0 := by decide +kernel

private theorem box18909_1_gram93_run : box18909_1_gram92_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_1_gram93_run0 :=
  box18909_1_gram93_run0_eq

private def box18909_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram93_run0 0 0 5 9 (87496844437333) false).map Grid.toRows)
private def box18909_1_gram93_left : Option (Grid 12) := box18909_1_gram93_leftRows.map Grid.ofRows
private theorem box18909_1_gram93_left_eq : splitChild? row18909Orientation.signs box18909_1_gram93_run0 0 0 5 9 (87496844437333) false = box18909_1_gram93_left := by decide +kernel

private def box18909_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram93_run0 0 0 5 9 (87496844437333) true).map Grid.toRows)
private def box18909_1_gram93_right : Option (Grid 12) := box18909_1_gram93_rightRows.map Grid.ofRows
private theorem box18909_1_gram93_right_eq : splitChild? row18909Orientation.signs box18909_1_gram93_run0 0 0 5 9 (87496844437333) true = box18909_1_gram93_right := by decide +kernel

private def box18909_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram93_left.bind (run row18909Orientation.signs 4 0x9253725375919051))).map Grid.toRows)
private def box18909_1_gram94_run0 : Option (Grid 12) := box18909_1_gram94_run0Rows.map Grid.ofRows
private theorem box18909_1_gram94_run0_eq : (box18909_1_gram93_left.bind (run row18909Orientation.signs 4 0x9253725375919051)) = box18909_1_gram94_run0 := by decide +kernel

private theorem box18909_1_gram94_run : box18909_1_gram93_left.bind (run row18909Orientation.signs 4 0x9253725375919051) = box18909_1_gram94_run0 :=
  box18909_1_gram94_run0_eq

private def box18909_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram94_run0 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram94_left : Option (Grid 12) := box18909_1_gram94_leftRows.map Grid.ofRows
private theorem box18909_1_gram94_left_eq : splitChild? row18909Orientation.signs box18909_1_gram94_run0 0 0 1 9 (46793312921539) false = box18909_1_gram94_left := by decide +kernel

private def box18909_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram94_run0 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram94_right : Option (Grid 12) := box18909_1_gram94_rightRows.map Grid.ofRows
private theorem box18909_1_gram94_right_eq : splitChild? row18909Orientation.signs box18909_1_gram94_run0 0 0 1 9 (46793312921539) true = box18909_1_gram94_right := by decide +kernel

private def box18909_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram94_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a9714231a195a971a4514251a1956194549172919251))).map Grid.toRows)
private def box18909_1_gram95_run0 : Option (Grid 12) := box18909_1_gram95_run0Rows.map Grid.ofRows
private theorem box18909_1_gram95_run0_eq : (box18909_1_gram94_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a9714231a195a971a4514251a1956194549172919251)) = box18909_1_gram95_run0 := by decide +kernel

private theorem box18909_1_gram95_run : box18909_1_gram94_left.bind (run row18909Orientation.signs 15 0xa195a971a951a195a9714231a195a971a4514251a1956194549172919251) = box18909_1_gram95_run0 :=
  box18909_1_gram95_run0_eq

private def box18909_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram95_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram95_left : Option (Grid 12) := box18909_1_gram95_leftRows.map Grid.ofRows
private theorem box18909_1_gram95_left_eq : splitChild? row18909Orientation.signs box18909_1_gram95_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram95_left := by decide +kernel

private def box18909_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram95_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram95_right : Option (Grid 12) := box18909_1_gram95_rightRows.map Grid.ofRows
private theorem box18909_1_gram95_right_eq : splitChild? row18909Orientation.signs box18909_1_gram95_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram95_right := by decide +kernel

private def box18909_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram95_left.bind (run row18909Orientation.signs 32 0x42966472429664727691a671429664726172769142966172769164916172769192a563956152a052653272a17491a391a291a9716390a39763977293719343919031))).map Grid.toRows)
private def box18909_1_gram96_run0 : Option (Grid 12) := box18909_1_gram96_run0Rows.map Grid.ofRows
private theorem box18909_1_gram96_run0_eq : (box18909_1_gram95_left.bind (run row18909Orientation.signs 32 0x42966472429664727691a671429664726172769142966172769164916172769192a563956152a052653272a17491a391a291a9716390a39763977293719343919031)) = box18909_1_gram96_run0 := by decide +kernel

private def box18909_1_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram96_run0.bind (run row18909Orientation.signs 1 0x4296))).map Grid.toRows)
private def box18909_1_gram96_run32 : Option (Grid 12) := box18909_1_gram96_run32Rows.map Grid.ofRows
private theorem box18909_1_gram96_run32_eq : (box18909_1_gram96_run0.bind (run row18909Orientation.signs 1 0x4296)) = box18909_1_gram96_run32 := by decide +kernel

private theorem box18909_1_gram96_run : box18909_1_gram95_left.bind (run row18909Orientation.signs 33 0x42966472429664727691a671429664726172769142966172769164916172769192a563956152a052653272a17491a391a291a9716390a39763977293719343919031) = box18909_1_gram96_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x42966472429664727691a671429664726172769142966172769164916172769192a563956152a052653272a17491a391a291a9716390a39763977293719343919031 box18909_1_gram96_run0_eq (box18909_1_gram96_run32_eq)

private def box18909_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram96_run32 0 0 5 9 (67991859351492) false).map Grid.toRows)
private def box18909_1_gram96_left : Option (Grid 12) := box18909_1_gram96_leftRows.map Grid.ofRows
private theorem box18909_1_gram96_left_eq : splitChild? row18909Orientation.signs box18909_1_gram96_run32 0 0 5 9 (67991859351492) false = box18909_1_gram96_left := by decide +kernel

private def box18909_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram96_run32 0 0 5 9 (67991859351492) true).map Grid.toRows)
private def box18909_1_gram96_right : Option (Grid 12) := box18909_1_gram96_rightRows.map Grid.ofRows
private theorem box18909_1_gram96_right_eq : splitChild? row18909Orientation.signs box18909_1_gram96_run32 0 0 5 9 (67991859351492) true = box18909_1_gram96_right := by decide +kernel

private def box18909_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram96_left.bind (run row18909Orientation.signs 32 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a1959853865385438143617265326432543275a172a1a691a291a971a95192514051854186314321a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321))).map Grid.toRows)
private def box18909_1_gram97_run0 : Option (Grid 12) := box18909_1_gram97_run0Rows.map Grid.ofRows
private theorem box18909_1_gram97_run0_eq : (box18909_1_gram96_left.bind (run row18909Orientation.signs 32 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a1959853865385438143617265326432543275a172a1a691a291a971a95192514051854186314321a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321)) = box18909_1_gram97_run0 := by decide +kernel

private def box18909_1_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram97_run0.bind (run row18909Orientation.signs 31 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a19598538653854381436172))).map Grid.toRows)
private def box18909_1_gram97_run32 : Option (Grid 12) := box18909_1_gram97_run32Rows.map Grid.ofRows
private theorem box18909_1_gram97_run32_eq : (box18909_1_gram97_run0.bind (run row18909Orientation.signs 31 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a19598538653854381436172)) = box18909_1_gram97_run32 := by decide +kernel

private theorem box18909_1_gram97_run : box18909_1_gram96_left.bind (run row18909Orientation.signs 63 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a1959853865385438143617265326432543275a172a1a691a291a971a95192514051854186314321a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321) = box18909_1_gram97_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a1959853865385438143617265326432543275a172a1a691a291a971a95192514051854186314321a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321 box18909_1_gram97_run0_eq (box18909_1_gram97_run32_eq)

def box18909_1_gram97 : Tree 12 := .close 63 0xa8b6a89598658653854365325432a691a971a671a9518541432143802130321086ba5397a8b654964296219692a564956395a1959853865385438143617265326432543275a172a1a691a291a971a95192514051854186314321a8402130321054964296219692a5a4956395a195a0938143647265325491539190514321
private theorem box18909_1_gram97_checked : box18909_1_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram96_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram97_run (by decide +kernel)

private def box18909_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram96_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951))).map Grid.toRows)
private def box18909_1_gram98_run0 : Option (Grid 12) := box18909_1_gram98_run0Rows.map Grid.ofRows
private theorem box18909_1_gram98_run0_eq : (box18909_1_gram96_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951)) = box18909_1_gram98_run0 := by decide +kernel

private theorem box18909_1_gram98_run : box18909_1_gram96_right.bind (run row18909Orientation.signs 4 0xa931a397a195a951) = box18909_1_gram98_run0 :=
  box18909_1_gram98_run0_eq

def box18909_1_gram98 : Tree 12 := .close 4 0xa931a397a195a951
private theorem box18909_1_gram98_checked : box18909_1_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram96_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram98_run (by decide +kernel)

def box18909_1_gram96 : Tree 12 := .split 33 0x42966472429664727691a671429664726172769142966172769164916172769192a563956152a052653272a17491a391a291a9716390a39763977293719343919031 5 9 (67991859351492) box18909_1_gram97 box18909_1_gram98
private theorem box18909_1_gram96_checked : box18909_1_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram96_run box18909_1_gram96_left_eq box18909_1_gram96_right_eq box18909_1_gram97_checked box18909_1_gram98_checked

private def box18909_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram95_right.bind (run row18909Orientation.signs 32 0x8296985386538543853265325432923182314321213032104296219681436172643272919251923142314321823021303210729642967693649321936392615292519231639021303210659321935391923190316390))).map Grid.toRows)
private def box18909_1_gram99_run0 : Option (Grid 12) := box18909_1_gram99_run0Rows.map Grid.ofRows
private theorem box18909_1_gram99_run0_eq : (box18909_1_gram95_right.bind (run row18909Orientation.signs 32 0x8296985386538543853265325432923182314321213032104296219681436172643272919251923142314321823021303210729642967693649321936392615292519231639021303210659321935391923190316390)) = box18909_1_gram99_run0 := by decide +kernel

private def box18909_1_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram99_run0.bind (run row18909Orientation.signs 11 0x82969853865385438532653254329231823143212130))).map Grid.toRows)
private def box18909_1_gram99_run32 : Option (Grid 12) := box18909_1_gram99_run32Rows.map Grid.ofRows
private theorem box18909_1_gram99_run32_eq : (box18909_1_gram99_run0.bind (run row18909Orientation.signs 11 0x82969853865385438532653254329231823143212130)) = box18909_1_gram99_run32 := by decide +kernel

private theorem box18909_1_gram99_run : box18909_1_gram95_right.bind (run row18909Orientation.signs 43 0x8296985386538543853265325432923182314321213032104296219681436172643272919251923142314321823021303210729642967693649321936392615292519231639021303210659321935391923190316390) = box18909_1_gram99_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x8296985386538543853265325432923182314321213032104296219681436172643272919251923142314321823021303210729642967693649321936392615292519231639021303210659321935391923190316390 box18909_1_gram99_run0_eq (box18909_1_gram99_run32_eq)

def box18909_1_gram99 : Tree 12 := .close 43 0x8296985386538543853265325432923182314321213032104296219681436172643272919251923142314321823021303210729642967693649321936392615292519231639021303210659321935391923190316390
private theorem box18909_1_gram99_checked : box18909_1_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram99_run (by decide +kernel)

def box18909_1_gram95 : Tree 12 := .split 15 0xa195a971a951a195a9714231a195a971a4514251a1956194549172919251 3 9 (-85872992000668) box18909_1_gram96 box18909_1_gram99
private theorem box18909_1_gram95_checked : box18909_1_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram95_run box18909_1_gram95_left_eq box18909_1_gram95_right_eq box18909_1_gram96_checked box18909_1_gram99_checked

private def box18909_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram94_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_1_gram100_run0 : Option (Grid 12) := box18909_1_gram100_run0Rows.map Grid.ofRows
private theorem box18909_1_gram100_run0_eq : (box18909_1_gram94_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_1_gram100_run0 := by decide +kernel

private theorem box18909_1_gram100_run : box18909_1_gram94_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_1_gram100_run0 :=
  box18909_1_gram100_run0_eq

private def box18909_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram100_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram100_left : Option (Grid 12) := box18909_1_gram100_leftRows.map Grid.ofRows
private theorem box18909_1_gram100_left_eq : splitChild? row18909Orientation.signs box18909_1_gram100_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram100_left := by decide +kernel

private def box18909_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram100_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram100_right : Option (Grid 12) := box18909_1_gram100_rightRows.map Grid.ofRows
private theorem box18909_1_gram100_right_eq : splitChild? row18909Orientation.signs box18909_1_gram100_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram100_right := by decide +kernel

private def box18909_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram100_left.bind (run row18909Orientation.signs 15 0x653265916321213032102196639561956194645361526532639743916390))).map Grid.toRows)
private def box18909_1_gram101_run0 : Option (Grid 12) := box18909_1_gram101_run0Rows.map Grid.ofRows
private theorem box18909_1_gram101_run0_eq : (box18909_1_gram100_left.bind (run row18909Orientation.signs 15 0x653265916321213032102196639561956194645361526532639743916390)) = box18909_1_gram101_run0 := by decide +kernel

private theorem box18909_1_gram101_run : box18909_1_gram100_left.bind (run row18909Orientation.signs 15 0x653265916321213032102196639561956194645361526532639743916390) = box18909_1_gram101_run0 :=
  box18909_1_gram101_run0_eq

def box18909_1_gram101 : Tree 12 := .close 15 0x653265916321213032102196639561956194645361526532639743916390
private theorem box18909_1_gram101_checked : box18909_1_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram100_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram101_run (by decide +kernel)

private def box18909_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram100_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a195719390316390))).map Grid.toRows)
private def box18909_1_gram102_run0 : Option (Grid 12) := box18909_1_gram102_run0Rows.map Grid.ofRows
private theorem box18909_1_gram102_run0_eq : (box18909_1_gram100_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a195719390316390)) = box18909_1_gram102_run0 := by decide +kernel

private theorem box18909_1_gram102_run : box18909_1_gram100_right.bind (run row18909Orientation.signs 10 0xa195a971a195a971a195a971a195719390316390) = box18909_1_gram102_run0 :=
  box18909_1_gram102_run0_eq

private def box18909_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram102_run0 0 0 5 9 (67991859351492) false).map Grid.toRows)
private def box18909_1_gram102_left : Option (Grid 12) := box18909_1_gram102_leftRows.map Grid.ofRows
private theorem box18909_1_gram102_left_eq : splitChild? row18909Orientation.signs box18909_1_gram102_run0 0 0 5 9 (67991859351492) false = box18909_1_gram102_left := by decide +kernel

private def box18909_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram102_run0 0 0 5 9 (67991859351492) true).map Grid.toRows)
private def box18909_1_gram102_right : Option (Grid 12) := box18909_1_gram102_rightRows.map Grid.ofRows
private theorem box18909_1_gram102_right_eq : splitChild? row18909Orientation.signs box18909_1_gram102_run0 0 0 5 9 (67991859351492) true = box18909_1_gram102_right := by decide +kernel

private def box18909_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram102_left.bind (run row18909Orientation.signs 17 0x21966195619464536152653263916194659364936392639060924391439592539051))).map Grid.toRows)
private def box18909_1_gram103_run0 : Option (Grid 12) := box18909_1_gram103_run0Rows.map Grid.ofRows
private theorem box18909_1_gram103_run0_eq : (box18909_1_gram102_left.bind (run row18909Orientation.signs 17 0x21966195619464536152653263916194659364936392639060924391439592539051)) = box18909_1_gram103_run0 := by decide +kernel

private theorem box18909_1_gram103_run : box18909_1_gram102_left.bind (run row18909Orientation.signs 17 0x21966195619464536152653263916194659364936392639060924391439592539051) = box18909_1_gram103_run0 :=
  box18909_1_gram103_run0_eq

def box18909_1_gram103 : Tree 12 := .close 17 0x21966195619464536152653263916194659364936392639060924391439592539051
private theorem box18909_1_gram103_checked : box18909_1_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram103_run (by decide +kernel)

private def box18909_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram102_right.bind (run row18909Orientation.signs 27 0x3120219692a561956194645363926532a9713210219692a56395a19561946453615265324391a971a25163904395a1956593a9719051))).map Grid.toRows)
private def box18909_1_gram104_run0 : Option (Grid 12) := box18909_1_gram104_run0Rows.map Grid.ofRows
private theorem box18909_1_gram104_run0_eq : (box18909_1_gram102_right.bind (run row18909Orientation.signs 27 0x3120219692a561956194645363926532a9713210219692a56395a19561946453615265324391a971a25163904395a1956593a9719051)) = box18909_1_gram104_run0 := by decide +kernel

private theorem box18909_1_gram104_run : box18909_1_gram102_right.bind (run row18909Orientation.signs 27 0x3120219692a561956194645363926532a9713210219692a56395a19561946453615265324391a971a25163904395a1956593a9719051) = box18909_1_gram104_run0 :=
  box18909_1_gram104_run0_eq

def box18909_1_gram104 : Tree 12 := .close 27 0x3120219692a561956194645363926532a9713210219692a56395a19561946453615265324391a971a25163904395a1956593a9719051
private theorem box18909_1_gram104_checked : box18909_1_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram104_run (by decide +kernel)

def box18909_1_gram102 : Tree 12 := .split 10 0xa195a971a195a971a195a971a195719390316390 5 9 (67991859351492) box18909_1_gram103 box18909_1_gram104
private theorem box18909_1_gram102_checked : box18909_1_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram100_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram102_run box18909_1_gram102_left_eq box18909_1_gram102_right_eq box18909_1_gram103_checked box18909_1_gram104_checked

def box18909_1_gram100 : Tree 12 := .split 2 0x54919051 3 9 (-85872992000668) box18909_1_gram101 box18909_1_gram102
private theorem box18909_1_gram100_checked : box18909_1_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram94_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram100_run box18909_1_gram100_left_eq box18909_1_gram100_right_eq box18909_1_gram101_checked box18909_1_gram102_checked

def box18909_1_gram94 : Tree 12 := .split 4 0x9253725375919051 1 9 (46793312921539) box18909_1_gram95 box18909_1_gram100
private theorem box18909_1_gram94_checked : box18909_1_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram94_run box18909_1_gram94_left_eq box18909_1_gram94_right_eq box18909_1_gram95_checked box18909_1_gram100_checked

private def box18909_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram93_right.bind (run row18909Orientation.signs 7 0xa195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_1_gram105_run0 : Option (Grid 12) := box18909_1_gram105_run0Rows.map Grid.ofRows
private theorem box18909_1_gram105_run0_eq : (box18909_1_gram93_right.bind (run row18909Orientation.signs 7 0xa195a971a951a195a971a951a195)) = box18909_1_gram105_run0 := by decide +kernel

private theorem box18909_1_gram105_run : box18909_1_gram93_right.bind (run row18909Orientation.signs 7 0xa195a971a951a195a971a951a195) = box18909_1_gram105_run0 :=
  box18909_1_gram105_run0_eq

private def box18909_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram105_run0 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram105_left : Option (Grid 12) := box18909_1_gram105_leftRows.map Grid.ofRows
private theorem box18909_1_gram105_left_eq : splitChild? row18909Orientation.signs box18909_1_gram105_run0 0 0 1 9 (46793312921539) false = box18909_1_gram105_left := by decide +kernel

private def box18909_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram105_run0 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram105_right : Option (Grid 12) := box18909_1_gram105_rightRows.map Grid.ofRows
private theorem box18909_1_gram105_right_eq : splitChild? row18909Orientation.signs box18909_1_gram105_run0 0 0 1 9 (46793312921539) true = box18909_1_gram105_right := by decide +kernel

private def box18909_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram105_left.bind (run row18909Orientation.signs 6 0xa951a19791a5a195a971a951))).map Grid.toRows)
private def box18909_1_gram106_run0 : Option (Grid 12) := box18909_1_gram106_run0Rows.map Grid.ofRows
private theorem box18909_1_gram106_run0_eq : (box18909_1_gram105_left.bind (run row18909Orientation.signs 6 0xa951a19791a5a195a971a951)) = box18909_1_gram106_run0 := by decide +kernel

private theorem box18909_1_gram106_run : box18909_1_gram105_left.bind (run row18909Orientation.signs 6 0xa951a19791a5a195a971a951) = box18909_1_gram106_run0 :=
  box18909_1_gram106_run0_eq

def box18909_1_gram106 : Tree 12 := .close 6 0xa951a19791a5a195a971a951
private theorem box18909_1_gram106_checked : box18909_1_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram106_run (by decide +kernel)

private def box18909_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram105_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a9514251a195725375915491a971a95192519051))).map Grid.toRows)
private def box18909_1_gram107_run0 : Option (Grid 12) := box18909_1_gram107_run0Rows.map Grid.ofRows
private theorem box18909_1_gram107_run0_eq : (box18909_1_gram105_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a9514251a195725375915491a971a95192519051)) = box18909_1_gram107_run0 := by decide +kernel

private theorem box18909_1_gram107_run : box18909_1_gram105_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a9514251a195725375915491a971a95192519051) = box18909_1_gram107_run0 :=
  box18909_1_gram107_run0_eq

private def box18909_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram107_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram107_left : Option (Grid 12) := box18909_1_gram107_leftRows.map Grid.ofRows
private theorem box18909_1_gram107_left_eq : splitChild? row18909Orientation.signs box18909_1_gram107_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram107_left := by decide +kernel

private def box18909_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram107_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram107_right : Option (Grid 12) := box18909_1_gram107_rightRows.map Grid.ofRows
private theorem box18909_1_gram107_right_eq : splitChild? row18909Orientation.signs box18909_1_gram107_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram107_right := by decide +kernel

private def box18909_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram107_left.bind (run row18909Orientation.signs 32 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593729364539253215361526532639021303210539792a5a29392532153a3526052653275a17491a291a9717251905150316390a397639753977593719343919031))).map Grid.toRows)
private def box18909_1_gram108_run0 : Option (Grid 12) := box18909_1_gram108_run0Rows.map Grid.ofRows
private theorem box18909_1_gram108_run0_eq : (box18909_1_gram107_left.bind (run row18909Orientation.signs 32 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593729364539253215361526532639021303210539792a5a29392532153a3526052653275a17491a291a9717251905150316390a397639753977593719343919031)) = box18909_1_gram108_run0 := by decide +kernel

private def box18909_1_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram108_run0.bind (run row18909Orientation.signs 22 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593))).map Grid.toRows)
private def box18909_1_gram108_run32 : Option (Grid 12) := box18909_1_gram108_run32Rows.map Grid.ofRows
private theorem box18909_1_gram108_run32_eq : (box18909_1_gram108_run0.bind (run row18909Orientation.signs 22 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593)) = box18909_1_gram108_run32 := by decide +kernel

private theorem box18909_1_gram108_run : box18909_1_gram107_left.bind (run row18909Orientation.signs 54 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593729364539253215361526532639021303210539792a5a29392532153a3526052653275a17491a291a9717251905150316390a397639753977593719343919031) = box18909_1_gram108_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593729364539253215361526532639021303210539792a5a29392532153a3526052653275a17491a291a9717251905150316390a397639753977593719343919031 box18909_1_gram108_run0_eq (box18909_1_gram108_run32_eq)

def box18909_1_gram108 : Tree 12 := .close 54 0x91729162713292a172a1a291926172612130321021966194647261727691427121303210429672a561947593729364539253215361526532639021303210539792a5a29392532153a3526052653275a17491a291a9717251905150316390a397639753977593719343919031
private theorem box18909_1_gram108_checked : box18909_1_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram108_run (by decide +kernel)

private def box18909_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram107_right.bind (run row18909Orientation.signs 32 0x9162615265329132926121303210219661946471649761947691649761727691617272a17691a27176a1a691729361526532749163909230659371937291923190316390))).map Grid.toRows)
private def box18909_1_gram109_run0 : Option (Grid 12) := box18909_1_gram109_run0Rows.map Grid.ofRows
private theorem box18909_1_gram109_run0_eq : (box18909_1_gram107_right.bind (run row18909Orientation.signs 32 0x9162615265329132926121303210219661946471649761947691649761727691617272a17691a27176a1a691729361526532749163909230659371937291923190316390)) = box18909_1_gram109_run0 := by decide +kernel

private def box18909_1_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram109_run0.bind (run row18909Orientation.signs 2 0x91626152))).map Grid.toRows)
private def box18909_1_gram109_run32 : Option (Grid 12) := box18909_1_gram109_run32Rows.map Grid.ofRows
private theorem box18909_1_gram109_run32_eq : (box18909_1_gram109_run0.bind (run row18909Orientation.signs 2 0x91626152)) = box18909_1_gram109_run32 := by decide +kernel

private theorem box18909_1_gram109_run : box18909_1_gram107_right.bind (run row18909Orientation.signs 34 0x9162615265329132926121303210219661946471649761947691649761727691617272a17691a27176a1a691729361526532749163909230659371937291923190316390) = box18909_1_gram109_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x9162615265329132926121303210219661946471649761947691649761727691617272a17691a27176a1a691729361526532749163909230659371937291923190316390 box18909_1_gram109_run0_eq (box18909_1_gram109_run32_eq)

def box18909_1_gram109 : Tree 12 := .close 34 0x9162615265329132926121303210219661946471649761947691649761727691617272a17691a27176a1a691729361526532749163909230659371937291923190316390
private theorem box18909_1_gram109_checked : box18909_1_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram109_run (by decide +kernel)

def box18909_1_gram107 : Tree 12 := .split 13 0xa19575a1a971a9514251a195725375915491a971a95192519051 3 9 (-85872992000668) box18909_1_gram108 box18909_1_gram109
private theorem box18909_1_gram107_checked : box18909_1_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram105_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram107_run box18909_1_gram107_left_eq box18909_1_gram107_right_eq box18909_1_gram108_checked box18909_1_gram109_checked

def box18909_1_gram105 : Tree 12 := .split 7 0xa195a971a951a195a971a951a195 1 9 (46793312921539) box18909_1_gram106 box18909_1_gram107
private theorem box18909_1_gram105_checked : box18909_1_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram105_run box18909_1_gram105_left_eq box18909_1_gram105_right_eq box18909_1_gram106_checked box18909_1_gram107_checked

def box18909_1_gram93 : Tree 12 := .split 1 0x6397 5 9 (87496844437333) box18909_1_gram94 box18909_1_gram105
private theorem box18909_1_gram93_checked : box18909_1_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram92_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram93_run box18909_1_gram93_left_eq box18909_1_gram93_right_eq box18909_1_gram94_checked box18909_1_gram105_checked

private theorem box18909_1_gram110_run : box18909_1_gram92_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram92_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram92_right

private def box18909_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram92_right 0 0 5 9 (87496844437333) false).map Grid.toRows)
private def box18909_1_gram110_left : Option (Grid 12) := box18909_1_gram110_leftRows.map Grid.ofRows
private theorem box18909_1_gram110_left_eq : splitChild? row18909Orientation.signs box18909_1_gram92_right 0 0 5 9 (87496844437333) false = box18909_1_gram110_left := by decide +kernel

private def box18909_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram92_right 0 0 5 9 (87496844437333) true).map Grid.toRows)
private def box18909_1_gram110_right : Option (Grid 12) := box18909_1_gram110_rightRows.map Grid.ofRows
private theorem box18909_1_gram110_right_eq : splitChild? row18909Orientation.signs box18909_1_gram92_right 0 0 5 9 (87496844437333) true = box18909_1_gram110_right := by decide +kernel

private theorem box18909_1_gram111_run : box18909_1_gram110_left.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram110_left :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram110_left

private def box18909_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram110_left 0 0 1 9 (46793312921539) false).map Grid.toRows)
private def box18909_1_gram111_left : Option (Grid 12) := box18909_1_gram111_leftRows.map Grid.ofRows
private theorem box18909_1_gram111_left_eq : splitChild? row18909Orientation.signs box18909_1_gram110_left 0 0 1 9 (46793312921539) false = box18909_1_gram111_left := by decide +kernel

private def box18909_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram110_left 0 0 1 9 (46793312921539) true).map Grid.toRows)
private def box18909_1_gram111_right : Option (Grid 12) := box18909_1_gram111_rightRows.map Grid.ofRows
private theorem box18909_1_gram111_right_eq : splitChild? row18909Orientation.signs box18909_1_gram110_left 0 0 1 9 (46793312921539) true = box18909_1_gram111_right := by decide +kernel

private def box18909_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram111_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251))).map Grid.toRows)
private def box18909_1_gram112_run0 : Option (Grid 12) := box18909_1_gram112_run0Rows.map Grid.ofRows
private theorem box18909_1_gram112_run0_eq : (box18909_1_gram111_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251)) = box18909_1_gram112_run0 := by decide +kernel

private theorem box18909_1_gram112_run : box18909_1_gram111_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251) = box18909_1_gram112_run0 :=
  box18909_1_gram112_run0_eq

def box18909_1_gram112 : Tree 12 := .close 6 0x915292312130321021939251
private theorem box18909_1_gram112_checked : box18909_1_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram112_run (by decide +kernel)

private def box18909_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram111_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032102130321043952153549153919051))).map Grid.toRows)
private def box18909_1_gram113_run0 : Option (Grid 12) := box18909_1_gram113_run0Rows.map Grid.ofRows
private theorem box18909_1_gram113_run0_eq : (box18909_1_gram111_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032102130321043952153549153919051)) = box18909_1_gram113_run0 := by decide +kernel

private theorem box18909_1_gram113_run : box18909_1_gram111_right.bind (run row18909Orientation.signs 14 0x92532153213032102153213032102130321043952153549153919051) = box18909_1_gram113_run0 :=
  box18909_1_gram113_run0_eq

private def box18909_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram113_run0 0 0 3 9 (-38411486819983) false).map Grid.toRows)
private def box18909_1_gram113_left : Option (Grid 12) := box18909_1_gram113_leftRows.map Grid.ofRows
private theorem box18909_1_gram113_left_eq : splitChild? row18909Orientation.signs box18909_1_gram113_run0 0 0 3 9 (-38411486819983) false = box18909_1_gram113_left := by decide +kernel

private def box18909_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram113_run0 0 0 3 9 (-38411486819983) true).map Grid.toRows)
private def box18909_1_gram113_right : Option (Grid 12) := box18909_1_gram113_rightRows.map Grid.ofRows
private theorem box18909_1_gram113_right_eq : splitChild? row18909Orientation.signs box18909_1_gram113_run0 0 0 3 9 (-38411486819983) true = box18909_1_gram113_right := by decide +kernel

private def box18909_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram113_left.bind (run row18909Orientation.signs 22 0x9532926192312130321021966152653263916194659364936392639092536052439190519031502121303210))).map Grid.toRows)
private def box18909_1_gram114_run0 : Option (Grid 12) := box18909_1_gram114_run0Rows.map Grid.ofRows
private theorem box18909_1_gram114_run0_eq : (box18909_1_gram113_left.bind (run row18909Orientation.signs 22 0x9532926192312130321021966152653263916194659364936392639092536052439190519031502121303210)) = box18909_1_gram114_run0 := by decide +kernel

private theorem box18909_1_gram114_run : box18909_1_gram113_left.bind (run row18909Orientation.signs 22 0x9532926192312130321021966152653263916194659364936392639092536052439190519031502121303210) = box18909_1_gram114_run0 :=
  box18909_1_gram114_run0_eq

def box18909_1_gram114 : Tree 12 := .close 22 0x9532926192312130321021966152653263916194659364936392639092536052439190519031502121303210
private theorem box18909_1_gram114_checked : box18909_1_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram113_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram114_run (by decide +kernel)

private def box18909_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram113_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619392536392439192316390))).map Grid.toRows)
private def box18909_1_gram115_run0 : Option (Grid 12) := box18909_1_gram115_run0Rows.map Grid.ofRows
private theorem box18909_1_gram115_run0_eq : (box18909_1_gram113_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619392536392439192316390)) = box18909_1_gram115_run0 := by decide +kernel

private theorem box18909_1_gram115_run : box18909_1_gram113_right.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619392536392439192316390) = box18909_1_gram115_run0 :=
  box18909_1_gram115_run0_eq

def box18909_1_gram115 : Tree 12 := .close 13 0x4321213032104296219661946493619392536392439192316390
private theorem box18909_1_gram115_checked : box18909_1_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram115_run (by decide +kernel)

def box18909_1_gram113 : Tree 12 := .split 14 0x92532153213032102153213032102130321043952153549153919051 3 9 (-38411486819983) box18909_1_gram114 box18909_1_gram115
private theorem box18909_1_gram113_checked : box18909_1_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram113_run box18909_1_gram113_left_eq box18909_1_gram113_right_eq box18909_1_gram114_checked box18909_1_gram115_checked

def box18909_1_gram111 : Tree 12 := .split 0 0x0 1 9 (46793312921539) box18909_1_gram112 box18909_1_gram113
private theorem box18909_1_gram111_checked : box18909_1_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram111_run box18909_1_gram111_left_eq box18909_1_gram111_right_eq box18909_1_gram112_checked box18909_1_gram113_checked

private def box18909_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram110_right.bind (run row18909Orientation.signs 25 0x2196619464936392619261529251923121306320321021939253659260529132925192319321502121303210659321939253))).map Grid.toRows)
private def box18909_1_gram116_run0 : Option (Grid 12) := box18909_1_gram116_run0Rows.map Grid.ofRows
private theorem box18909_1_gram116_run0_eq : (box18909_1_gram110_right.bind (run row18909Orientation.signs 25 0x2196619464936392619261529251923121306320321021939253659260529132925192319321502121303210659321939253)) = box18909_1_gram116_run0 := by decide +kernel

private theorem box18909_1_gram116_run : box18909_1_gram110_right.bind (run row18909Orientation.signs 25 0x2196619464936392619261529251923121306320321021939253659260529132925192319321502121303210659321939253) = box18909_1_gram116_run0 :=
  box18909_1_gram116_run0_eq

def box18909_1_gram116 : Tree 12 := .close 25 0x2196619464936392619261529251923121306320321021939253659260529132925192319321502121303210659321939253
private theorem box18909_1_gram116_checked : box18909_1_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram110_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram116_run (by decide +kernel)

def box18909_1_gram110 : Tree 12 := .split 0 0x0 5 9 (87496844437333) box18909_1_gram111 box18909_1_gram116
private theorem box18909_1_gram110_checked : box18909_1_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram92_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram110_run box18909_1_gram110_left_eq box18909_1_gram110_right_eq box18909_1_gram111_checked box18909_1_gram116_checked

def box18909_1_gram92 : Tree 12 := .split 1 0x6194 3 9 (-62142239410325) box18909_1_gram93 box18909_1_gram110
theorem box18909_1_gram92_checked : box18909_1_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram91_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram92_run box18909_1_gram92_left_eq box18909_1_gram92_right_eq box18909_1_gram93_checked box18909_1_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
