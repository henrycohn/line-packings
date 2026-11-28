module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram111_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_3_gram112_run0 : Option (Grid 12) := box18909_3_gram112_run0Rows.map Grid.ofRows
private theorem box18909_3_gram112_run0_eq : (box18909_3_gram111_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_3_gram112_run0 := by decide +kernel

private theorem box18909_3_gram112_run : box18909_3_gram111_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_3_gram112_run0 :=
  box18909_3_gram112_run0_eq

private def box18909_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram112_run0 0 0 3 9 (-63937605559043) false).map Grid.toRows)
private def box18909_3_gram112_left : Option (Grid 12) := box18909_3_gram112_leftRows.map Grid.ofRows
private theorem box18909_3_gram112_left_eq : splitChild? row18909Orientation.signs box18909_3_gram112_run0 0 0 3 9 (-63937605559043) false = box18909_3_gram112_left := by decide +kernel

private def box18909_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram112_run0 0 0 3 9 (-63937605559043) true).map Grid.toRows)
private def box18909_3_gram112_right : Option (Grid 12) := box18909_3_gram112_rightRows.map Grid.ofRows
private theorem box18909_3_gram112_right_eq : splitChild? row18909Orientation.signs box18909_3_gram112_run0 0 0 3 9 (-63937605559043) true = box18909_3_gram112_right := by decide +kernel

private def box18909_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram112_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_3_gram113_run0 : Option (Grid 12) := box18909_3_gram113_run0Rows.map Grid.ofRows
private theorem box18909_3_gram113_run0_eq : (box18909_3_gram112_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_3_gram113_run0 := by decide +kernel

private theorem box18909_3_gram113_run : box18909_3_gram112_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_3_gram113_run0 :=
  box18909_3_gram113_run0_eq

private def box18909_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram113_run0 0 0 5 9 (89908653646550) false).map Grid.toRows)
private def box18909_3_gram113_left : Option (Grid 12) := box18909_3_gram113_leftRows.map Grid.ofRows
private theorem box18909_3_gram113_left_eq : splitChild? row18909Orientation.signs box18909_3_gram113_run0 0 0 5 9 (89908653646550) false = box18909_3_gram113_left := by decide +kernel

private def box18909_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram113_run0 0 0 5 9 (89908653646550) true).map Grid.toRows)
private def box18909_3_gram113_right : Option (Grid 12) := box18909_3_gram113_rightRows.map Grid.ofRows
private theorem box18909_3_gram113_right_eq : splitChild? row18909Orientation.signs box18909_3_gram113_run0 0 0 5 9 (89908653646550) true = box18909_3_gram113_right := by decide +kernel

private def box18909_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram113_left.bind (run row18909Orientation.signs 4 0x7253759392539051))).map Grid.toRows)
private def box18909_3_gram114_run0 : Option (Grid 12) := box18909_3_gram114_run0Rows.map Grid.ofRows
private theorem box18909_3_gram114_run0_eq : (box18909_3_gram113_left.bind (run row18909Orientation.signs 4 0x7253759392539051)) = box18909_3_gram114_run0 := by decide +kernel

private theorem box18909_3_gram114_run : box18909_3_gram113_left.bind (run row18909Orientation.signs 4 0x7253759392539051) = box18909_3_gram114_run0 :=
  box18909_3_gram114_run0_eq

private def box18909_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram114_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram114_left : Option (Grid 12) := box18909_3_gram114_leftRows.map Grid.ofRows
private theorem box18909_3_gram114_left_eq : splitChild? row18909Orientation.signs box18909_3_gram114_run0 0 0 1 9 (48443721985747) false = box18909_3_gram114_left := by decide +kernel

private def box18909_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram114_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram114_right : Option (Grid 12) := box18909_3_gram114_rightRows.map Grid.ofRows
private theorem box18909_3_gram114_right_eq : splitChild? row18909Orientation.signs box18909_3_gram114_run0 0 0 1 9 (48443721985747) true = box18909_3_gram114_right := by decide +kernel

private def box18909_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram114_left.bind (run row18909Orientation.signs 7 0xa195425161947491549172919251))).map Grid.toRows)
private def box18909_3_gram115_run0 : Option (Grid 12) := box18909_3_gram115_run0Rows.map Grid.ofRows
private theorem box18909_3_gram115_run0_eq : (box18909_3_gram114_left.bind (run row18909Orientation.signs 7 0xa195425161947491549172919251)) = box18909_3_gram115_run0 := by decide +kernel

private theorem box18909_3_gram115_run : box18909_3_gram114_left.bind (run row18909Orientation.signs 7 0xa195425161947491549172919251) = box18909_3_gram115_run0 :=
  box18909_3_gram115_run0_eq

private def box18909_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram115_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram115_left : Option (Grid 12) := box18909_3_gram115_leftRows.map Grid.ofRows
private theorem box18909_3_gram115_left_eq : splitChild? row18909Orientation.signs box18909_3_gram115_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram115_left := by decide +kernel

private def box18909_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram115_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram115_right : Option (Grid 12) := box18909_3_gram115_rightRows.map Grid.ofRows
private theorem box18909_3_gram115_right_eq : splitChild? row18909Orientation.signs box18909_3_gram115_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram115_right := by decide +kernel

private def box18909_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram115_left.bind (run row18909Orientation.signs 32 0x4296647242966472769142966472617272a1a971423121303210429692a5a19576916491a291a9716395a1952153617272a17691a291a971a195615265327491a971639063977293719343919031))).map Grid.toRows)
private def box18909_3_gram116_run0 : Option (Grid 12) := box18909_3_gram116_run0Rows.map Grid.ofRows
private theorem box18909_3_gram116_run0_eq : (box18909_3_gram115_left.bind (run row18909Orientation.signs 32 0x4296647242966472769142966472617272a1a971423121303210429692a5a19576916491a291a9716395a1952153617272a17691a291a971a195615265327491a971639063977293719343919031)) = box18909_3_gram116_run0 := by decide +kernel

private def box18909_3_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram116_run0.bind (run row18909Orientation.signs 7 0x4296647242966472769142966472))).map Grid.toRows)
private def box18909_3_gram116_run32 : Option (Grid 12) := box18909_3_gram116_run32Rows.map Grid.ofRows
private theorem box18909_3_gram116_run32_eq : (box18909_3_gram116_run0.bind (run row18909Orientation.signs 7 0x4296647242966472769142966472)) = box18909_3_gram116_run32 := by decide +kernel

private theorem box18909_3_gram116_run : box18909_3_gram115_left.bind (run row18909Orientation.signs 39 0x4296647242966472769142966472617272a1a971423121303210429692a5a19576916491a291a9716395a1952153617272a17691a291a971a195615265327491a971639063977293719343919031) = box18909_3_gram116_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x4296647242966472769142966472617272a1a971423121303210429692a5a19576916491a291a9716395a1952153617272a17691a291a971a195615265327491a971639063977293719343919031 box18909_3_gram116_run0_eq (box18909_3_gram116_run32_eq)

private def box18909_3_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram116_run32 0 0 5 9 (70935269949845) false).map Grid.toRows)
private def box18909_3_gram116_left : Option (Grid 12) := box18909_3_gram116_leftRows.map Grid.ofRows
private theorem box18909_3_gram116_left_eq : splitChild? row18909Orientation.signs box18909_3_gram116_run32 0 0 5 9 (70935269949845) false = box18909_3_gram116_left := by decide +kernel

private def box18909_3_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram116_run32 0 0 5 9 (70935269949845) true).map Grid.toRows)
private def box18909_3_gram116_right : Option (Grid 12) := box18909_3_gram116_rightRows.map Grid.ofRows
private theorem box18909_3_gram116_right_eq : splitChild? row18909Orientation.signs box18909_3_gram116_run32 0 0 5 9 (70935269949845) true = box18909_3_gram116_right := by decide +kernel

private def box18909_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram116_left.bind (run row18909Orientation.signs 32 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a84021303210539754964296219692a5a4956395a195729381436172a0526532643275a172a1a291a971a95192514051423143215021213032104296219692a56395a195647265325491))).map Grid.toRows)
private def box18909_3_gram117_run0 : Option (Grid 12) := box18909_3_gram117_run0Rows.map Grid.ofRows
private theorem box18909_3_gram117_run0_eq : (box18909_3_gram116_left.bind (run row18909Orientation.signs 32 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a84021303210539754964296219692a5a4956395a195729381436172a0526532643275a172a1a291a971a95192514051423143215021213032104296219692a56395a195647265325491)) = box18909_3_gram117_run0 := by decide +kernel

private def box18909_3_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram117_run0.bind (run row18909Orientation.signs 32 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a8402130321053975496))).map Grid.toRows)
private def box18909_3_gram117_run32 : Option (Grid 12) := box18909_3_gram117_run32Rows.map Grid.ofRows
private theorem box18909_3_gram117_run32_eq : (box18909_3_gram117_run0.bind (run row18909Orientation.signs 32 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a8402130321053975496)) = box18909_3_gram117_run32 := by decide +kernel

private def box18909_3_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram117_run32.bind (run row18909Orientation.signs 29 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296))).map Grid.toRows)
private def box18909_3_gram117_run64 : Option (Grid 12) := box18909_3_gram117_run64Rows.map Grid.ofRows
private theorem box18909_3_gram117_run64_eq : (box18909_3_gram117_run32.bind (run row18909Orientation.signs 29 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296)) = box18909_3_gram117_run64 := by decide +kernel

private theorem box18909_3_gram117_run : box18909_3_gram116_left.bind (run row18909Orientation.signs 93 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a84021303210539754964296219692a5a4956395a195729381436172a0526532643275a172a1a291a971a95192514051423143215021213032104296219692a56395a195647265325491) = box18909_3_gram117_run64 :=
  run_from_eq row18909Orientation.signs 32 61 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a84021303210539754964296219692a5a4956395a195729381436172a0526532643275a172a1a291a971a95192514051423143215021213032104296219692a56395a195647265325491 box18909_3_gram117_run0_eq (run_from_eq row18909Orientation.signs 32 29 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a8402130321053975496 box18909_3_gram117_run32_eq (box18909_3_gram117_run64_eq))

def box18909_3_gram117 : Tree 12 := .close 93 0x986298a1925182312130321086baa6b8a8b682b6b296b265865381436532a691a971a671a841854143212130321086ba5397a8b6b5a654964296219692a58695a49564956395a19585949853865385438143617265326432543275a172a1a6917691a971a671a4519251854143214380a84021303210539754964296219692a5a4956395a195729381436172a0526532643275a172a1a291a971a95192514051423143215021213032104296219692a56395a195647265325491
private theorem box18909_3_gram117_checked : box18909_3_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram116_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram117_run (by decide +kernel)

private def box18909_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram116_right.bind (run row18909Orientation.signs 28 0xa04242a140a1a491a291a951a451a931a431a031432121303210a397429692a591a5a495a19521956472a05272a15491a2917291a9519251))).map Grid.toRows)
private def box18909_3_gram118_run0 : Option (Grid 12) := box18909_3_gram118_run0Rows.map Grid.ofRows
private theorem box18909_3_gram118_run0_eq : (box18909_3_gram116_right.bind (run row18909Orientation.signs 28 0xa04242a140a1a491a291a951a451a931a431a031432121303210a397429692a591a5a495a19521956472a05272a15491a2917291a9519251)) = box18909_3_gram118_run0 := by decide +kernel

private theorem box18909_3_gram118_run : box18909_3_gram116_right.bind (run row18909Orientation.signs 28 0xa04242a140a1a491a291a951a451a931a431a031432121303210a397429692a591a5a495a19521956472a05272a15491a2917291a9519251) = box18909_3_gram118_run0 :=
  box18909_3_gram118_run0_eq

def box18909_3_gram118 : Tree 12 := .close 28 0xa04242a140a1a491a291a951a451a931a431a031432121303210a397429692a591a5a495a19521956472a05272a15491a2917291a9519251
private theorem box18909_3_gram118_checked : box18909_3_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram118_run (by decide +kernel)

def box18909_3_gram116 : Tree 12 := .split 39 0x4296647242966472769142966472617272a1a971423121303210429692a5a19576916491a291a9716395a1952153617272a17691a291a971a195615265327491a971639063977293719343919031 5 9 (70935269949845) box18909_3_gram117 box18909_3_gram118
private theorem box18909_3_gram116_checked : box18909_3_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram116_run box18909_3_gram116_left_eq box18909_3_gram116_right_eq box18909_3_gram117_checked box18909_3_gram118_checked

private def box18909_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram115_right.bind (run row18909Orientation.signs 32 0x986298429832829692869853865385419231823121303210829621939853865385438143543292514321853021303210429621936472769172919251923142315021438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390))).map Grid.toRows)
private def box18909_3_gram119_run0 : Option (Grid 12) := box18909_3_gram119_run0Rows.map Grid.ofRows
private theorem box18909_3_gram119_run0_eq : (box18909_3_gram115_right.bind (run row18909Orientation.signs 32 0x986298429832829692869853865385419231823121303210829621939853865385438143543292514321853021303210429621936472769172919251923142315021438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390)) = box18909_3_gram119_run0 := by decide +kernel

private def box18909_3_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram119_run0.bind (run row18909Orientation.signs 25 0x9862984298328296928698538653854192318231213032108296219398538653854381435432925143218530213032104296))).map Grid.toRows)
private def box18909_3_gram119_run32 : Option (Grid 12) := box18909_3_gram119_run32Rows.map Grid.ofRows
private theorem box18909_3_gram119_run32_eq : (box18909_3_gram119_run0.bind (run row18909Orientation.signs 25 0x9862984298328296928698538653854192318231213032108296219398538653854381435432925143218530213032104296)) = box18909_3_gram119_run32 := by decide +kernel

private theorem box18909_3_gram119_run : box18909_3_gram115_right.bind (run row18909Orientation.signs 57 0x986298429832829692869853865385419231823121303210829621939853865385438143543292514321853021303210429621936472769172919251923142315021438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390) = box18909_3_gram119_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x986298429832829692869853865385419231823121303210829621939853865385438143543292514321853021303210429621936472769172919251923142315021438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390 box18909_3_gram119_run0_eq (box18909_3_gram119_run32_eq)

def box18909_3_gram119 : Tree 12 := .close 57 0x986298429832829692869853865385419231823121303210829621939853865385438143543292514321853021303210429621936472769172919251923142315021438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390
private theorem box18909_3_gram119_checked : box18909_3_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram119_run (by decide +kernel)

def box18909_3_gram115 : Tree 12 := .split 7 0xa195425161947491549172919251 3 9 (-87492275760244) box18909_3_gram116 box18909_3_gram119
private theorem box18909_3_gram115_checked : box18909_3_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram115_run box18909_3_gram115_left_eq box18909_3_gram115_right_eq box18909_3_gram116_checked box18909_3_gram119_checked

private def box18909_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram114_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_3_gram120_run0 : Option (Grid 12) := box18909_3_gram120_run0Rows.map Grid.ofRows
private theorem box18909_3_gram120_run0_eq : (box18909_3_gram114_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_3_gram120_run0 := by decide +kernel

private theorem box18909_3_gram120_run : box18909_3_gram114_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_3_gram120_run0 :=
  box18909_3_gram120_run0_eq

private def box18909_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram120_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram120_left : Option (Grid 12) := box18909_3_gram120_leftRows.map Grid.ofRows
private theorem box18909_3_gram120_left_eq : splitChild? row18909Orientation.signs box18909_3_gram120_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram120_left := by decide +kernel

private def box18909_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram120_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram120_right : Option (Grid 12) := box18909_3_gram120_rightRows.map Grid.ofRows
private theorem box18909_3_gram120_right_eq : splitChild? row18909Orientation.signs box18909_3_gram120_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram120_right := by decide +kernel

private def box18909_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram120_left.bind (run row18909Orientation.signs 16 0x9165619464536532639132102196639561956194645361526532639743916390))).map Grid.toRows)
private def box18909_3_gram121_run0 : Option (Grid 12) := box18909_3_gram121_run0Rows.map Grid.ofRows
private theorem box18909_3_gram121_run0_eq : (box18909_3_gram120_left.bind (run row18909Orientation.signs 16 0x9165619464536532639132102196639561956194645361526532639743916390)) = box18909_3_gram121_run0 := by decide +kernel

private theorem box18909_3_gram121_run : box18909_3_gram120_left.bind (run row18909Orientation.signs 16 0x9165619464536532639132102196639561956194645361526532639743916390) = box18909_3_gram121_run0 :=
  box18909_3_gram121_run0_eq

def box18909_3_gram121 : Tree 12 := .close 16 0x9165619464536532639132102196639561956194645361526532639743916390
private theorem box18909_3_gram121_checked : box18909_3_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram120_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram121_run (by decide +kernel)

private def box18909_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram120_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a19563907193))).map Grid.toRows)
private def box18909_3_gram122_run0 : Option (Grid 12) := box18909_3_gram122_run0Rows.map Grid.ofRows
private theorem box18909_3_gram122_run0_eq : (box18909_3_gram120_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a19563907193)) = box18909_3_gram122_run0 := by decide +kernel

private theorem box18909_3_gram122_run : box18909_3_gram120_right.bind (run row18909Orientation.signs 7 0xa195a971a195a971a19563907193) = box18909_3_gram122_run0 :=
  box18909_3_gram122_run0_eq

private def box18909_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram122_run0 0 0 5 9 (70935269949845) false).map Grid.toRows)
private def box18909_3_gram122_left : Option (Grid 12) := box18909_3_gram122_leftRows.map Grid.ofRows
private theorem box18909_3_gram122_left_eq : splitChild? row18909Orientation.signs box18909_3_gram122_run0 0 0 5 9 (70935269949845) false = box18909_3_gram122_left := by decide +kernel

private def box18909_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram122_run0 0 0 5 9 (70935269949845) true).map Grid.toRows)
private def box18909_3_gram122_right : Option (Grid 12) := box18909_3_gram122_rightRows.map Grid.ofRows
private theorem box18909_3_gram122_right_eq : splitChild? row18909Orientation.signs box18909_3_gram122_run0 0 0 5 9 (70935269949845) true = box18909_3_gram122_right := by decide +kernel

private def box18909_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram122_left.bind (run row18909Orientation.signs 20 0x21966195619464539253653221303210219663956194645361526532659343916390925354919051))).map Grid.toRows)
private def box18909_3_gram123_run0 : Option (Grid 12) := box18909_3_gram123_run0Rows.map Grid.ofRows
private theorem box18909_3_gram123_run0_eq : (box18909_3_gram122_left.bind (run row18909Orientation.signs 20 0x21966195619464539253653221303210219663956194645361526532659343916390925354919051)) = box18909_3_gram123_run0 := by decide +kernel

private theorem box18909_3_gram123_run : box18909_3_gram122_left.bind (run row18909Orientation.signs 20 0x21966195619464539253653221303210219663956194645361526532659343916390925354919051) = box18909_3_gram123_run0 :=
  box18909_3_gram123_run0_eq

def box18909_3_gram123 : Tree 12 := .close 20 0x21966195619464539253653221303210219663956194645361526532659343916390925354919051
private theorem box18909_3_gram123_checked : box18909_3_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram122_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram123_run (by decide +kernel)

private def box18909_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram122_right.bind (run row18909Orientation.signs 29 0x916261526532213032102196619464536392615265323210219692a561946453a971a2516395a195615265324391a9714395a19565939253a971))).map Grid.toRows)
private def box18909_3_gram124_run0 : Option (Grid 12) := box18909_3_gram124_run0Rows.map Grid.ofRows
private theorem box18909_3_gram124_run0_eq : (box18909_3_gram122_right.bind (run row18909Orientation.signs 29 0x916261526532213032102196619464536392615265323210219692a561946453a971a2516395a195615265324391a9714395a19565939253a971)) = box18909_3_gram124_run0 := by decide +kernel

private theorem box18909_3_gram124_run : box18909_3_gram122_right.bind (run row18909Orientation.signs 29 0x916261526532213032102196619464536392615265323210219692a561946453a971a2516395a195615265324391a9714395a19565939253a971) = box18909_3_gram124_run0 :=
  box18909_3_gram124_run0_eq

def box18909_3_gram124 : Tree 12 := .close 29 0x916261526532213032102196619464536392615265323210219692a561946453a971a2516395a195615265324391a9714395a19565939253a971
private theorem box18909_3_gram124_checked : box18909_3_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram124_run (by decide +kernel)

def box18909_3_gram122 : Tree 12 := .split 7 0xa195a971a195a971a19563907193 5 9 (70935269949845) box18909_3_gram123 box18909_3_gram124
private theorem box18909_3_gram122_checked : box18909_3_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram120_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram122_run box18909_3_gram122_left_eq box18909_3_gram122_right_eq box18909_3_gram123_checked box18909_3_gram124_checked

def box18909_3_gram120 : Tree 12 := .split 2 0x54919051 3 9 (-87492275760244) box18909_3_gram121 box18909_3_gram122
private theorem box18909_3_gram120_checked : box18909_3_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram120_run box18909_3_gram120_left_eq box18909_3_gram120_right_eq box18909_3_gram121_checked box18909_3_gram122_checked

def box18909_3_gram114 : Tree 12 := .split 4 0x7253759392539051 1 9 (48443721985747) box18909_3_gram115 box18909_3_gram120
private theorem box18909_3_gram114_checked : box18909_3_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram114_run box18909_3_gram114_left_eq box18909_3_gram114_right_eq box18909_3_gram115_checked box18909_3_gram120_checked

private def box18909_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram113_right.bind (run row18909Orientation.signs 6 0xa195a971a951a195a971a195))).map Grid.toRows)
private def box18909_3_gram125_run0 : Option (Grid 12) := box18909_3_gram125_run0Rows.map Grid.ofRows
private theorem box18909_3_gram125_run0_eq : (box18909_3_gram113_right.bind (run row18909Orientation.signs 6 0xa195a971a951a195a971a195)) = box18909_3_gram125_run0 := by decide +kernel

private theorem box18909_3_gram125_run : box18909_3_gram113_right.bind (run row18909Orientation.signs 6 0xa195a971a951a195a971a195) = box18909_3_gram125_run0 :=
  box18909_3_gram125_run0_eq

private def box18909_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram125_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram125_left : Option (Grid 12) := box18909_3_gram125_leftRows.map Grid.ofRows
private theorem box18909_3_gram125_left_eq : splitChild? row18909Orientation.signs box18909_3_gram125_run0 0 0 1 9 (48443721985747) false = box18909_3_gram125_left := by decide +kernel

private def box18909_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram125_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram125_right : Option (Grid 12) := box18909_3_gram125_rightRows.map Grid.ofRows
private theorem box18909_3_gram125_right_eq : splitChild? row18909Orientation.signs box18909_3_gram125_run0 0 0 1 9 (48443721985747) true = box18909_3_gram125_right := by decide +kernel

private def box18909_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram125_left.bind (run row18909Orientation.signs 17 0xa93193a7a397a195a352a291a971a95192512130321091a5a1952193a971a9519251))).map Grid.toRows)
private def box18909_3_gram126_run0 : Option (Grid 12) := box18909_3_gram126_run0Rows.map Grid.ofRows
private theorem box18909_3_gram126_run0_eq : (box18909_3_gram125_left.bind (run row18909Orientation.signs 17 0xa93193a7a397a195a352a291a971a95192512130321091a5a1952193a971a9519251)) = box18909_3_gram126_run0 := by decide +kernel

private theorem box18909_3_gram126_run : box18909_3_gram125_left.bind (run row18909Orientation.signs 17 0xa93193a7a397a195a352a291a971a95192512130321091a5a1952193a971a9519251) = box18909_3_gram126_run0 :=
  box18909_3_gram126_run0_eq

def box18909_3_gram126 : Tree 12 := .close 17 0xa93193a7a397a195a352a291a971a95192512130321091a5a1952193a971a9519251
private theorem box18909_3_gram126_checked : box18909_3_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram126_run (by decide +kernel)

private def box18909_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram125_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a951a195a971a951a195a971a951a19554919051))).map Grid.toRows)
private def box18909_3_gram127_run0 : Option (Grid 12) := box18909_3_gram127_run0Rows.map Grid.ofRows
private theorem box18909_3_gram127_run0_eq : (box18909_3_gram125_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a951a195a971a951a195a971a951a19554919051)) = box18909_3_gram127_run0 := by decide +kernel

private theorem box18909_3_gram127_run : box18909_3_gram125_right.bind (run row18909Orientation.signs 13 0xa19575a1a971a951a195a971a951a195a971a951a19554919051) = box18909_3_gram127_run0 :=
  box18909_3_gram127_run0_eq

private def box18909_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram127_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram127_left : Option (Grid 12) := box18909_3_gram127_leftRows.map Grid.ofRows
private theorem box18909_3_gram127_left_eq : splitChild? row18909Orientation.signs box18909_3_gram127_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram127_left := by decide +kernel

private def box18909_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram127_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram127_right : Option (Grid 12) := box18909_3_gram127_rightRows.map Grid.ofRows
private theorem box18909_3_gram127_right_eq : splitChild? row18909Orientation.signs box18909_3_gram127_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram127_right := by decide +kernel

private def box18909_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram127_left.bind (run row18909Orientation.signs 32 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a1905150316390438021303210539792a5a29392532153a35261526052653275a17491a291a97172519051405150316390a39763975397759365937193925343919031))).map Grid.toRows)
private def box18909_3_gram128_run0 : Option (Grid 12) := box18909_3_gram128_run0Rows.map Grid.ofRows
private theorem box18909_3_gram128_run0_eq : (box18909_3_gram127_left.bind (run row18909Orientation.signs 32 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a1905150316390438021303210539792a5a29392532153a35261526052653275a17491a291a97172519051405150316390a39763975397759365937193925343919031)) = box18909_3_gram128_run0 := by decide +kernel

private def box18909_3_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram128_run0.bind (run row18909Orientation.signs 32 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a19051))).map Grid.toRows)
private def box18909_3_gram128_run32 : Option (Grid 12) := box18909_3_gram128_run32Rows.map Grid.ofRows
private theorem box18909_3_gram128_run32_eq : (box18909_3_gram128_run0.bind (run row18909Orientation.signs 32 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a19051)) = box18909_3_gram128_run32 := by decide +kernel

private def box18909_3_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram128_run32.bind (run row18909Orientation.signs 26 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a29192616451))).map Grid.toRows)
private def box18909_3_gram128_run64 : Option (Grid 12) := box18909_3_gram128_run64Rows.map Grid.ofRows
private theorem box18909_3_gram128_run64_eq : (box18909_3_gram128_run32.bind (run row18909Orientation.signs 26 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a29192616451)) = box18909_3_gram128_run64 := by decide +kernel

private theorem box18909_3_gram128_run : box18909_3_gram127_left.bind (run row18909Orientation.signs 90 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a1905150316390438021303210539792a5a29392532153a35261526052653275a17491a291a97172519051405150316390a39763975397759365937193925343919031) = box18909_3_gram128_run64 :=
  run_from_eq row18909Orientation.signs 32 58 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a1905150316390438021303210539792a5a29392532153a35261526052653275a17491a291a97172519051405150316390a39763975397759365937193925343919031 box18909_3_gram128_run0_eq (run_from_eq row18909Orientation.signs 32 26 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a19051 box18909_3_gram128_run32_eq (box18909_3_gram128_run64_eq))

def box18909_3_gram128 : Tree 12 := .close 90 0x926392436392937292a172a1a29142919261425163214321213032104296219692a56194a973a352615265326391a2919261645121303210219661946152653263916471926121303210619464532153637261526532769163902130321072a56194759372936453215361526052653276a1905150316390438021303210539792a5a29392532153a35261526052653275a17491a291a97172519051405150316390a39763975397759365937193925343919031
private theorem box18909_3_gram128_checked : box18909_3_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram127_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram128_run (by decide +kernel)

private def box18909_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram127_right.bind (run row18909Orientation.signs 12 0x615265327491729172516390759365937193925390316390))).map Grid.toRows)
private def box18909_3_gram129_run0 : Option (Grid 12) := box18909_3_gram129_run0Rows.map Grid.ofRows
private theorem box18909_3_gram129_run0_eq : (box18909_3_gram127_right.bind (run row18909Orientation.signs 12 0x615265327491729172516390759365937193925390316390)) = box18909_3_gram129_run0 := by decide +kernel

private theorem box18909_3_gram129_run : box18909_3_gram127_right.bind (run row18909Orientation.signs 12 0x615265327491729172516390759365937193925390316390) = box18909_3_gram129_run0 :=
  box18909_3_gram129_run0_eq

private def box18909_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram129_run0 0 0 5 9 (108882037343255) false).map Grid.toRows)
private def box18909_3_gram129_left : Option (Grid 12) := box18909_3_gram129_leftRows.map Grid.ofRows
private theorem box18909_3_gram129_left_eq : splitChild? row18909Orientation.signs box18909_3_gram129_run0 0 0 5 9 (108882037343255) false = box18909_3_gram129_left := by decide +kernel

private def box18909_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram129_run0 0 0 5 9 (108882037343255) true).map Grid.toRows)
private def box18909_3_gram129_right : Option (Grid 12) := box18909_3_gram129_rightRows.map Grid.ofRows
private theorem box18909_3_gram129_right_eq : splitChild? row18909Orientation.signs box18909_3_gram129_run0 0 0 5 9 (108882037343255) true = box18909_3_gram129_right := by decide +kernel

private def box18909_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram129_left.bind (run row18909Orientation.signs 28 0x312021966194647261727691429664757593729361727691617275a172a1769192a5a195729376a1a691a291a971a95142314395a1955491))).map Grid.toRows)
private def box18909_3_gram130_run0 : Option (Grid 12) := box18909_3_gram130_run0Rows.map Grid.ofRows
private theorem box18909_3_gram130_run0_eq : (box18909_3_gram129_left.bind (run row18909Orientation.signs 28 0x312021966194647261727691429664757593729361727691617275a172a1769192a5a195729376a1a691a291a971a95142314395a1955491)) = box18909_3_gram130_run0 := by decide +kernel

private theorem box18909_3_gram130_run : box18909_3_gram129_left.bind (run row18909Orientation.signs 28 0x312021966194647261727691429664757593729361727691617275a172a1769192a5a195729376a1a691a291a971a95142314395a1955491) = box18909_3_gram130_run0 :=
  box18909_3_gram130_run0_eq

def box18909_3_gram130 : Tree 12 := .close 28 0x312021966194647261727691429664757593729361727691617275a172a1769192a5a195729376a1a691a291a971a95142314395a1955491
private theorem box18909_3_gram130_checked : box18909_3_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram129_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram130_run (by decide +kernel)

private def box18909_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram129_right.bind (run row18909Orientation.signs 9 0x91a5a19393a1a391a951a931a397a195a951))).map Grid.toRows)
private def box18909_3_gram131_run0 : Option (Grid 12) := box18909_3_gram131_run0Rows.map Grid.ofRows
private theorem box18909_3_gram131_run0_eq : (box18909_3_gram129_right.bind (run row18909Orientation.signs 9 0x91a5a19393a1a391a951a931a397a195a951)) = box18909_3_gram131_run0 := by decide +kernel

private theorem box18909_3_gram131_run : box18909_3_gram129_right.bind (run row18909Orientation.signs 9 0x91a5a19393a1a391a951a931a397a195a951) = box18909_3_gram131_run0 :=
  box18909_3_gram131_run0_eq

def box18909_3_gram131 : Tree 12 := .close 9 0x91a5a19393a1a391a951a931a397a195a951
private theorem box18909_3_gram131_checked : box18909_3_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram131_run (by decide +kernel)

def box18909_3_gram129 : Tree 12 := .split 12 0x615265327491729172516390759365937193925390316390 5 9 (108882037343255) box18909_3_gram130 box18909_3_gram131
private theorem box18909_3_gram129_checked : box18909_3_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram127_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram129_run box18909_3_gram129_left_eq box18909_3_gram129_right_eq box18909_3_gram130_checked box18909_3_gram131_checked

def box18909_3_gram127 : Tree 12 := .split 13 0xa19575a1a971a951a195a971a951a195a971a951a19554919051 3 9 (-87492275760244) box18909_3_gram128 box18909_3_gram129
private theorem box18909_3_gram127_checked : box18909_3_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram127_run box18909_3_gram127_left_eq box18909_3_gram127_right_eq box18909_3_gram128_checked box18909_3_gram129_checked

def box18909_3_gram125 : Tree 12 := .split 6 0xa195a971a951a195a971a195 1 9 (48443721985747) box18909_3_gram126 box18909_3_gram127
private theorem box18909_3_gram125_checked : box18909_3_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram113_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram125_run box18909_3_gram125_left_eq box18909_3_gram125_right_eq box18909_3_gram126_checked box18909_3_gram127_checked

def box18909_3_gram113 : Tree 12 := .split 1 0x6397 5 9 (89908653646550) box18909_3_gram114 box18909_3_gram125
private theorem box18909_3_gram113_checked : box18909_3_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram112_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram113_run box18909_3_gram113_left_eq box18909_3_gram113_right_eq box18909_3_gram114_checked box18909_3_gram125_checked

private def box18909_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram112_right.bind (run row18909Orientation.signs 1 0x9231))).map Grid.toRows)
private def box18909_3_gram132_run0 : Option (Grid 12) := box18909_3_gram132_run0Rows.map Grid.ofRows
private theorem box18909_3_gram132_run0_eq : (box18909_3_gram112_right.bind (run row18909Orientation.signs 1 0x9231)) = box18909_3_gram132_run0 := by decide +kernel

private theorem box18909_3_gram132_run : box18909_3_gram112_right.bind (run row18909Orientation.signs 1 0x9231) = box18909_3_gram132_run0 :=
  box18909_3_gram132_run0_eq

private def box18909_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram132_run0 0 0 5 9 (89908653646550) false).map Grid.toRows)
private def box18909_3_gram132_left : Option (Grid 12) := box18909_3_gram132_leftRows.map Grid.ofRows
private theorem box18909_3_gram132_left_eq : splitChild? row18909Orientation.signs box18909_3_gram132_run0 0 0 5 9 (89908653646550) false = box18909_3_gram132_left := by decide +kernel

private def box18909_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram132_run0 0 0 5 9 (89908653646550) true).map Grid.toRows)
private def box18909_3_gram132_right : Option (Grid 12) := box18909_3_gram132_rightRows.map Grid.ofRows
private theorem box18909_3_gram132_right_eq : splitChild? row18909Orientation.signs box18909_3_gram132_run0 0 0 5 9 (89908653646550) true = box18909_3_gram132_right := by decide +kernel

private def box18909_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram132_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_3_gram133_run0 : Option (Grid 12) := box18909_3_gram133_run0Rows.map Grid.ofRows
private theorem box18909_3_gram133_run0_eq : (box18909_3_gram132_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_3_gram133_run0 := by decide +kernel

private theorem box18909_3_gram133_run : box18909_3_gram132_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_3_gram133_run0 :=
  box18909_3_gram133_run0_eq

private def box18909_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram133_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram133_left : Option (Grid 12) := box18909_3_gram133_leftRows.map Grid.ofRows
private theorem box18909_3_gram133_left_eq : splitChild? row18909Orientation.signs box18909_3_gram133_run0 0 0 1 9 (48443721985747) false = box18909_3_gram133_left := by decide +kernel

private def box18909_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram133_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram133_right : Option (Grid 12) := box18909_3_gram133_rightRows.map Grid.ofRows
private theorem box18909_3_gram133_right_eq : splitChild? row18909Orientation.signs box18909_3_gram133_run0 0 0 1 9 (48443721985747) true = box18909_3_gram133_right := by decide +kernel

private def box18909_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram133_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251))).map Grid.toRows)
private def box18909_3_gram134_run0 : Option (Grid 12) := box18909_3_gram134_run0Rows.map Grid.ofRows
private theorem box18909_3_gram134_run0_eq : (box18909_3_gram133_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251)) = box18909_3_gram134_run0 := by decide +kernel

private theorem box18909_3_gram134_run : box18909_3_gram133_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251) = box18909_3_gram134_run0 :=
  box18909_3_gram134_run0_eq

def box18909_3_gram134 : Tree 12 := .close 6 0x915292312130321021939251
private theorem box18909_3_gram134_checked : box18909_3_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram133_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram134_run (by decide +kernel)

private def box18909_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram133_right.bind (run row18909Orientation.signs 11 0x60525021213032104395925321535491539190519031))).map Grid.toRows)
private def box18909_3_gram135_run0 : Option (Grid 12) := box18909_3_gram135_run0Rows.map Grid.ofRows
private theorem box18909_3_gram135_run0_eq : (box18909_3_gram133_right.bind (run row18909Orientation.signs 11 0x60525021213032104395925321535491539190519031)) = box18909_3_gram135_run0 := by decide +kernel

private theorem box18909_3_gram135_run : box18909_3_gram133_right.bind (run row18909Orientation.signs 11 0x60525021213032104395925321535491539190519031) = box18909_3_gram135_run0 :=
  box18909_3_gram135_run0_eq

private def box18909_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram135_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram135_left : Option (Grid 12) := box18909_3_gram135_leftRows.map Grid.ofRows
private theorem box18909_3_gram135_left_eq : splitChild? row18909Orientation.signs box18909_3_gram135_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram135_left := by decide +kernel

private def box18909_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram135_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram135_right : Option (Grid 12) := box18909_3_gram135_rightRows.map Grid.ofRows
private theorem box18909_3_gram135_right_eq : splitChild? row18909Orientation.signs box18909_3_gram135_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram135_right := by decide +kernel

private def box18909_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram135_left.bind (run row18909Orientation.signs 6 0x639092534391903121303210))).map Grid.toRows)
private def box18909_3_gram136_run0 : Option (Grid 12) := box18909_3_gram136_run0Rows.map Grid.ofRows
private theorem box18909_3_gram136_run0_eq : (box18909_3_gram135_left.bind (run row18909Orientation.signs 6 0x639092534391903121303210)) = box18909_3_gram136_run0 := by decide +kernel

private theorem box18909_3_gram136_run : box18909_3_gram135_left.bind (run row18909Orientation.signs 6 0x639092534391903121303210) = box18909_3_gram136_run0 :=
  box18909_3_gram136_run0_eq

private def box18909_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram136_run0 0 0 5 9 (70935269949845) false).map Grid.toRows)
private def box18909_3_gram136_left : Option (Grid 12) := box18909_3_gram136_leftRows.map Grid.ofRows
private theorem box18909_3_gram136_left_eq : splitChild? row18909Orientation.signs box18909_3_gram136_run0 0 0 5 9 (70935269949845) false = box18909_3_gram136_left := by decide +kernel

private def box18909_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram136_run0 0 0 5 9 (70935269949845) true).map Grid.toRows)
private def box18909_3_gram136_right : Option (Grid 12) := box18909_3_gram136_rightRows.map Grid.ofRows
private theorem box18909_3_gram136_right_eq : splitChild? row18909Orientation.signs box18909_3_gram136_run0 0 0 5 9 (70935269949845) true = box18909_3_gram136_right := by decide +kernel

private def box18909_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram136_left.bind (run row18909Orientation.signs 20 0x63426432639193413241423143212130321042962196619464936193925363923210925321535391))).map Grid.toRows)
private def box18909_3_gram137_run0 : Option (Grid 12) := box18909_3_gram137_run0Rows.map Grid.ofRows
private theorem box18909_3_gram137_run0_eq : (box18909_3_gram136_left.bind (run row18909Orientation.signs 20 0x63426432639193413241423143212130321042962196619464936193925363923210925321535391)) = box18909_3_gram137_run0 := by decide +kernel

private theorem box18909_3_gram137_run : box18909_3_gram136_left.bind (run row18909Orientation.signs 20 0x63426432639193413241423143212130321042962196619464936193925363923210925321535391) = box18909_3_gram137_run0 :=
  box18909_3_gram137_run0_eq

def box18909_3_gram137 : Tree 12 := .close 20 0x63426432639193413241423143212130321042962196619464936193925363923210925321535391
private theorem box18909_3_gram137_checked : box18909_3_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram136_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram137_run (by decide +kernel)

private def box18909_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram136_right.bind (run row18909Orientation.signs 26 0x21966195915454939253924361526532543263915341324142314321213032104296619465936493219392534253639253919251))).map Grid.toRows)
private def box18909_3_gram138_run0 : Option (Grid 12) := box18909_3_gram138_run0Rows.map Grid.ofRows
private theorem box18909_3_gram138_run0_eq : (box18909_3_gram136_right.bind (run row18909Orientation.signs 26 0x21966195915454939253924361526532543263915341324142314321213032104296619465936493219392534253639253919251)) = box18909_3_gram138_run0 := by decide +kernel

private theorem box18909_3_gram138_run : box18909_3_gram136_right.bind (run row18909Orientation.signs 26 0x21966195915454939253924361526532543263915341324142314321213032104296619465936493219392534253639253919251) = box18909_3_gram138_run0 :=
  box18909_3_gram138_run0_eq

def box18909_3_gram138 : Tree 12 := .close 26 0x21966195915454939253924361526532543263915341324142314321213032104296619465936493219392534253639253919251
private theorem box18909_3_gram138_checked : box18909_3_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram136_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram138_run (by decide +kernel)

def box18909_3_gram136 : Tree 12 := .split 6 0x639092534391903121303210 5 9 (70935269949845) box18909_3_gram137 box18909_3_gram138
private theorem box18909_3_gram136_checked : box18909_3_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram135_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram136_run box18909_3_gram136_left_eq box18909_3_gram136_right_eq box18909_3_gram137_checked box18909_3_gram138_checked

private def box18909_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram135_right.bind (run row18909Orientation.signs 14 0x43212130321042966493925342532153639253914391923163903210))).map Grid.toRows)
private def box18909_3_gram139_run0 : Option (Grid 12) := box18909_3_gram139_run0Rows.map Grid.ofRows
private theorem box18909_3_gram139_run0_eq : (box18909_3_gram135_right.bind (run row18909Orientation.signs 14 0x43212130321042966493925342532153639253914391923163903210)) = box18909_3_gram139_run0 := by decide +kernel

private theorem box18909_3_gram139_run : box18909_3_gram135_right.bind (run row18909Orientation.signs 14 0x43212130321042966493925342532153639253914391923163903210) = box18909_3_gram139_run0 :=
  box18909_3_gram139_run0_eq

def box18909_3_gram139 : Tree 12 := .close 14 0x43212130321042966493925342532153639253914391923163903210
private theorem box18909_3_gram139_checked : box18909_3_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram139_run (by decide +kernel)

def box18909_3_gram135 : Tree 12 := .split 11 0x60525021213032104395925321535491539190519031 3 9 (-40382935357843) box18909_3_gram136 box18909_3_gram139
private theorem box18909_3_gram135_checked : box18909_3_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram135_run box18909_3_gram135_left_eq box18909_3_gram135_right_eq box18909_3_gram136_checked box18909_3_gram139_checked

def box18909_3_gram133 : Tree 12 := .split 1 0x9051 1 9 (48443721985747) box18909_3_gram134 box18909_3_gram135
private theorem box18909_3_gram133_checked : box18909_3_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram132_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram133_run box18909_3_gram133_left_eq box18909_3_gram133_right_eq box18909_3_gram134_checked box18909_3_gram135_checked

private def box18909_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram132_right.bind (run row18909Orientation.signs 32 0x613263913291926193416321432121306120321042962196439561946493619363924392609295329132549153919251905192314231903193215021639021303210429621939253913292519051903150212130321021939253913292519051))).map Grid.toRows)
private def box18909_3_gram140_run0 : Option (Grid 12) := box18909_3_gram140_run0Rows.map Grid.ofRows
private theorem box18909_3_gram140_run0_eq : (box18909_3_gram132_right.bind (run row18909Orientation.signs 32 0x613263913291926193416321432121306120321042962196439561946493619363924392609295329132549153919251905192314231903193215021639021303210429621939253913292519051903150212130321021939253913292519051)) = box18909_3_gram140_run0 := by decide +kernel

private def box18909_3_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram140_run0.bind (run row18909Orientation.signs 16 0x6132639132919261934163214321213061203210429621964395619464936193))).map Grid.toRows)
private def box18909_3_gram140_run32 : Option (Grid 12) := box18909_3_gram140_run32Rows.map Grid.ofRows
private theorem box18909_3_gram140_run32_eq : (box18909_3_gram140_run0.bind (run row18909Orientation.signs 16 0x6132639132919261934163214321213061203210429621964395619464936193)) = box18909_3_gram140_run32 := by decide +kernel

private theorem box18909_3_gram140_run : box18909_3_gram132_right.bind (run row18909Orientation.signs 48 0x613263913291926193416321432121306120321042962196439561946493619363924392609295329132549153919251905192314231903193215021639021303210429621939253913292519051903150212130321021939253913292519051) = box18909_3_gram140_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x613263913291926193416321432121306120321042962196439561946493619363924392609295329132549153919251905192314231903193215021639021303210429621939253913292519051903150212130321021939253913292519051 box18909_3_gram140_run0_eq (box18909_3_gram140_run32_eq)

def box18909_3_gram140 : Tree 12 := .close 48 0x613263913291926193416321432121306120321042962196439561946493619363924392609295329132549153919251905192314231903193215021639021303210429621939253913292519051903150212130321021939253913292519051
private theorem box18909_3_gram140_checked : box18909_3_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram132_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram140_run (by decide +kernel)

def box18909_3_gram132 : Tree 12 := .split 1 0x9231 5 9 (89908653646550) box18909_3_gram133 box18909_3_gram140
private theorem box18909_3_gram132_checked : box18909_3_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram132_run box18909_3_gram132_left_eq box18909_3_gram132_right_eq box18909_3_gram133_checked box18909_3_gram140_checked

def box18909_3_gram112 : Tree 12 := .split 1 0x6194 3 9 (-63937605559043) box18909_3_gram113 box18909_3_gram132
theorem box18909_3_gram112_checked : box18909_3_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram111_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram112_run box18909_3_gram112_left_eq box18909_3_gram112_right_eq box18909_3_gram113_checked box18909_3_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
