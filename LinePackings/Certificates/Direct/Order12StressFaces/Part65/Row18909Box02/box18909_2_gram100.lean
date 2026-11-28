module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram99_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_2_gram100_run0 : Option (Grid 12) := box18909_2_gram100_run0Rows.map Grid.ofRows
private theorem box18909_2_gram100_run0_eq : (box18909_2_gram99_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_2_gram100_run0 := by decide +kernel

private theorem box18909_2_gram100_run : box18909_2_gram99_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_2_gram100_run0 :=
  box18909_2_gram100_run0_eq

private def box18909_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram100_run0 0 0 3 9 (-63039195157743) false).map Grid.toRows)
private def box18909_2_gram100_left : Option (Grid 12) := box18909_2_gram100_leftRows.map Grid.ofRows
private theorem box18909_2_gram100_left_eq : splitChild? row18909Orientation.signs box18909_2_gram100_run0 0 0 3 9 (-63039195157743) false = box18909_2_gram100_left := by decide +kernel

private def box18909_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram100_run0 0 0 3 9 (-63039195157743) true).map Grid.toRows)
private def box18909_2_gram100_right : Option (Grid 12) := box18909_2_gram100_rightRows.map Grid.ofRows
private theorem box18909_2_gram100_right_eq : splitChild? row18909Orientation.signs box18909_2_gram100_run0 0 0 3 9 (-63039195157743) true = box18909_2_gram100_right := by decide +kernel

private def box18909_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram100_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_2_gram101_run0 : Option (Grid 12) := box18909_2_gram101_run0Rows.map Grid.ofRows
private theorem box18909_2_gram101_run0_eq : (box18909_2_gram100_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_2_gram101_run0 := by decide +kernel

private theorem box18909_2_gram101_run : box18909_2_gram100_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_2_gram101_run0 :=
  box18909_2_gram101_run0_eq

private def box18909_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram101_run0 0 0 5 9 (88802436326211) false).map Grid.toRows)
private def box18909_2_gram101_left : Option (Grid 12) := box18909_2_gram101_leftRows.map Grid.ofRows
private theorem box18909_2_gram101_left_eq : splitChild? row18909Orientation.signs box18909_2_gram101_run0 0 0 5 9 (88802436326211) false = box18909_2_gram101_left := by decide +kernel

private def box18909_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram101_run0 0 0 5 9 (88802436326211) true).map Grid.toRows)
private def box18909_2_gram101_right : Option (Grid 12) := box18909_2_gram101_rightRows.map Grid.ofRows
private theorem box18909_2_gram101_right_eq : splitChild? row18909Orientation.signs box18909_2_gram101_run0 0 0 5 9 (88802436326211) true = box18909_2_gram101_right := by decide +kernel

private def box18909_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram101_left.bind (run row18909Orientation.signs 4 0x7253759392539051))).map Grid.toRows)
private def box18909_2_gram102_run0 : Option (Grid 12) := box18909_2_gram102_run0Rows.map Grid.ofRows
private theorem box18909_2_gram102_run0_eq : (box18909_2_gram101_left.bind (run row18909Orientation.signs 4 0x7253759392539051)) = box18909_2_gram102_run0 := by decide +kernel

private theorem box18909_2_gram102_run : box18909_2_gram101_left.bind (run row18909Orientation.signs 4 0x7253759392539051) = box18909_2_gram102_run0 :=
  box18909_2_gram102_run0_eq

private def box18909_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram102_run0 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram102_left : Option (Grid 12) := box18909_2_gram102_leftRows.map Grid.ofRows
private theorem box18909_2_gram102_left_eq : splitChild? row18909Orientation.signs box18909_2_gram102_run0 0 0 1 9 (47618811500444) false = box18909_2_gram102_left := by decide +kernel

private def box18909_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram102_run0 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram102_right : Option (Grid 12) := box18909_2_gram102_rightRows.map Grid.ofRows
private theorem box18909_2_gram102_right_eq : splitChild? row18909Orientation.signs box18909_2_gram102_run0 0 0 1 9 (47618811500444) true = box18909_2_gram102_right := by decide +kernel

private def box18909_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram102_left.bind (run row18909Orientation.signs 16 0xa195a971a195a9714231a195a971a4514251a195619474915491439172919251))).map Grid.toRows)
private def box18909_2_gram103_run0 : Option (Grid 12) := box18909_2_gram103_run0Rows.map Grid.ofRows
private theorem box18909_2_gram103_run0_eq : (box18909_2_gram102_left.bind (run row18909Orientation.signs 16 0xa195a971a195a9714231a195a971a4514251a195619474915491439172919251)) = box18909_2_gram103_run0 := by decide +kernel

private theorem box18909_2_gram103_run : box18909_2_gram102_left.bind (run row18909Orientation.signs 16 0xa195a971a195a9714231a195a971a4514251a195619474915491439172919251) = box18909_2_gram103_run0 :=
  box18909_2_gram103_run0_eq

private def box18909_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram103_run0 0 0 3 9 (-86682027774671) false).map Grid.toRows)
private def box18909_2_gram103_left : Option (Grid 12) := box18909_2_gram103_leftRows.map Grid.ofRows
private theorem box18909_2_gram103_left_eq : splitChild? row18909Orientation.signs box18909_2_gram103_run0 0 0 3 9 (-86682027774671) false = box18909_2_gram103_left := by decide +kernel

private def box18909_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram103_run0 0 0 3 9 (-86682027774671) true).map Grid.toRows)
private def box18909_2_gram103_right : Option (Grid 12) := box18909_2_gram103_rightRows.map Grid.ofRows
private theorem box18909_2_gram103_right_eq : splitChild? row18909Orientation.signs box18909_2_gram103_run0 0 0 3 9 (-86682027774671) true = box18909_2_gram103_right := by decide +kernel

private def box18909_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram103_left.bind (run row18909Orientation.signs 15 0x429676916491617276916152653272a1a291a97163906397729371939031))).map Grid.toRows)
private def box18909_2_gram104_run0 : Option (Grid 12) := box18909_2_gram104_run0Rows.map Grid.ofRows
private theorem box18909_2_gram104_run0_eq : (box18909_2_gram103_left.bind (run row18909Orientation.signs 15 0x429676916491617276916152653272a1a291a97163906397729371939031)) = box18909_2_gram104_run0 := by decide +kernel

private theorem box18909_2_gram104_run : box18909_2_gram103_left.bind (run row18909Orientation.signs 15 0x429676916491617276916152653272a1a291a97163906397729371939031) = box18909_2_gram104_run0 :=
  box18909_2_gram104_run0_eq

private def box18909_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram104_run0 0 0 5 9 (69506712263619) false).map Grid.toRows)
private def box18909_2_gram104_left : Option (Grid 12) := box18909_2_gram104_leftRows.map Grid.ofRows
private theorem box18909_2_gram104_left_eq : splitChild? row18909Orientation.signs box18909_2_gram104_run0 0 0 5 9 (69506712263619) false = box18909_2_gram104_left := by decide +kernel

private def box18909_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram104_run0 0 0 5 9 (69506712263619) true).map Grid.toRows)
private def box18909_2_gram104_right : Option (Grid 12) := box18909_2_gram104_rightRows.map Grid.ofRows
private theorem box18909_2_gram104_right_eq : splitChild? row18909Orientation.signs box18909_2_gram104_run0 0 0 5 9 (69506712263619) true = box18909_2_gram104_right := by decide +kernel

private def box18909_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram104_left.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296219692a5a49564956395a195709381436172a0526532643275a172a1a291a971a951925190514051423143215021213032104296219692a56395a19564725491))).map Grid.toRows)
private def box18909_2_gram105_run0 : Option (Grid 12) := box18909_2_gram105_run0Rows.map Grid.ofRows
private theorem box18909_2_gram105_run0_eq : (box18909_2_gram104_left.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296219692a5a49564956395a195709381436172a0526532643275a172a1a291a971a951925190514051423143215021213032104296219692a56395a19564725491)) = box18909_2_gram105_run0 := by decide +kernel

private def box18909_2_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram105_run0.bind (run row18909Orientation.signs 26 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296))).map Grid.toRows)
private def box18909_2_gram105_run32 : Option (Grid 12) := box18909_2_gram105_run32Rows.map Grid.ofRows
private theorem box18909_2_gram105_run32_eq : (box18909_2_gram105_run0.bind (run row18909Orientation.signs 26 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296)) = box18909_2_gram105_run32 := by decide +kernel

private theorem box18909_2_gram105_run : box18909_2_gram104_left.bind (run row18909Orientation.signs 58 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296219692a5a49564956395a195709381436172a0526532643275a172a1a291a971a951925190514051423143215021213032104296219692a56395a19564725491) = box18909_2_gram105_run32 :=
  run_from_eq row18909Orientation.signs 32 26 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296219692a5a49564956395a195709381436172a0526532643275a172a1a291a971a951925190514051423143215021213032104296219692a56395a19564725491 box18909_2_gram105_run0_eq (box18909_2_gram105_run32_eq)

def box18909_2_gram105 : Tree 12 := .close 58 0xa680a86086baa6b8a8b686538543a052653254326032a691a291a971a671a0719251854160314321a84021303210539754964296219692a5a49564956395a195709381436172a0526532643275a172a1a291a971a951925190514051423143215021213032104296219692a56395a19564725491
private theorem box18909_2_gram105_checked : box18909_2_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram104_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram105_run (by decide +kernel)

private def box18909_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram104_right.bind (run row18909Orientation.signs 7 0xa93193a7a397a395a1955391a951))).map Grid.toRows)
private def box18909_2_gram106_run0 : Option (Grid 12) := box18909_2_gram106_run0Rows.map Grid.ofRows
private theorem box18909_2_gram106_run0_eq : (box18909_2_gram104_right.bind (run row18909Orientation.signs 7 0xa93193a7a397a395a1955391a951)) = box18909_2_gram106_run0 := by decide +kernel

private theorem box18909_2_gram106_run : box18909_2_gram104_right.bind (run row18909Orientation.signs 7 0xa93193a7a397a395a1955391a951) = box18909_2_gram106_run0 :=
  box18909_2_gram106_run0_eq

def box18909_2_gram106 : Tree 12 := .close 7 0xa93193a7a397a395a1955391a951
private theorem box18909_2_gram106_checked : box18909_2_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram106_run (by decide +kernel)

def box18909_2_gram104 : Tree 12 := .split 15 0x429676916491617276916152653272a1a291a97163906397729371939031 5 9 (69506712263619) box18909_2_gram105 box18909_2_gram106
private theorem box18909_2_gram104_checked : box18909_2_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram104_run box18909_2_gram104_left_eq box18909_2_gram104_right_eq box18909_2_gram105_checked box18909_2_gram106_checked

private def box18909_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram103_right.bind (run row18909Orientation.signs 32 0x98629832863292519231823121303210829621969853865385438532653254329231823143212130321042962196814363926472769172919251923142314321438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390))).map Grid.toRows)
private def box18909_2_gram107_run0 : Option (Grid 12) := box18909_2_gram107_run0Rows.map Grid.ofRows
private theorem box18909_2_gram107_run0_eq : (box18909_2_gram103_right.bind (run row18909Orientation.signs 32 0x98629832863292519231823121303210829621969853865385438532653254329231823143212130321042962196814363926472769172919251923142314321438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390)) = box18909_2_gram107_run0 := by decide +kernel

private def box18909_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram107_run0.bind (run row18909Orientation.signs 24 0x986298328632925192318231213032108296219698538653854385326532543292318231432121303210429621968143))).map Grid.toRows)
private def box18909_2_gram107_run32 : Option (Grid 12) := box18909_2_gram107_run32Rows.map Grid.ofRows
private theorem box18909_2_gram107_run32_eq : (box18909_2_gram107_run0.bind (run row18909Orientation.signs 24 0x986298328632925192318231213032108296219698538653854385326532543292318231432121303210429621968143)) = box18909_2_gram107_run32 := by decide +kernel

private theorem box18909_2_gram107_run : box18909_2_gram103_right.bind (run row18909Orientation.signs 56 0x98629832863292519231823121303210829621969853865385438532653254329231823143212130321042962196814363926472769172919251923142314321438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390) = box18909_2_gram107_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x98629832863292519231823121303210829621969853865385438532653254329231823143212130321042962196814363926472769172919251923142314321438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390 box18909_2_gram107_run0_eq (box18909_2_gram107_run32_eq)

def box18909_2_gram107 : Tree 12 := .close 56 0x98629832863292519231823121303210829621969853865385438532653254329231823143212130321042962196814363926472769172919251923142314321438021303210729642966493219363926192615265329251405192315031639021303210659321935391923190316390
private theorem box18909_2_gram107_checked : box18909_2_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram107_run (by decide +kernel)

def box18909_2_gram103 : Tree 12 := .split 16 0xa195a971a195a9714231a195a971a4514251a195619474915491439172919251 3 9 (-86682027774671) box18909_2_gram104 box18909_2_gram107
private theorem box18909_2_gram103_checked : box18909_2_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram103_run box18909_2_gram103_left_eq box18909_2_gram103_right_eq box18909_2_gram104_checked box18909_2_gram107_checked

private def box18909_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram102_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_2_gram108_run0 : Option (Grid 12) := box18909_2_gram108_run0Rows.map Grid.ofRows
private theorem box18909_2_gram108_run0_eq : (box18909_2_gram102_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_2_gram108_run0 := by decide +kernel

private theorem box18909_2_gram108_run : box18909_2_gram102_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_2_gram108_run0 :=
  box18909_2_gram108_run0_eq

private def box18909_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram108_run0 0 0 3 9 (-86682027774671) false).map Grid.toRows)
private def box18909_2_gram108_left : Option (Grid 12) := box18909_2_gram108_leftRows.map Grid.ofRows
private theorem box18909_2_gram108_left_eq : splitChild? row18909Orientation.signs box18909_2_gram108_run0 0 0 3 9 (-86682027774671) false = box18909_2_gram108_left := by decide +kernel

private def box18909_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram108_run0 0 0 3 9 (-86682027774671) true).map Grid.toRows)
private def box18909_2_gram108_right : Option (Grid 12) := box18909_2_gram108_rightRows.map Grid.ofRows
private theorem box18909_2_gram108_right_eq : splitChild? row18909Orientation.signs box18909_2_gram108_run0 0 0 3 9 (-86682027774671) true = box18909_2_gram108_right := by decide +kernel

private def box18909_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram108_left.bind (run row18909Orientation.signs 17 0x61526532659163212130321021966395619561946453615265326397925343916390))).map Grid.toRows)
private def box18909_2_gram109_run0 : Option (Grid 12) := box18909_2_gram109_run0Rows.map Grid.ofRows
private theorem box18909_2_gram109_run0_eq : (box18909_2_gram108_left.bind (run row18909Orientation.signs 17 0x61526532659163212130321021966395619561946453615265326397925343916390)) = box18909_2_gram109_run0 := by decide +kernel

private theorem box18909_2_gram109_run : box18909_2_gram108_left.bind (run row18909Orientation.signs 17 0x61526532659163212130321021966395619561946453615265326397925343916390) = box18909_2_gram109_run0 :=
  box18909_2_gram109_run0_eq

def box18909_2_gram109 : Tree 12 := .close 17 0x61526532659163212130321021966395619561946453615265326397925343916390
private theorem box18909_2_gram109_checked : box18909_2_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram109_run (by decide +kernel)

private def box18909_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram108_right.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a195a971a19563907193))).map Grid.toRows)
private def box18909_2_gram110_run0 : Option (Grid 12) := box18909_2_gram110_run0Rows.map Grid.ofRows
private theorem box18909_2_gram110_run0_eq : (box18909_2_gram108_right.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a195a971a19563907193)) = box18909_2_gram110_run0 := by decide +kernel

private theorem box18909_2_gram110_run : box18909_2_gram108_right.bind (run row18909Orientation.signs 11 0xa195a971a195a971a195a971a195a971a19563907193) = box18909_2_gram110_run0 :=
  box18909_2_gram110_run0_eq

private def box18909_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram110_run0 0 0 5 9 (69506712263619) false).map Grid.toRows)
private def box18909_2_gram110_left : Option (Grid 12) := box18909_2_gram110_leftRows.map Grid.ofRows
private theorem box18909_2_gram110_left_eq : splitChild? row18909Orientation.signs box18909_2_gram110_run0 0 0 5 9 (69506712263619) false = box18909_2_gram110_left := by decide +kernel

private def box18909_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram110_run0 0 0 5 9 (69506712263619) true).map Grid.toRows)
private def box18909_2_gram110_right : Option (Grid 12) := box18909_2_gram110_rightRows.map Grid.ofRows
private theorem box18909_2_gram110_right_eq : splitChild? row18909Orientation.signs box18909_2_gram110_run0 0 0 5 9 (69506712263619) true = box18909_2_gram110_right := by decide +kernel

private def box18909_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram110_left.bind (run row18909Orientation.signs 19 0x9162615265326591213032102196619561946453615265326593639060924391925354919051))).map Grid.toRows)
private def box18909_2_gram111_run0 : Option (Grid 12) := box18909_2_gram111_run0Rows.map Grid.ofRows
private theorem box18909_2_gram111_run0_eq : (box18909_2_gram110_left.bind (run row18909Orientation.signs 19 0x9162615265326591213032102196619561946453615265326593639060924391925354919051)) = box18909_2_gram111_run0 := by decide +kernel

private theorem box18909_2_gram111_run : box18909_2_gram110_left.bind (run row18909Orientation.signs 19 0x9162615265326591213032102196619561946453615265326593639060924391925354919051) = box18909_2_gram111_run0 :=
  box18909_2_gram111_run0_eq

def box18909_2_gram111 : Tree 12 := .close 19 0x9162615265326591213032102196619561946453615265326593639060924391925354919051
private theorem box18909_2_gram111_checked : box18909_2_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram110_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram111_run (by decide +kernel)

private def box18909_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram110_right.bind (run row18909Orientation.signs 25 0x91626152653221303210219692a5619464536392a971a25192a56395a195615265324391a971a2514395a19565939253a971))).map Grid.toRows)
private def box18909_2_gram112_run0 : Option (Grid 12) := box18909_2_gram112_run0Rows.map Grid.ofRows
private theorem box18909_2_gram112_run0_eq : (box18909_2_gram110_right.bind (run row18909Orientation.signs 25 0x91626152653221303210219692a5619464536392a971a25192a56395a195615265324391a971a2514395a19565939253a971)) = box18909_2_gram112_run0 := by decide +kernel

private theorem box18909_2_gram112_run : box18909_2_gram110_right.bind (run row18909Orientation.signs 25 0x91626152653221303210219692a5619464536392a971a25192a56395a195615265324391a971a2514395a19565939253a971) = box18909_2_gram112_run0 :=
  box18909_2_gram112_run0_eq

def box18909_2_gram112 : Tree 12 := .close 25 0x91626152653221303210219692a5619464536392a971a25192a56395a195615265324391a971a2514395a19565939253a971
private theorem box18909_2_gram112_checked : box18909_2_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram110_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram112_run (by decide +kernel)

def box18909_2_gram110 : Tree 12 := .split 11 0xa195a971a195a971a195a971a195a971a19563907193 5 9 (69506712263619) box18909_2_gram111 box18909_2_gram112
private theorem box18909_2_gram110_checked : box18909_2_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram108_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram110_run box18909_2_gram110_left_eq box18909_2_gram110_right_eq box18909_2_gram111_checked box18909_2_gram112_checked

def box18909_2_gram108 : Tree 12 := .split 2 0x54919051 3 9 (-86682027774671) box18909_2_gram109 box18909_2_gram110
private theorem box18909_2_gram108_checked : box18909_2_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram102_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram108_run box18909_2_gram108_left_eq box18909_2_gram108_right_eq box18909_2_gram109_checked box18909_2_gram110_checked

def box18909_2_gram102 : Tree 12 := .split 4 0x7253759392539051 1 9 (47618811500444) box18909_2_gram103 box18909_2_gram108
private theorem box18909_2_gram102_checked : box18909_2_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram101_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram102_run box18909_2_gram102_left_eq box18909_2_gram102_right_eq box18909_2_gram103_checked box18909_2_gram108_checked

private def box18909_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram101_right.bind (run row18909Orientation.signs 12 0xa195a971a951a195a971a951a195a971a195a971a951a195))).map Grid.toRows)
private def box18909_2_gram113_run0 : Option (Grid 12) := box18909_2_gram113_run0Rows.map Grid.ofRows
private theorem box18909_2_gram113_run0_eq : (box18909_2_gram101_right.bind (run row18909Orientation.signs 12 0xa195a971a951a195a971a951a195a971a195a971a951a195)) = box18909_2_gram113_run0 := by decide +kernel

private theorem box18909_2_gram113_run : box18909_2_gram101_right.bind (run row18909Orientation.signs 12 0xa195a971a951a195a971a951a195a971a195a971a951a195) = box18909_2_gram113_run0 :=
  box18909_2_gram113_run0_eq

private def box18909_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram113_run0 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram113_left : Option (Grid 12) := box18909_2_gram113_leftRows.map Grid.ofRows
private theorem box18909_2_gram113_left_eq : splitChild? row18909Orientation.signs box18909_2_gram113_run0 0 0 1 9 (47618811500444) false = box18909_2_gram113_left := by decide +kernel

private def box18909_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram113_run0 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram113_right : Option (Grid 12) := box18909_2_gram113_rightRows.map Grid.ofRows
private theorem box18909_2_gram113_right_eq : splitChild? row18909Orientation.signs box18909_2_gram113_run0 0 0 1 9 (47618811500444) true = box18909_2_gram113_right := by decide +kernel

private def box18909_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram113_left.bind (run row18909Orientation.signs 6 0x91a5a971a197a195a971a951))).map Grid.toRows)
private def box18909_2_gram114_run0 : Option (Grid 12) := box18909_2_gram114_run0Rows.map Grid.ofRows
private theorem box18909_2_gram114_run0_eq : (box18909_2_gram113_left.bind (run row18909Orientation.signs 6 0x91a5a971a197a195a971a951)) = box18909_2_gram114_run0 := by decide +kernel

private theorem box18909_2_gram114_run : box18909_2_gram113_left.bind (run row18909Orientation.signs 6 0x91a5a971a197a195a971a951) = box18909_2_gram114_run0 :=
  box18909_2_gram114_run0_eq

def box18909_2_gram114 : Tree 12 := .close 6 0x91a5a971a197a195a971a951
private theorem box18909_2_gram114_checked : box18909_2_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram113_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram114_run (by decide +kernel)

private def box18909_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram113_right.bind (run row18909Orientation.signs 7 0x75a1a195a971a951a19554919051))).map Grid.toRows)
private def box18909_2_gram115_run0 : Option (Grid 12) := box18909_2_gram115_run0Rows.map Grid.ofRows
private theorem box18909_2_gram115_run0_eq : (box18909_2_gram113_right.bind (run row18909Orientation.signs 7 0x75a1a195a971a951a19554919051)) = box18909_2_gram115_run0 := by decide +kernel

private theorem box18909_2_gram115_run : box18909_2_gram113_right.bind (run row18909Orientation.signs 7 0x75a1a195a971a951a19554919051) = box18909_2_gram115_run0 :=
  box18909_2_gram115_run0_eq

private def box18909_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram115_run0 0 0 3 9 (-86682027774671) false).map Grid.toRows)
private def box18909_2_gram115_left : Option (Grid 12) := box18909_2_gram115_leftRows.map Grid.ofRows
private theorem box18909_2_gram115_left_eq : splitChild? row18909Orientation.signs box18909_2_gram115_run0 0 0 3 9 (-86682027774671) false = box18909_2_gram115_left := by decide +kernel

private def box18909_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram115_run0 0 0 3 9 (-86682027774671) true).map Grid.toRows)
private def box18909_2_gram115_right : Option (Grid 12) := box18909_2_gram115_rightRows.map Grid.ofRows
private theorem box18909_2_gram115_right_eq : splitChild? row18909Orientation.signs box18909_2_gram115_run0 0 0 3 9 (-86682027774671) true = box18909_2_gram115_right := by decide +kernel

private def box18909_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram115_left.bind (run row18909Orientation.signs 32 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210429672a561947593729364539253215361526532639092a5a293a3526052653275a17491a291a9717251905150316390a3976397539775937193925343919031))).map Grid.toRows)
private def box18909_2_gram116_run0 : Option (Grid 12) := box18909_2_gram116_run0Rows.map Grid.ofRows
private theorem box18909_2_gram116_run0_eq : (box18909_2_gram115_left.bind (run row18909Orientation.signs 32 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210429672a561947593729364539253215361526532639092a5a293a3526052653275a17491a291a9717251905150316390a3976397539775937193925343919031)) = box18909_2_gram116_run0 := by decide +kernel

private def box18909_2_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram116_run0.bind (run row18909Orientation.signs 26 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210))).map Grid.toRows)
private def box18909_2_gram116_run32 : Option (Grid 12) := box18909_2_gram116_run32Rows.map Grid.ofRows
private theorem box18909_2_gram116_run32_eq : (box18909_2_gram116_run0.bind (run row18909Orientation.signs 26 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210)) = box18909_2_gram116_run32 := by decide +kernel

private theorem box18909_2_gram116_run : box18909_2_gram115_left.bind (run row18909Orientation.signs 58 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210429672a561947593729364539253215361526532639092a5a293a3526052653275a17491a291a9717251905150316390a3976397539775937193925343919031) = box18909_2_gram116_run32 :=
  run_from_eq row18909Orientation.signs 32 26 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210429672a561947593729364539253215361526532639092a5a293a3526052653275a17491a291a9717251905150316390a3976397539775937193925343919031 box18909_2_gram116_run0_eq (box18909_2_gram116_run32_eq)

def box18909_2_gram116 : Tree 12 := .close 58 0x31203297219672a56194759392736472937261526532926121303210429621966194925364726372617276914271645121303210429672a561947593729364539253215361526532639092a5a293a3526052653275a17491a291a9717251905150316390a3976397539775937193925343919031
private theorem box18909_2_gram116_checked : box18909_2_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram116_run (by decide +kernel)

private def box18909_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram115_right.bind (run row18909Orientation.signs 16 0x769176a1a6916152653274917291a97172516390759365937193925390316390))).map Grid.toRows)
private def box18909_2_gram117_run0 : Option (Grid 12) := box18909_2_gram117_run0Rows.map Grid.ofRows
private theorem box18909_2_gram117_run0_eq : (box18909_2_gram115_right.bind (run row18909Orientation.signs 16 0x769176a1a6916152653274917291a97172516390759365937193925390316390)) = box18909_2_gram117_run0 := by decide +kernel

private theorem box18909_2_gram117_run : box18909_2_gram115_right.bind (run row18909Orientation.signs 16 0x769176a1a6916152653274917291a97172516390759365937193925390316390) = box18909_2_gram117_run0 :=
  box18909_2_gram117_run0_eq

private def box18909_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram117_run0 0 0 5 9 (108098160388803) false).map Grid.toRows)
private def box18909_2_gram117_left : Option (Grid 12) := box18909_2_gram117_leftRows.map Grid.ofRows
private theorem box18909_2_gram117_left_eq : splitChild? row18909Orientation.signs box18909_2_gram117_run0 0 0 5 9 (108098160388803) false = box18909_2_gram117_left := by decide +kernel

private def box18909_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram117_run0 0 0 5 9 (108098160388803) true).map Grid.toRows)
private def box18909_2_gram117_right : Option (Grid 12) := box18909_2_gram117_rightRows.map Grid.ofRows
private theorem box18909_2_gram117_right_eq : splitChild? row18909Orientation.signs box18909_2_gram117_run0 0 0 5 9 (108098160388803) true = box18909_2_gram117_right := by decide +kernel

private def box18909_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram117_left.bind (run row18909Orientation.signs 19 0x3120219692a56194647261727691423142966475617275a172a1a2914395a195729392535491))).map Grid.toRows)
private def box18909_2_gram118_run0 : Option (Grid 12) := box18909_2_gram118_run0Rows.map Grid.ofRows
private theorem box18909_2_gram118_run0_eq : (box18909_2_gram117_left.bind (run row18909Orientation.signs 19 0x3120219692a56194647261727691423142966475617275a172a1a2914395a195729392535491)) = box18909_2_gram118_run0 := by decide +kernel

private theorem box18909_2_gram118_run : box18909_2_gram117_left.bind (run row18909Orientation.signs 19 0x3120219692a56194647261727691423142966475617275a172a1a2914395a195729392535491) = box18909_2_gram118_run0 :=
  box18909_2_gram118_run0_eq

def box18909_2_gram118 : Tree 12 := .close 19 0x3120219692a56194647261727691423142966475617275a172a1a2914395a195729392535491
private theorem box18909_2_gram118_checked : box18909_2_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram117_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram118_run (by decide +kernel)

private def box18909_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram117_right.bind (run row18909Orientation.signs 10 0x71a57593a19393a1a391a951a931a397a195a951))).map Grid.toRows)
private def box18909_2_gram119_run0 : Option (Grid 12) := box18909_2_gram119_run0Rows.map Grid.ofRows
private theorem box18909_2_gram119_run0_eq : (box18909_2_gram117_right.bind (run row18909Orientation.signs 10 0x71a57593a19393a1a391a951a931a397a195a951)) = box18909_2_gram119_run0 := by decide +kernel

private theorem box18909_2_gram119_run : box18909_2_gram117_right.bind (run row18909Orientation.signs 10 0x71a57593a19393a1a391a951a931a397a195a951) = box18909_2_gram119_run0 :=
  box18909_2_gram119_run0_eq

def box18909_2_gram119 : Tree 12 := .close 10 0x71a57593a19393a1a391a951a931a397a195a951
private theorem box18909_2_gram119_checked : box18909_2_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram117_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram119_run (by decide +kernel)

def box18909_2_gram117 : Tree 12 := .split 16 0x769176a1a6916152653274917291a97172516390759365937193925390316390 5 9 (108098160388803) box18909_2_gram118 box18909_2_gram119
private theorem box18909_2_gram117_checked : box18909_2_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram115_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram117_run box18909_2_gram117_left_eq box18909_2_gram117_right_eq box18909_2_gram118_checked box18909_2_gram119_checked

def box18909_2_gram115 : Tree 12 := .split 7 0x75a1a195a971a951a19554919051 3 9 (-86682027774671) box18909_2_gram116 box18909_2_gram117
private theorem box18909_2_gram115_checked : box18909_2_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram113_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram115_run box18909_2_gram115_left_eq box18909_2_gram115_right_eq box18909_2_gram116_checked box18909_2_gram117_checked

def box18909_2_gram113 : Tree 12 := .split 12 0xa195a971a951a195a971a951a195a971a195a971a951a195 1 9 (47618811500444) box18909_2_gram114 box18909_2_gram115
private theorem box18909_2_gram113_checked : box18909_2_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram101_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram113_run box18909_2_gram113_left_eq box18909_2_gram113_right_eq box18909_2_gram114_checked box18909_2_gram115_checked

def box18909_2_gram101 : Tree 12 := .split 1 0x6397 5 9 (88802436326211) box18909_2_gram102 box18909_2_gram113
private theorem box18909_2_gram101_checked : box18909_2_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram100_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram101_run box18909_2_gram101_left_eq box18909_2_gram101_right_eq box18909_2_gram102_checked box18909_2_gram113_checked

private def box18909_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram100_right.bind (run row18909Orientation.signs 2 0x72939231))).map Grid.toRows)
private def box18909_2_gram120_run0 : Option (Grid 12) := box18909_2_gram120_run0Rows.map Grid.ofRows
private theorem box18909_2_gram120_run0_eq : (box18909_2_gram100_right.bind (run row18909Orientation.signs 2 0x72939231)) = box18909_2_gram120_run0 := by decide +kernel

private theorem box18909_2_gram120_run : box18909_2_gram100_right.bind (run row18909Orientation.signs 2 0x72939231) = box18909_2_gram120_run0 :=
  box18909_2_gram120_run0_eq

private def box18909_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram120_run0 0 0 5 9 (88802436326211) false).map Grid.toRows)
private def box18909_2_gram120_left : Option (Grid 12) := box18909_2_gram120_leftRows.map Grid.ofRows
private theorem box18909_2_gram120_left_eq : splitChild? row18909Orientation.signs box18909_2_gram120_run0 0 0 5 9 (88802436326211) false = box18909_2_gram120_left := by decide +kernel

private def box18909_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram120_run0 0 0 5 9 (88802436326211) true).map Grid.toRows)
private def box18909_2_gram120_right : Option (Grid 12) := box18909_2_gram120_rightRows.map Grid.ofRows
private theorem box18909_2_gram120_right_eq : splitChild? row18909Orientation.signs box18909_2_gram120_run0 0 0 5 9 (88802436326211) true = box18909_2_gram120_right := by decide +kernel

private theorem box18909_2_gram121_run : box18909_2_gram120_left.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram120_left :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram120_left

private def box18909_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram120_left 0 0 1 9 (47618811500444) false).map Grid.toRows)
private def box18909_2_gram121_left : Option (Grid 12) := box18909_2_gram121_leftRows.map Grid.ofRows
private theorem box18909_2_gram121_left_eq : splitChild? row18909Orientation.signs box18909_2_gram120_left 0 0 1 9 (47618811500444) false = box18909_2_gram121_left := by decide +kernel

private def box18909_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram120_left 0 0 1 9 (47618811500444) true).map Grid.toRows)
private def box18909_2_gram121_right : Option (Grid 12) := box18909_2_gram121_rightRows.map Grid.ofRows
private theorem box18909_2_gram121_right_eq : splitChild? row18909Orientation.signs box18909_2_gram120_left 0 0 1 9 (47618811500444) true = box18909_2_gram121_right := by decide +kernel

private def box18909_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram121_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251))).map Grid.toRows)
private def box18909_2_gram122_run0 : Option (Grid 12) := box18909_2_gram122_run0Rows.map Grid.ofRows
private theorem box18909_2_gram122_run0_eq : (box18909_2_gram121_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251)) = box18909_2_gram122_run0 := by decide +kernel

private theorem box18909_2_gram122_run : box18909_2_gram121_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251) = box18909_2_gram122_run0 :=
  box18909_2_gram122_run0_eq

def box18909_2_gram122 : Tree 12 := .close 6 0x915292312130321021939251
private theorem box18909_2_gram122_checked : box18909_2_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram121_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram122_run (by decide +kernel)

private def box18909_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram121_right.bind (run row18909Orientation.signs 14 0x92532153605290515021213032102153213032104395215354915391))).map Grid.toRows)
private def box18909_2_gram123_run0 : Option (Grid 12) := box18909_2_gram123_run0Rows.map Grid.ofRows
private theorem box18909_2_gram123_run0_eq : (box18909_2_gram121_right.bind (run row18909Orientation.signs 14 0x92532153605290515021213032102153213032104395215354915391)) = box18909_2_gram123_run0 := by decide +kernel

private theorem box18909_2_gram123_run : box18909_2_gram121_right.bind (run row18909Orientation.signs 14 0x92532153605290515021213032102153213032104395215354915391) = box18909_2_gram123_run0 :=
  box18909_2_gram123_run0_eq

private def box18909_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram123_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram123_left : Option (Grid 12) := box18909_2_gram123_leftRows.map Grid.ofRows
private theorem box18909_2_gram123_left_eq : splitChild? row18909Orientation.signs box18909_2_gram123_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram123_left := by decide +kernel

private def box18909_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram123_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram123_right : Option (Grid 12) := box18909_2_gram123_rightRows.map Grid.ofRows
private theorem box18909_2_gram123_right_eq : splitChild? row18909Orientation.signs box18909_2_gram123_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram123_right := by decide +kernel

private def box18909_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram123_left.bind (run row18909Orientation.signs 5 0x63909253439190313210))).map Grid.toRows)
private def box18909_2_gram124_run0 : Option (Grid 12) := box18909_2_gram124_run0Rows.map Grid.ofRows
private theorem box18909_2_gram124_run0_eq : (box18909_2_gram123_left.bind (run row18909Orientation.signs 5 0x63909253439190313210)) = box18909_2_gram124_run0 := by decide +kernel

private theorem box18909_2_gram124_run : box18909_2_gram123_left.bind (run row18909Orientation.signs 5 0x63909253439190313210) = box18909_2_gram124_run0 :=
  box18909_2_gram124_run0_eq

private def box18909_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram124_run0 0 0 5 9 (69506712263619) false).map Grid.toRows)
private def box18909_2_gram124_left : Option (Grid 12) := box18909_2_gram124_leftRows.map Grid.ofRows
private theorem box18909_2_gram124_left_eq : splitChild? row18909Orientation.signs box18909_2_gram124_run0 0 0 5 9 (69506712263619) false = box18909_2_gram124_left := by decide +kernel

private def box18909_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram124_run0 0 0 5 9 (69506712263619) true).map Grid.toRows)
private def box18909_2_gram124_right : Option (Grid 12) := box18909_2_gram124_rightRows.map Grid.ofRows
private theorem box18909_2_gram124_right_eq : splitChild? row18909Orientation.signs box18909_2_gram124_run0 0 0 5 9 (69506712263619) true = box18909_2_gram124_right := by decide +kernel

private def box18909_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram124_left.bind (run row18909Orientation.signs 15 0x924142312130321042962196619464936193925363923210925321535391))).map Grid.toRows)
private def box18909_2_gram125_run0 : Option (Grid 12) := box18909_2_gram125_run0Rows.map Grid.ofRows
private theorem box18909_2_gram125_run0_eq : (box18909_2_gram124_left.bind (run row18909Orientation.signs 15 0x924142312130321042962196619464936193925363923210925321535391)) = box18909_2_gram125_run0 := by decide +kernel

private theorem box18909_2_gram125_run : box18909_2_gram124_left.bind (run row18909Orientation.signs 15 0x924142312130321042962196619464936193925363923210925321535391) = box18909_2_gram125_run0 :=
  box18909_2_gram125_run0_eq

def box18909_2_gram125 : Tree 12 := .close 15 0x924142312130321042962196619464936193925363923210925321535391
private theorem box18909_2_gram125_checked : box18909_2_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram125_run (by decide +kernel)

private def box18909_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram124_right.bind (run row18909Orientation.signs 16 0x9432924132414231432121303210429621966194649361939253639253919251))).map Grid.toRows)
private def box18909_2_gram126_run0 : Option (Grid 12) := box18909_2_gram126_run0Rows.map Grid.ofRows
private theorem box18909_2_gram126_run0_eq : (box18909_2_gram124_right.bind (run row18909Orientation.signs 16 0x9432924132414231432121303210429621966194649361939253639253919251)) = box18909_2_gram126_run0 := by decide +kernel

private theorem box18909_2_gram126_run : box18909_2_gram124_right.bind (run row18909Orientation.signs 16 0x9432924132414231432121303210429621966194649361939253639253919251) = box18909_2_gram126_run0 :=
  box18909_2_gram126_run0_eq

def box18909_2_gram126 : Tree 12 := .close 16 0x9432924132414231432121303210429621966194649361939253639253919251
private theorem box18909_2_gram126_checked : box18909_2_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram126_run (by decide +kernel)

def box18909_2_gram124 : Tree 12 := .split 5 0x63909253439190313210 5 9 (69506712263619) box18909_2_gram125 box18909_2_gram126
private theorem box18909_2_gram124_checked : box18909_2_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram124_run box18909_2_gram124_left_eq box18909_2_gram124_right_eq box18909_2_gram125_checked box18909_2_gram126_checked

private def box18909_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram123_right.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391923142316390))).map Grid.toRows)
private def box18909_2_gram127_run0 : Option (Grid 12) := box18909_2_gram127_run0Rows.map Grid.ofRows
private theorem box18909_2_gram127_run0_eq : (box18909_2_gram123_right.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391923142316390)) = box18909_2_gram127_run0 := by decide +kernel

private theorem box18909_2_gram127_run : box18909_2_gram123_right.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391923142316390) = box18909_2_gram127_run0 :=
  box18909_2_gram127_run0_eq

def box18909_2_gram127 : Tree 12 := .close 12 0x432121303210429664932153639253914391923142316390
private theorem box18909_2_gram127_checked : box18909_2_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram123_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram127_run (by decide +kernel)

def box18909_2_gram123 : Tree 12 := .split 14 0x92532153605290515021213032102153213032104395215354915391 3 9 (-39396362540815) box18909_2_gram124 box18909_2_gram127
private theorem box18909_2_gram123_checked : box18909_2_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram123_run box18909_2_gram123_left_eq box18909_2_gram123_right_eq box18909_2_gram124_checked box18909_2_gram127_checked

def box18909_2_gram121 : Tree 12 := .split 0 0x0 1 9 (47618811500444) box18909_2_gram122 box18909_2_gram123
private theorem box18909_2_gram121_checked : box18909_2_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram121_run box18909_2_gram121_left_eq box18909_2_gram121_right_eq box18909_2_gram122_checked box18909_2_gram123_checked

private def box18909_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram120_right.bind (run row18909Orientation.signs 32 0x219661946493639243926192615265329251923142316390213032102193925365926372913272919251905192319031502121303210219392537253913292519051))).map Grid.toRows)
private def box18909_2_gram128_run0 : Option (Grid 12) := box18909_2_gram128_run0Rows.map Grid.ofRows
private theorem box18909_2_gram128_run0_eq : (box18909_2_gram120_right.bind (run row18909Orientation.signs 32 0x219661946493639243926192615265329251923142316390213032102193925365926372913272919251905192319031502121303210219392537253913292519051)) = box18909_2_gram128_run0 := by decide +kernel

private def box18909_2_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram128_run0.bind (run row18909Orientation.signs 1 0x2196))).map Grid.toRows)
private def box18909_2_gram128_run32 : Option (Grid 12) := box18909_2_gram128_run32Rows.map Grid.ofRows
private theorem box18909_2_gram128_run32_eq : (box18909_2_gram128_run0.bind (run row18909Orientation.signs 1 0x2196)) = box18909_2_gram128_run32 := by decide +kernel

private theorem box18909_2_gram128_run : box18909_2_gram120_right.bind (run row18909Orientation.signs 33 0x219661946493639243926192615265329251923142316390213032102193925365926372913272919251905192319031502121303210219392537253913292519051) = box18909_2_gram128_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x219661946493639243926192615265329251923142316390213032102193925365926372913272919251905192319031502121303210219392537253913292519051 box18909_2_gram128_run0_eq (box18909_2_gram128_run32_eq)

def box18909_2_gram128 : Tree 12 := .close 33 0x219661946493639243926192615265329251923142316390213032102193925365926372913272919251905192319031502121303210219392537253913292519051
private theorem box18909_2_gram128_checked : box18909_2_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram128_run (by decide +kernel)

def box18909_2_gram120 : Tree 12 := .split 2 0x72939231 5 9 (88802436326211) box18909_2_gram121 box18909_2_gram128
private theorem box18909_2_gram120_checked : box18909_2_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram100_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram120_run box18909_2_gram120_left_eq box18909_2_gram120_right_eq box18909_2_gram121_checked box18909_2_gram128_checked

def box18909_2_gram100 : Tree 12 := .split 1 0x6194 3 9 (-63039195157743) box18909_2_gram101 box18909_2_gram120
theorem box18909_2_gram100_checked : box18909_2_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram99_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram100_run box18909_2_gram100_left_eq box18909_2_gram100_right_eq box18909_2_gram101_checked box18909_2_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
