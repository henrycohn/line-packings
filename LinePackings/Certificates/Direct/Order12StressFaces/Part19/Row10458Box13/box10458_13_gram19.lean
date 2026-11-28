module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram18_left.bind (run row10458Orientation.signs 3 0xa041a1989843))).map Grid.toRows)
private def box10458_13_gram19_run0 : Option (Grid 12) := box10458_13_gram19_run0Rows.map Grid.ofRows
private theorem box10458_13_gram19_run0_eq : (box10458_13_gram18_left.bind (run row10458Orientation.signs 3 0xa041a1989843)) = box10458_13_gram19_run0 := by decide +kernel

private theorem box10458_13_gram19_run : box10458_13_gram18_left.bind (run row10458Orientation.signs 3 0xa041a1989843) = box10458_13_gram19_run0 :=
  box10458_13_gram19_run0_eq

private def box10458_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram19_run0 0 0 3 4 (89080885270190) false).map Grid.toRows)
private def box10458_13_gram19_left : Option (Grid 12) := box10458_13_gram19_leftRows.map Grid.ofRows
private theorem box10458_13_gram19_left_eq : splitChild? row10458Orientation.signs box10458_13_gram19_run0 0 0 3 4 (89080885270190) false = box10458_13_gram19_left := by decide +kernel

private def box10458_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram19_run0 0 0 3 4 (89080885270190) true).map Grid.toRows)
private def box10458_13_gram19_right : Option (Grid 12) := box10458_13_gram19_rightRows.map Grid.ofRows
private theorem box10458_13_gram19_right_eq : splitChild? row10458Orientation.signs box10458_13_gram19_run0 0 0 3 4 (89080885270190) true = box10458_13_gram19_right := by decide +kernel

private def box10458_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram19_left.bind (run row10458Orientation.signs 26 0xa341a140b0a6a043823160a8a397a043a741a34182414270327021704210a198a098718398739073874381438043704350434031))).map Grid.toRows)
private def box10458_13_gram20_run0 : Option (Grid 12) := box10458_13_gram20_run0Rows.map Grid.ofRows
private theorem box10458_13_gram20_run0_eq : (box10458_13_gram19_left.bind (run row10458Orientation.signs 26 0xa341a140b0a6a043823160a8a397a043a741a34182414270327021704210a198a098718398739073874381438043704350434031)) = box10458_13_gram20_run0 := by decide +kernel

private theorem box10458_13_gram20_run : box10458_13_gram19_left.bind (run row10458Orientation.signs 26 0xa341a140b0a6a043823160a8a397a043a741a34182414270327021704210a198a098718398739073874381438043704350434031) = box10458_13_gram20_run0 :=
  box10458_13_gram20_run0_eq

private def box10458_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram20_run0 0 0 3 9 (-119519207845626) false).map Grid.toRows)
private def box10458_13_gram20_left : Option (Grid 12) := box10458_13_gram20_leftRows.map Grid.ofRows
private theorem box10458_13_gram20_left_eq : splitChild? row10458Orientation.signs box10458_13_gram20_run0 0 0 3 9 (-119519207845626) false = box10458_13_gram20_left := by decide +kernel

private def box10458_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram20_run0 0 0 3 9 (-119519207845626) true).map Grid.toRows)
private def box10458_13_gram20_right : Option (Grid 12) := box10458_13_gram20_rightRows.map Grid.ofRows
private theorem box10458_13_gram20_right_eq : splitChild? row10458Orientation.signs box10458_13_gram20_run0 0 0 3 9 (-119519207845626) true = box10458_13_gram20_right := by decide +kernel

private def box10458_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram20_left.bind (run row10458Orientation.signs 12 0x54a0a043a397b084b9a3a79363a8b498a397a39487939843))).map Grid.toRows)
private def box10458_13_gram21_run0 : Option (Grid 12) := box10458_13_gram21_run0Rows.map Grid.ofRows
private theorem box10458_13_gram21_run0_eq : (box10458_13_gram20_left.bind (run row10458Orientation.signs 12 0x54a0a043a397b084b9a3a79363a8b498a397a39487939843)) = box10458_13_gram21_run0 := by decide +kernel

private theorem box10458_13_gram21_run : box10458_13_gram20_left.bind (run row10458Orientation.signs 12 0x54a0a043a397b084b9a3a79363a8b498a397a39487939843) = box10458_13_gram21_run0 :=
  box10458_13_gram21_run0_eq

private def box10458_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram21_run0 0 0 3 4 (83117874011045) false).map Grid.toRows)
private def box10458_13_gram21_left : Option (Grid 12) := box10458_13_gram21_leftRows.map Grid.ofRows
private theorem box10458_13_gram21_left_eq : splitChild? row10458Orientation.signs box10458_13_gram21_run0 0 0 3 4 (83117874011045) false = box10458_13_gram21_left := by decide +kernel

private def box10458_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram21_run0 0 0 3 4 (83117874011045) true).map Grid.toRows)
private def box10458_13_gram21_right : Option (Grid 12) := box10458_13_gram21_rightRows.map Grid.ofRows
private theorem box10458_13_gram21_right_eq : splitChild? row10458Orientation.signs box10458_13_gram21_run0 0 0 3 4 (83117874011045) true = box10458_13_gram21_right := by decide +kernel

private def box10458_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram21_left.bind (run row10458Orientation.signs 32 0xba80a840a0b8b052b0a8b29882b69276507454a37693a043b27154a0639082702170b198539790a4a39495747493718370839843874391438143a04390438043704350434031))).map Grid.toRows)
private def box10458_13_gram22_run0 : Option (Grid 12) := box10458_13_gram22_run0Rows.map Grid.ofRows
private theorem box10458_13_gram22_run0_eq : (box10458_13_gram21_left.bind (run row10458Orientation.signs 32 0xba80a840a0b8b052b0a8b29882b69276507454a37693a043b27154a0639082702170b198539790a4a39495747493718370839843874391438143a04390438043704350434031)) = box10458_13_gram22_run0 := by decide +kernel

private def box10458_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram22_run0.bind (run row10458Orientation.signs 3 0xba80a840a0b8))).map Grid.toRows)
private def box10458_13_gram22_run32 : Option (Grid 12) := box10458_13_gram22_run32Rows.map Grid.ofRows
private theorem box10458_13_gram22_run32_eq : (box10458_13_gram22_run0.bind (run row10458Orientation.signs 3 0xba80a840a0b8)) = box10458_13_gram22_run32 := by decide +kernel

private theorem box10458_13_gram22_run : box10458_13_gram21_left.bind (run row10458Orientation.signs 35 0xba80a840a0b8b052b0a8b29882b69276507454a37693a043b27154a0639082702170b198539790a4a39495747493718370839843874391438143a04390438043704350434031) = box10458_13_gram22_run32 :=
  run_from_eq row10458Orientation.signs 32 3 0xba80a840a0b8b052b0a8b29882b69276507454a37693a043b27154a0639082702170b198539790a4a39495747493718370839843874391438143a04390438043704350434031 box10458_13_gram22_run0_eq (box10458_13_gram22_run32_eq)

def box10458_13_gram22 : Tree 12 := .close 35 0xba80a840a0b8b052b0a8b29882b69276507454a37693a043b27154a0639082702170b198539790a4a39495747493718370839843874391438143a04390438043704350434031
private theorem box10458_13_gram22_checked : box10458_13_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram22_run (by decide +kernel)

private def box10458_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram21_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram23_run0 : Option (Grid 12) := box10458_13_gram23_run0Rows.map Grid.ofRows
private theorem box10458_13_gram23_run0_eq : (box10458_13_gram21_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram23_run0 := by decide +kernel

private theorem box10458_13_gram23_run : box10458_13_gram21_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram23_run0 :=
  box10458_13_gram23_run0_eq

def box10458_13_gram23 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram23_checked : box10458_13_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram23_run (by decide +kernel)

def box10458_13_gram21 : Tree 12 := .split 12 0x54a0a043a397b084b9a3a79363a8b498a397a39487939843 3 4 (83117874011045) box10458_13_gram22 box10458_13_gram23
private theorem box10458_13_gram21_checked : box10458_13_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram21_run box10458_13_gram21_left_eq box10458_13_gram21_right_eq box10458_13_gram22_checked box10458_13_gram23_checked

private def box10458_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram20_right.bind (run row10458Orientation.signs 9 0xb0a660a8a397a783a0438271b3a8a3978793))).map Grid.toRows)
private def box10458_13_gram24_run0 : Option (Grid 12) := box10458_13_gram24_run0Rows.map Grid.ofRows
private theorem box10458_13_gram24_run0_eq : (box10458_13_gram20_right.bind (run row10458Orientation.signs 9 0xb0a660a8a397a783a0438271b3a8a3978793)) = box10458_13_gram24_run0 := by decide +kernel

private theorem box10458_13_gram24_run : box10458_13_gram20_right.bind (run row10458Orientation.signs 9 0xb0a660a8a397a783a0438271b3a8a3978793) = box10458_13_gram24_run0 :=
  box10458_13_gram24_run0_eq

private def box10458_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram24_run0 0 0 3 4 (83117874011045) false).map Grid.toRows)
private def box10458_13_gram24_left : Option (Grid 12) := box10458_13_gram24_leftRows.map Grid.ofRows
private theorem box10458_13_gram24_left_eq : splitChild? row10458Orientation.signs box10458_13_gram24_run0 0 0 3 4 (83117874011045) false = box10458_13_gram24_left := by decide +kernel

private def box10458_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram24_run0 0 0 3 4 (83117874011045) true).map Grid.toRows)
private def box10458_13_gram24_right : Option (Grid 12) := box10458_13_gram24_rightRows.map Grid.ofRows
private theorem box10458_13_gram24_right_eq : splitChild? row10458Orientation.signs box10458_13_gram24_run0 0 0 3 4 (83117874011045) true = box10458_13_gram24_right := by decide +kernel

private def box10458_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram24_left.bind (run row10458Orientation.signs 27 0x5340b298928654a082b6507454a05074b27154a0827032702170b198b084b9a3b4a37183987387438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_13_gram25_run0 : Option (Grid 12) := box10458_13_gram25_run0Rows.map Grid.ofRows
private theorem box10458_13_gram25_run0_eq : (box10458_13_gram24_left.bind (run row10458Orientation.signs 27 0x5340b298928654a082b6507454a05074b27154a0827032702170b198b084b9a3b4a37183987387438143a043804370435043a3414031)) = box10458_13_gram25_run0 := by decide +kernel

private theorem box10458_13_gram25_run : box10458_13_gram24_left.bind (run row10458Orientation.signs 27 0x5340b298928654a082b6507454a05074b27154a0827032702170b198b084b9a3b4a37183987387438143a043804370435043a3414031) = box10458_13_gram25_run0 :=
  box10458_13_gram25_run0_eq

private def box10458_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram25_run0 0 0 3 9 (-114509227300970) false).map Grid.toRows)
private def box10458_13_gram25_left : Option (Grid 12) := box10458_13_gram25_leftRows.map Grid.ofRows
private theorem box10458_13_gram25_left_eq : splitChild? row10458Orientation.signs box10458_13_gram25_run0 0 0 3 9 (-114509227300970) false = box10458_13_gram25_left := by decide +kernel

private def box10458_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram25_run0 0 0 3 9 (-114509227300970) true).map Grid.toRows)
private def box10458_13_gram25_right : Option (Grid 12) := box10458_13_gram25_rightRows.map Grid.ofRows
private theorem box10458_13_gram25_right_eq : splitChild? row10458Orientation.signs box10458_13_gram25_run0 0 0 3 9 (-114509227300970) true = box10458_13_gram25_right := by decide +kernel

private def box10458_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram25_left.bind (run row10458Orientation.signs 6 0x54a0a043a39753979574a793))).map Grid.toRows)
private def box10458_13_gram26_run0 : Option (Grid 12) := box10458_13_gram26_run0Rows.map Grid.ofRows
private theorem box10458_13_gram26_run0_eq : (box10458_13_gram25_left.bind (run row10458Orientation.signs 6 0x54a0a043a39753979574a793)) = box10458_13_gram26_run0 := by decide +kernel

private theorem box10458_13_gram26_run : box10458_13_gram25_left.bind (run row10458Orientation.signs 6 0x54a0a043a39753979574a793) = box10458_13_gram26_run0 :=
  box10458_13_gram26_run0_eq

private def box10458_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram26_run0 0 0 3 4 (80136368381473) false).map Grid.toRows)
private def box10458_13_gram26_left : Option (Grid 12) := box10458_13_gram26_leftRows.map Grid.ofRows
private theorem box10458_13_gram26_left_eq : splitChild? row10458Orientation.signs box10458_13_gram26_run0 0 0 3 4 (80136368381473) false = box10458_13_gram26_left := by decide +kernel

private def box10458_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram26_run0 0 0 3 4 (80136368381473) true).map Grid.toRows)
private def box10458_13_gram26_right : Option (Grid 12) := box10458_13_gram26_rightRows.map Grid.ofRows
private theorem box10458_13_gram26_right_eq : splitChild? row10458Orientation.signs box10458_13_gram26_run0 0 0 3 4 (80136368381473) true = box10458_13_gram26_right := by decide +kernel

private def box10458_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram26_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a370435374b9a37493a043))).map Grid.toRows)
private def box10458_13_gram27_run0 : Option (Grid 12) := box10458_13_gram27_run0Rows.map Grid.ofRows
private theorem box10458_13_gram27_run0_eq : (box10458_13_gram26_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a370435374b9a37493a043)) = box10458_13_gram27_run0 := by decide +kernel

private theorem box10458_13_gram27_run : box10458_13_gram26_left.bind (run row10458Orientation.signs 10 0xa0b8b052b298507454a370435374b9a37493a043) = box10458_13_gram27_run0 :=
  box10458_13_gram27_run0_eq

def box10458_13_gram27 : Tree 12 := .close 10 0xa0b8b052b298507454a370435374b9a37493a043
private theorem box10458_13_gram27_checked : box10458_13_gram27.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram27_run (by decide +kernel)

private def box10458_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram26_right.bind (run row10458Orientation.signs 9 0xa0b8b052507454a3a3945374749350434031))).map Grid.toRows)
private def box10458_13_gram28_run0 : Option (Grid 12) := box10458_13_gram28_run0Rows.map Grid.ofRows
private theorem box10458_13_gram28_run0_eq : (box10458_13_gram26_right.bind (run row10458Orientation.signs 9 0xa0b8b052507454a3a3945374749350434031)) = box10458_13_gram28_run0 := by decide +kernel

private theorem box10458_13_gram28_run : box10458_13_gram26_right.bind (run row10458Orientation.signs 9 0xa0b8b052507454a3a3945374749350434031) = box10458_13_gram28_run0 :=
  box10458_13_gram28_run0_eq

def box10458_13_gram28 : Tree 12 := .close 9 0xa0b8b052507454a3a3945374749350434031
private theorem box10458_13_gram28_checked : box10458_13_gram28.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram28_run (by decide +kernel)

def box10458_13_gram26 : Tree 12 := .split 6 0x54a0a043a39753979574a793 3 4 (80136368381473) box10458_13_gram27 box10458_13_gram28
private theorem box10458_13_gram26_checked : box10458_13_gram26.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram26_run box10458_13_gram26_left_eq box10458_13_gram26_right_eq box10458_13_gram27_checked box10458_13_gram28_checked

private def box10458_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram25_right.bind (run row10458Orientation.signs 32 0xb93292b1b921b3a0b2a032a0a2302130a0b8b198b098928632b590a45374a254b9a354a39873a253a8438743a043b0524270b3a8b29882b6a3945374507474939873))).map Grid.toRows)
private def box10458_13_gram29_run0 : Option (Grid 12) := box10458_13_gram29_run0Rows.map Grid.ofRows
private theorem box10458_13_gram29_run0_eq : (box10458_13_gram25_right.bind (run row10458Orientation.signs 32 0xb93292b1b921b3a0b2a032a0a2302130a0b8b198b098928632b590a45374a254b9a354a39873a253a8438743a043b0524270b3a8b29882b6a3945374507474939873)) = box10458_13_gram29_run0 := by decide +kernel

private def box10458_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram29_run0.bind (run row10458Orientation.signs 1 0xb932))).map Grid.toRows)
private def box10458_13_gram29_run32 : Option (Grid 12) := box10458_13_gram29_run32Rows.map Grid.ofRows
private theorem box10458_13_gram29_run32_eq : (box10458_13_gram29_run0.bind (run row10458Orientation.signs 1 0xb932)) = box10458_13_gram29_run32 := by decide +kernel

private theorem box10458_13_gram29_run : box10458_13_gram25_right.bind (run row10458Orientation.signs 33 0xb93292b1b921b3a0b2a032a0a2302130a0b8b198b098928632b590a45374a254b9a354a39873a253a8438743a043b0524270b3a8b29882b6a3945374507474939873) = box10458_13_gram29_run32 :=
  run_from_eq row10458Orientation.signs 32 1 0xb93292b1b921b3a0b2a032a0a2302130a0b8b198b098928632b590a45374a254b9a354a39873a253a8438743a043b0524270b3a8b29882b6a3945374507474939873 box10458_13_gram29_run0_eq (box10458_13_gram29_run32_eq)

def box10458_13_gram29 : Tree 12 := .close 33 0xb93292b1b921b3a0b2a032a0a2302130a0b8b198b098928632b590a45374a254b9a354a39873a253a8438743a043b0524270b3a8b29882b6a3945374507474939873
private theorem box10458_13_gram29_checked : box10458_13_gram29.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram29_run (by decide +kernel)

def box10458_13_gram25 : Tree 12 := .split 27 0x5340b298928654a082b6507454a05074b27154a0827032702170b198b084b9a3b4a37183987387438143a043804370435043a3414031 3 9 (-114509227300970) box10458_13_gram26 box10458_13_gram29
private theorem box10458_13_gram25_checked : box10458_13_gram25.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram25_run box10458_13_gram25_left_eq box10458_13_gram25_right_eq box10458_13_gram26_checked box10458_13_gram29_checked

private def box10458_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram24_right.bind (run row10458Orientation.signs 10 0x54a0b084b4a38143a043804370435043a3414031))).map Grid.toRows)
private def box10458_13_gram30_run0 : Option (Grid 12) := box10458_13_gram30_run0Rows.map Grid.ofRows
private theorem box10458_13_gram30_run0_eq : (box10458_13_gram24_right.bind (run row10458Orientation.signs 10 0x54a0b084b4a38143a043804370435043a3414031)) = box10458_13_gram30_run0 := by decide +kernel

private theorem box10458_13_gram30_run : box10458_13_gram24_right.bind (run row10458Orientation.signs 10 0x54a0b084b4a38143a043804370435043a3414031) = box10458_13_gram30_run0 :=
  box10458_13_gram30_run0_eq

private def box10458_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram30_run0 0 0 3 9 (-114509227300970) false).map Grid.toRows)
private def box10458_13_gram30_left : Option (Grid 12) := box10458_13_gram30_leftRows.map Grid.ofRows
private theorem box10458_13_gram30_left_eq : splitChild? row10458Orientation.signs box10458_13_gram30_run0 0 0 3 9 (-114509227300970) false = box10458_13_gram30_left := by decide +kernel

private def box10458_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram30_run0 0 0 3 9 (-114509227300970) true).map Grid.toRows)
private def box10458_13_gram30_right : Option (Grid 12) := box10458_13_gram30_rightRows.map Grid.ofRows
private theorem box10458_13_gram30_right_eq : splitChild? row10458Orientation.signs box10458_13_gram30_run0 0 0 3 9 (-114509227300970) true = box10458_13_gram30_right := by decide +kernel

private def box10458_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram30_left.bind (run row10458Orientation.signs 32 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8b298539782b6927695a453745074b9a354a3b2a37693a243a04354a063903290827042706098a397639753979276a794a394a094957487937493709398439043))).map Grid.toRows)
private def box10458_13_gram31_run0 : Option (Grid 12) := box10458_13_gram31_run0Rows.map Grid.ofRows
private theorem box10458_13_gram31_run0_eq : (box10458_13_gram30_left.bind (run row10458Orientation.signs 32 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8b298539782b6927695a453745074b9a354a3b2a37693a243a04354a063903290827042706098a397639753979276a794a394a094957487937493709398439043)) = box10458_13_gram31_run0 := by decide +kernel

private def box10458_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram31_run0.bind (run row10458Orientation.signs 16 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8))).map Grid.toRows)
private def box10458_13_gram31_run32 : Option (Grid 12) := box10458_13_gram31_run32Rows.map Grid.ofRows
private theorem box10458_13_gram31_run32_eq : (box10458_13_gram31_run0.bind (run row10458Orientation.signs 16 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8)) = box10458_13_gram31_run32 := by decide +kernel

private theorem box10458_13_gram31_run : box10458_13_gram30_left.bind (run row10458Orientation.signs 48 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8b298539782b6927695a453745074b9a354a3b2a37693a243a04354a063903290827042706098a397639753979276a794a394a094957487937493709398439043) = box10458_13_gram31_run32 :=
  run_from_eq row10458Orientation.signs 32 16 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8b298539782b6927695a453745074b9a354a3b2a37693a243a04354a063903290827042706098a397639753979276a794a394a094957487937493709398439043 box10458_13_gram31_run0_eq (box10458_13_gram31_run32_eq)

def box10458_13_gram31 : Tree 12 := .close 48 0xb05454a3b043504354b0b4a0b480a340a0b8539795a45374507454a3b052b0a8b298539782b6927695a453745074b9a354a3b2a37693a243a04354a063903290827042706098a397639753979276a794a394a094957487937493709398439043
private theorem box10458_13_gram31_checked : box10458_13_gram31.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram31_run (by decide +kernel)

private def box10458_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram30_right.bind (run row10458Orientation.signs 22 0x54a0507454a0507454a0b791b198927691a45074b9a376937183a143a04363bab3a8a397a793879374939873))).map Grid.toRows)
private def box10458_13_gram32_run0 : Option (Grid 12) := box10458_13_gram32_run0Rows.map Grid.ofRows
private theorem box10458_13_gram32_run0_eq : (box10458_13_gram30_right.bind (run row10458Orientation.signs 22 0x54a0507454a0507454a0b791b198927691a45074b9a376937183a143a04363bab3a8a397a793879374939873)) = box10458_13_gram32_run0 := by decide +kernel

private theorem box10458_13_gram32_run : box10458_13_gram30_right.bind (run row10458Orientation.signs 22 0x54a0507454a0507454a0b791b198927691a45074b9a376937183a143a04363bab3a8a397a793879374939873) = box10458_13_gram32_run0 :=
  box10458_13_gram32_run0_eq

private def box10458_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram32_run0 0 0 3 4 (86099379640617) false).map Grid.toRows)
private def box10458_13_gram32_left : Option (Grid 12) := box10458_13_gram32_leftRows.map Grid.ofRows
private theorem box10458_13_gram32_left_eq : splitChild? row10458Orientation.signs box10458_13_gram32_run0 0 0 3 4 (86099379640617) false = box10458_13_gram32_left := by decide +kernel

private def box10458_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram32_run0 0 0 3 4 (86099379640617) true).map Grid.toRows)
private def box10458_13_gram32_right : Option (Grid 12) := box10458_13_gram32_rightRows.map Grid.ofRows
private theorem box10458_13_gram32_right_eq : splitChild? row10458Orientation.signs box10458_13_gram32_run0 0 0 3 4 (86099379640617) true = box10458_13_gram32_right := by decide +kernel

private def box10458_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram32_left.bind (run row10458Orientation.signs 32 0xb05454a3b0435043b052b4a0b480a340a0b8539795a45374507454a3b052b29882b653745074b27154a082705340b0a8749398738743a043804370435043a3414031))).map Grid.toRows)
private def box10458_13_gram33_run0 : Option (Grid 12) := box10458_13_gram33_run0Rows.map Grid.ofRows
private theorem box10458_13_gram33_run0_eq : (box10458_13_gram32_left.bind (run row10458Orientation.signs 32 0xb05454a3b0435043b052b4a0b480a340a0b8539795a45374507454a3b052b29882b653745074b27154a082705340b0a8749398738743a043804370435043a3414031)) = box10458_13_gram33_run0 := by decide +kernel

private def box10458_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram33_run0.bind (run row10458Orientation.signs 1 0xb054))).map Grid.toRows)
private def box10458_13_gram33_run32 : Option (Grid 12) := box10458_13_gram33_run32Rows.map Grid.ofRows
private theorem box10458_13_gram33_run32_eq : (box10458_13_gram33_run0.bind (run row10458Orientation.signs 1 0xb054)) = box10458_13_gram33_run32 := by decide +kernel

private theorem box10458_13_gram33_run : box10458_13_gram32_left.bind (run row10458Orientation.signs 33 0xb05454a3b0435043b052b4a0b480a340a0b8539795a45374507454a3b052b29882b653745074b27154a082705340b0a8749398738743a043804370435043a3414031) = box10458_13_gram33_run32 :=
  run_from_eq row10458Orientation.signs 32 1 0xb05454a3b0435043b052b4a0b480a340a0b8539795a45374507454a3b052b29882b653745074b27154a082705340b0a8749398738743a043804370435043a3414031 box10458_13_gram33_run0_eq (box10458_13_gram33_run32_eq)

def box10458_13_gram33 : Tree 12 := .close 33 0xb05454a3b0435043b052b4a0b480a340a0b8539795a45374507454a3b052b29882b653745074b27154a082705340b0a8749398738743a043804370435043a3414031
private theorem box10458_13_gram33_checked : box10458_13_gram33.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram33_run (by decide +kernel)

private def box10458_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram32_right.bind (run row10458Orientation.signs 32 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a8402130a0b8b0a8507454a3b052b791b27154a0329021705340b19891a490a4a3945074b9a374937093718398738743a1438143a0439043804370435043a3414031))).map Grid.toRows)
private def box10458_13_gram34_run0 : Option (Grid 12) := box10458_13_gram34_run0Rows.map Grid.ofRows
private theorem box10458_13_gram34_run0_eq : (box10458_13_gram32_right.bind (run row10458Orientation.signs 32 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a8402130a0b8b0a8507454a3b052b791b27154a0329021705340b19891a490a4a3945074b9a374937093718398738743a1438143a0439043804370435043a3414031)) = box10458_13_gram34_run0 := by decide +kernel

private def box10458_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram34_run0.bind (run row10458Orientation.signs 11 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a840))).map Grid.toRows)
private def box10458_13_gram34_run32 : Option (Grid 12) := box10458_13_gram34_run32Rows.map Grid.ofRows
private theorem box10458_13_gram34_run32_eq : (box10458_13_gram34_run0.bind (run row10458Orientation.signs 11 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a840)) = box10458_13_gram34_run32 := by decide +kernel

private theorem box10458_13_gram34_run : box10458_13_gram32_right.bind (run row10458Orientation.signs 43 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a8402130a0b8b0a8507454a3b052b791b27154a0329021705340b19891a490a4a3945074b9a374937093718398738743a1438143a0439043804370435043a3414031) = box10458_13_gram34_run32 :=
  run_from_eq row10458Orientation.signs 32 11 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a8402130a0b8b0a8507454a3b052b791b27154a0329021705340b19891a490a4a3945074b9a374937093718398738743a1438143a0439043804370435043a3414031 box10458_13_gram34_run0_eq (box10458_13_gram34_run32_eq)

def box10458_13_gram34 : Tree 12 := .close 43 0xb4a0ba80b480a840a0b8b0a8b052b271b741b480a8402130a0b8b0a8507454a3b052b791b27154a0329021705340b19891a490a4a3945074b9a374937093718398738743a1438143a0439043804370435043a3414031
private theorem box10458_13_gram34_checked : box10458_13_gram34.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram34_run (by decide +kernel)

def box10458_13_gram32 : Tree 12 := .split 22 0x54a0507454a0507454a0b791b198927691a45074b9a376937183a143a04363bab3a8a397a793879374939873 3 4 (86099379640617) box10458_13_gram33 box10458_13_gram34
private theorem box10458_13_gram32_checked : box10458_13_gram32.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram32_run box10458_13_gram32_left_eq box10458_13_gram32_right_eq box10458_13_gram33_checked box10458_13_gram34_checked

def box10458_13_gram30 : Tree 12 := .split 10 0x54a0b084b4a38143a043804370435043a3414031 3 9 (-114509227300970) box10458_13_gram31 box10458_13_gram32
private theorem box10458_13_gram30_checked : box10458_13_gram30.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram30_run box10458_13_gram30_left_eq box10458_13_gram30_right_eq box10458_13_gram31_checked box10458_13_gram32_checked

def box10458_13_gram24 : Tree 12 := .split 9 0xb0a660a8a397a783a0438271b3a8a3978793 3 4 (83117874011045) box10458_13_gram25 box10458_13_gram30
private theorem box10458_13_gram24_checked : box10458_13_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram24_run box10458_13_gram24_left_eq box10458_13_gram24_right_eq box10458_13_gram25_checked box10458_13_gram30_checked

def box10458_13_gram20 : Tree 12 := .split 26 0xa341a140b0a6a043823160a8a397a043a741a34182414270327021704210a198a098718398739073874381438043704350434031 3 9 (-119519207845626) box10458_13_gram21 box10458_13_gram24
private theorem box10458_13_gram20_checked : box10458_13_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram20_run box10458_13_gram20_left_eq box10458_13_gram20_right_eq box10458_13_gram21_checked box10458_13_gram24_checked

private def box10458_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram19_right.bind (run row10458Orientation.signs 19 0xb084b0a6a043a397b184a740421060a8b498a198a098a394a094984387438143904380434031))).map Grid.toRows)
private def box10458_13_gram35_run0 : Option (Grid 12) := box10458_13_gram35_run0Rows.map Grid.ofRows
private theorem box10458_13_gram35_run0_eq : (box10458_13_gram19_right.bind (run row10458Orientation.signs 19 0xb084b0a6a043a397b184a740421060a8b498a198a098a394a094984387438143904380434031)) = box10458_13_gram35_run0 := by decide +kernel

private theorem box10458_13_gram35_run : box10458_13_gram19_right.bind (run row10458Orientation.signs 19 0xb084b0a6a043a397b184a740421060a8b498a198a098a394a094984387438143904380434031) = box10458_13_gram35_run0 :=
  box10458_13_gram35_run0_eq

private def box10458_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram35_run0 0 0 3 9 (-119519207845626) false).map Grid.toRows)
private def box10458_13_gram35_left : Option (Grid 12) := box10458_13_gram35_leftRows.map Grid.ofRows
private theorem box10458_13_gram35_left_eq : splitChild? row10458Orientation.signs box10458_13_gram35_run0 0 0 3 9 (-119519207845626) false = box10458_13_gram35_left := by decide +kernel

private def box10458_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram35_run0 0 0 3 9 (-119519207845626) true).map Grid.toRows)
private def box10458_13_gram35_right : Option (Grid 12) := box10458_13_gram35_rightRows.map Grid.ofRows
private theorem box10458_13_gram35_right_eq : splitChild? row10458Orientation.signs box10458_13_gram35_run0 0 0 3 9 (-119519207845626) true = box10458_13_gram35_right := by decide +kernel

private def box10458_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram35_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram36_run0 : Option (Grid 12) := box10458_13_gram36_run0Rows.map Grid.ofRows
private theorem box10458_13_gram36_run0_eq : (box10458_13_gram35_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram36_run0 := by decide +kernel

private theorem box10458_13_gram36_run : box10458_13_gram35_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram36_run0 :=
  box10458_13_gram36_run0_eq

def box10458_13_gram36 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram36_checked : box10458_13_gram36.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram36_run (by decide +kernel)

private def box10458_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram35_right.bind (run row10458Orientation.signs 15 0x2130b7913290b198927690a4b9a376937183a043b3a863a8a397a7938793))).map Grid.toRows)
private def box10458_13_gram37_run0 : Option (Grid 12) := box10458_13_gram37_run0Rows.map Grid.ofRows
private theorem box10458_13_gram37_run0_eq : (box10458_13_gram35_right.bind (run row10458Orientation.signs 15 0x2130b7913290b198927690a4b9a376937183a043b3a863a8a397a7938793)) = box10458_13_gram37_run0 := by decide +kernel

private theorem box10458_13_gram37_run : box10458_13_gram35_right.bind (run row10458Orientation.signs 15 0x2130b7913290b198927690a4b9a376937183a043b3a863a8a397a7938793) = box10458_13_gram37_run0 :=
  box10458_13_gram37_run0_eq

private def box10458_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram37_run0 0 0 3 4 (95043896529335) false).map Grid.toRows)
private def box10458_13_gram37_left : Option (Grid 12) := box10458_13_gram37_leftRows.map Grid.ofRows
private theorem box10458_13_gram37_left_eq : splitChild? row10458Orientation.signs box10458_13_gram37_run0 0 0 3 4 (95043896529335) false = box10458_13_gram37_left := by decide +kernel

private def box10458_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram37_run0 0 0 3 4 (95043896529335) true).map Grid.toRows)
private def box10458_13_gram37_right : Option (Grid 12) := box10458_13_gram37_rightRows.map Grid.ofRows
private theorem box10458_13_gram37_right_eq : splitChild? row10458Orientation.signs box10458_13_gram37_run0 0 0 3 4 (95043896529335) true = box10458_13_gram37_right := by decide +kernel

private def box10458_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram37_left.bind (run row10458Orientation.signs 32 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290b480a8402130a0b8b198927676936493b062b791b27163903290a840b9a8b0a860a8b19891a490a4a094718398438743a14391438143a0439043804370434031))).map Grid.toRows)
private def box10458_13_gram38_run0 : Option (Grid 12) := box10458_13_gram38_run0Rows.map Grid.ofRows
private theorem box10458_13_gram38_run0_eq : (box10458_13_gram37_left.bind (run row10458Orientation.signs 32 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290b480a8402130a0b8b198927676936493b062b791b27163903290a840b9a8b0a860a8b19891a490a4a094718398438743a14391438143a0439043804370434031)) = box10458_13_gram38_run0 := by decide +kernel

private def box10458_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram38_run0.bind (run row10458Orientation.signs 30 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290))).map Grid.toRows)
private def box10458_13_gram38_run32 : Option (Grid 12) := box10458_13_gram38_run32Rows.map Grid.ofRows
private theorem box10458_13_gram38_run32_eq : (box10458_13_gram38_run0.bind (run row10458Orientation.signs 30 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290)) = box10458_13_gram38_run32 := by decide +kernel

private theorem box10458_13_gram38_run : box10458_13_gram37_left.bind (run row10458Orientation.signs 62 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290b480a8402130a0b8b198927676936493b062b791b27163903290a840b9a8b0a860a8b19891a490a4a094718398438743a14391438143a0439043804370434031) = box10458_13_gram38_run32 :=
  run_from_eq row10458Orientation.signs 32 30 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290b480a8402130a0b8b198927676936493b062b791b27163903290a840b9a8b0a860a8b19891a490a4a094718398438743a14391438143a0439043804370434031 box10458_13_gram38_run0_eq (box10458_13_gram38_run32_eq)

def box10458_13_gram38 : Tree 12 := .close 62 0xb480b420b0a842b6ba75ba94b243b062b7914231b4a0b980b480a840b740b240324021306420a0b8b3a8b0a8b19842b6b984b062b2714231b4a03290b480a8402130a0b8b198927676936493b062b791b27163903290a840b9a8b0a860a8b19891a490a4a094718398438743a14391438143a0439043804370434031
private theorem box10458_13_gram38_checked : box10458_13_gram38.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram38_run (by decide +kernel)

private def box10458_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram37_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram39_run0 : Option (Grid 12) := box10458_13_gram39_run0Rows.map Grid.ofRows
private theorem box10458_13_gram39_run0_eq : (box10458_13_gram37_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram39_run0 := by decide +kernel

private theorem box10458_13_gram39_run : box10458_13_gram37_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram39_run0 :=
  box10458_13_gram39_run0_eq

def box10458_13_gram39 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram39_checked : box10458_13_gram39.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram39_run (by decide +kernel)

def box10458_13_gram37 : Tree 12 := .split 15 0x2130b7913290b198927690a4b9a376937183a043b3a863a8a397a7938793 3 4 (95043896529335) box10458_13_gram38 box10458_13_gram39
private theorem box10458_13_gram37_checked : box10458_13_gram37.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram37_run box10458_13_gram37_left_eq box10458_13_gram37_right_eq box10458_13_gram38_checked box10458_13_gram39_checked

def box10458_13_gram35 : Tree 12 := .split 19 0xb084b0a6a043a397b184a740421060a8b498a198a098a394a094984387438143904380434031 3 9 (-119519207845626) box10458_13_gram36 box10458_13_gram37
private theorem box10458_13_gram35_checked : box10458_13_gram35.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram35_run box10458_13_gram35_left_eq box10458_13_gram35_right_eq box10458_13_gram36_checked box10458_13_gram37_checked

def box10458_13_gram19 : Tree 12 := .split 3 0xa041a1989843 3 4 (89080885270190) box10458_13_gram20 box10458_13_gram35
theorem box10458_13_gram19_checked : box10458_13_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram19_run box10458_13_gram19_left_eq box10458_13_gram19_right_eq box10458_13_gram20_checked box10458_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
