module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram22_left.bind (run row27785Orientation.signs 3 0xb384b0836481))).map Grid.toRows)
private def box27785_10_gram23_run0 : Option (Grid 12) := box27785_10_gram23_run0Rows.map Grid.ofRows
private theorem box27785_10_gram23_run0_eq : (box27785_10_gram22_left.bind (run row27785Orientation.signs 3 0xb384b0836481)) = box27785_10_gram23_run0 := by decide +kernel

private theorem box27785_10_gram23_run : box27785_10_gram22_left.bind (run row27785Orientation.signs 3 0xb384b0836481) = box27785_10_gram23_run0 :=
  box27785_10_gram23_run0_eq

private def box27785_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram23_run0 0 0 3 4 (106179984754186) false).map Grid.toRows)
private def box27785_10_gram23_left : Option (Grid 12) := box27785_10_gram23_leftRows.map Grid.ofRows
private theorem box27785_10_gram23_left_eq : splitChild? row27785Orientation.signs box27785_10_gram23_run0 0 0 3 4 (106179984754186) false = box27785_10_gram23_left := by decide +kernel

private def box27785_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram23_run0 0 0 3 4 (106179984754186) true).map Grid.toRows)
private def box27785_10_gram23_right : Option (Grid 12) := box27785_10_gram23_rightRows.map Grid.ofRows
private theorem box27785_10_gram23_right_eq : splitChild? row27785Orientation.signs box27785_10_gram23_run0 0 0 3 4 (106179984754186) true = box27785_10_gram23_right := by decide +kernel

private def box27785_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram23_left.bind (run row27785Orientation.signs 6 0xa1939143b043904354314031))).map Grid.toRows)
private def box27785_10_gram24_run0 : Option (Grid 12) := box27785_10_gram24_run0Rows.map Grid.ofRows
private theorem box27785_10_gram24_run0_eq : (box27785_10_gram23_left.bind (run row27785Orientation.signs 6 0xa1939143b043904354314031)) = box27785_10_gram24_run0 := by decide +kernel

private theorem box27785_10_gram24_run : box27785_10_gram23_left.bind (run row27785Orientation.signs 6 0xa1939143b043904354314031) = box27785_10_gram24_run0 :=
  box27785_10_gram24_run0_eq

private def box27785_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram24_run0 0 0 4 8 (-97930000292561) false).map Grid.toRows)
private def box27785_10_gram24_left : Option (Grid 12) := box27785_10_gram24_leftRows.map Grid.ofRows
private theorem box27785_10_gram24_left_eq : splitChild? row27785Orientation.signs box27785_10_gram24_run0 0 0 4 8 (-97930000292561) false = box27785_10_gram24_left := by decide +kernel

private def box27785_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram24_run0 0 0 4 8 (-97930000292561) true).map Grid.toRows)
private def box27785_10_gram24_right : Option (Grid 12) := box27785_10_gram24_rightRows.map Grid.ofRows
private theorem box27785_10_gram24_right_eq : splitChild? row27785Orientation.signs box27785_10_gram24_run0 0 0 4 8 (-97930000292561) true = box27785_10_gram24_right := by decide +kernel

private def box27785_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram24_left.bind (run row27785Orientation.signs 32 0xa3b8b7a861b7ba74b7a864b7ba74b7a8ba7460723270b7a875a470a4ba74a043b490a3b8b7a8ba84ba74b193b083a041b490a784b3847384a184b08480436481))).map Grid.toRows)
private def box27785_10_gram25_run0 : Option (Grid 12) := box27785_10_gram25_run0Rows.map Grid.ofRows
private theorem box27785_10_gram25_run0_eq : (box27785_10_gram24_left.bind (run row27785Orientation.signs 32 0xa3b8b7a861b7ba74b7a864b7ba74b7a8ba7460723270b7a875a470a4ba74a043b490a3b8b7a8ba84ba74b193b083a041b490a784b3847384a184b08480436481)) = box27785_10_gram25_run0 := by decide +kernel

private theorem box27785_10_gram25_run : box27785_10_gram24_left.bind (run row27785Orientation.signs 32 0xa3b8b7a861b7ba74b7a864b7ba74b7a8ba7460723270b7a875a470a4ba74a043b490a3b8b7a8ba84ba74b193b083a041b490a784b3847384a184b08480436481) = box27785_10_gram25_run0 :=
  box27785_10_gram25_run0_eq

private def box27785_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram25_run0 0 0 3 4 (96533864651385) false).map Grid.toRows)
private def box27785_10_gram25_left : Option (Grid 12) := box27785_10_gram25_leftRows.map Grid.ofRows
private theorem box27785_10_gram25_left_eq : splitChild? row27785Orientation.signs box27785_10_gram25_run0 0 0 3 4 (96533864651385) false = box27785_10_gram25_left := by decide +kernel

private def box27785_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram25_run0 0 0 3 4 (96533864651385) true).map Grid.toRows)
private def box27785_10_gram25_right : Option (Grid 12) := box27785_10_gram25_rightRows.map Grid.ofRows
private theorem box27785_10_gram25_right_eq : splitChild? row27785Orientation.signs box27785_10_gram25_run0 0 0 3 4 (96533864651385) true = box27785_10_gram25_right := by decide +kernel

private def box27785_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram25_left.bind (run row27785Orientation.signs 14 0x706276b16175762060b475a471a470a454a3a143b043a04354314031))).map Grid.toRows)
private def box27785_10_gram26_run0 : Option (Grid 12) := box27785_10_gram26_run0Rows.map Grid.ofRows
private theorem box27785_10_gram26_run0_eq : (box27785_10_gram25_left.bind (run row27785Orientation.signs 14 0x706276b16175762060b475a471a470a454a3a143b043a04354314031)) = box27785_10_gram26_run0 := by decide +kernel

private theorem box27785_10_gram26_run : box27785_10_gram25_left.bind (run row27785Orientation.signs 14 0x706276b16175762060b475a471a470a454a3a143b043a04354314031) = box27785_10_gram26_run0 :=
  box27785_10_gram26_run0_eq

def box27785_10_gram26 : Tree 12 := .close 14 0x706276b16175762060b475a471a470a454a3a143b043a04354314031
private theorem box27785_10_gram26_checked : box27785_10_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram26_run (by decide +kernel)

private def box27785_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram25_right.bind (run row27785Orientation.signs 32 0x715275323240213042b752b6b27675a352a3a273a253b571b5415341b490b2703270762073b460b475a471a470a4b3847384b08454a3b1935273a1439143b043a043904380434031))).map Grid.toRows)
private def box27785_10_gram27_run0 : Option (Grid 12) := box27785_10_gram27_run0Rows.map Grid.ofRows
private theorem box27785_10_gram27_run0_eq : (box27785_10_gram25_right.bind (run row27785Orientation.signs 32 0x715275323240213042b752b6b27675a352a3a273a253b571b5415341b490b2703270762073b460b475a471a470a4b3847384b08454a3b1935273a1439143b043a043904380434031)) = box27785_10_gram27_run0 := by decide +kernel

private def box27785_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram27_run0.bind (run row27785Orientation.signs 4 0x7152753232402130))).map Grid.toRows)
private def box27785_10_gram27_run32 : Option (Grid 12) := box27785_10_gram27_run32Rows.map Grid.ofRows
private theorem box27785_10_gram27_run32_eq : (box27785_10_gram27_run0.bind (run row27785Orientation.signs 4 0x7152753232402130)) = box27785_10_gram27_run32 := by decide +kernel

private theorem box27785_10_gram27_run : box27785_10_gram25_right.bind (run row27785Orientation.signs 36 0x715275323240213042b752b6b27675a352a3a273a253b571b5415341b490b2703270762073b460b475a471a470a4b3847384b08454a3b1935273a1439143b043a043904380434031) = box27785_10_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 4 0x715275323240213042b752b6b27675a352a3a273a253b571b5415341b490b2703270762073b460b475a471a470a4b3847384b08454a3b1935273a1439143b043a043904380434031 box27785_10_gram27_run0_eq (box27785_10_gram27_run32_eq)

def box27785_10_gram27 : Tree 12 := .close 36 0x715275323240213042b752b6b27675a352a3a273a253b571b5415341b490b2703270762073b460b475a471a470a4b3847384b08454a3b1935273a1439143b043a043904380434031
private theorem box27785_10_gram27_checked : box27785_10_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram27_run (by decide +kernel)

def box27785_10_gram25 : Tree 12 := .split 32 0xa3b8b7a861b7ba74b7a864b7ba74b7a8ba7460723270b7a875a470a4ba74a043b490a3b8b7a8ba84ba74b193b083a041b490a784b3847384a184b08480436481 3 4 (96533864651385) box27785_10_gram26 box27785_10_gram27
private theorem box27785_10_gram25_checked : box27785_10_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram25_run box27785_10_gram25_left_eq box27785_10_gram25_right_eq box27785_10_gram26_checked box27785_10_gram27_checked

private def box27785_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram24_right.bind (run row27785Orientation.signs 5 0xa041b490a784b184a184))).map Grid.toRows)
private def box27785_10_gram28_run0 : Option (Grid 12) := box27785_10_gram28_run0Rows.map Grid.ofRows
private theorem box27785_10_gram28_run0_eq : (box27785_10_gram24_right.bind (run row27785Orientation.signs 5 0xa041b490a784b184a184)) = box27785_10_gram28_run0 := by decide +kernel

private theorem box27785_10_gram28_run : box27785_10_gram24_right.bind (run row27785Orientation.signs 5 0xa041b490a784b184a184) = box27785_10_gram28_run0 :=
  box27785_10_gram28_run0_eq

private def box27785_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram28_run0 0 0 3 4 (96533864651385) false).map Grid.toRows)
private def box27785_10_gram28_left : Option (Grid 12) := box27785_10_gram28_leftRows.map Grid.ofRows
private theorem box27785_10_gram28_left_eq : splitChild? row27785Orientation.signs box27785_10_gram28_run0 0 0 3 4 (96533864651385) false = box27785_10_gram28_left := by decide +kernel

private def box27785_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram28_run0 0 0 3 4 (96533864651385) true).map Grid.toRows)
private def box27785_10_gram28_right : Option (Grid 12) := box27785_10_gram28_rightRows.map Grid.ofRows
private theorem box27785_10_gram28_right_eq : splitChild? row27785Orientation.signs box27785_10_gram28_run0 0 0 3 4 (96533864651385) true = box27785_10_gram28_right := by decide +kernel

private def box27785_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram28_left.bind (run row27785Orientation.signs 32 0x408770b6b07660b4b064607276b16481645186217621b7a8617575a4ba8454a376b2b2818271b49021808270ba4061a571a470a4a384a184b084a084b193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_10_gram29_run0 : Option (Grid 12) := box27785_10_gram29_run0Rows.map Grid.ofRows
private theorem box27785_10_gram29_run0_eq : (box27785_10_gram28_left.bind (run row27785Orientation.signs 32 0x408770b6b07660b4b064607276b16481645186217621b7a8617575a4ba8454a376b2b2818271b49021808270ba4061a571a470a4a384a184b084a084b193b08391438143a0439043804354314031)) = box27785_10_gram29_run0 := by decide +kernel

private def box27785_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram29_run0.bind (run row27785Orientation.signs 7 0x408770b6b07660b4b064607276b1))).map Grid.toRows)
private def box27785_10_gram29_run32 : Option (Grid 12) := box27785_10_gram29_run32Rows.map Grid.ofRows
private theorem box27785_10_gram29_run32_eq : (box27785_10_gram29_run0.bind (run row27785Orientation.signs 7 0x408770b6b07660b4b064607276b1)) = box27785_10_gram29_run32 := by decide +kernel

private theorem box27785_10_gram29_run : box27785_10_gram28_left.bind (run row27785Orientation.signs 39 0x408770b6b07660b4b064607276b16481645186217621b7a8617575a4ba8454a376b2b2818271b49021808270ba4061a571a470a4a384a184b084a084b193b08391438143a0439043804354314031) = box27785_10_gram29_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x408770b6b07660b4b064607276b16481645186217621b7a8617575a4ba8454a376b2b2818271b49021808270ba4061a571a470a4a384a184b084a084b193b08391438143a0439043804354314031 box27785_10_gram29_run0_eq (box27785_10_gram29_run32_eq)

def box27785_10_gram29 : Tree 12 := .close 39 0x408770b6b07660b4b064607276b16481645186217621b7a8617575a4ba8454a376b2b2818271b49021808270ba4061a571a470a4a384a184b084a084b193b08391438143a0439043804354314031
private theorem box27785_10_gram29_checked : box27785_10_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram29_run (by decide +kernel)

private def box27785_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram28_right.bind (run row27785Orientation.signs 32 0x706276b16175762075b660b475a454a37620a3b8b7a864b761a560b471a4a1936072b541ba40a940762064b760b470a454a3a043a3b8b7a864b7ba84b1936072b490ba4070a4b384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_10_gram30_run0 : Option (Grid 12) := box27785_10_gram30_run0Rows.map Grid.ofRows
private theorem box27785_10_gram30_run0_eq : (box27785_10_gram28_right.bind (run row27785Orientation.signs 32 0x706276b16175762075b660b475a454a37620a3b8b7a864b761a560b471a4a1936072b541ba40a940762064b760b470a454a3a043a3b8b7a864b7ba84b1936072b490ba4070a4b384b0849143b043a043904380434031)) = box27785_10_gram30_run0 := by decide +kernel

private def box27785_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram30_run0.bind (run row27785Orientation.signs 11 0x706276b16175762075b660b475a454a37620a3b8b7a8))).map Grid.toRows)
private def box27785_10_gram30_run32 : Option (Grid 12) := box27785_10_gram30_run32Rows.map Grid.ofRows
private theorem box27785_10_gram30_run32_eq : (box27785_10_gram30_run0.bind (run row27785Orientation.signs 11 0x706276b16175762075b660b475a454a37620a3b8b7a8)) = box27785_10_gram30_run32 := by decide +kernel

private theorem box27785_10_gram30_run : box27785_10_gram28_right.bind (run row27785Orientation.signs 43 0x706276b16175762075b660b475a454a37620a3b8b7a864b761a560b471a4a1936072b541ba40a940762064b760b470a454a3a043a3b8b7a864b7ba84b1936072b490ba4070a4b384b0849143b043a043904380434031) = box27785_10_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0x706276b16175762075b660b475a454a37620a3b8b7a864b761a560b471a4a1936072b541ba40a940762064b760b470a454a3a043a3b8b7a864b7ba84b1936072b490ba4070a4b384b0849143b043a043904380434031 box27785_10_gram30_run0_eq (box27785_10_gram30_run32_eq)

def box27785_10_gram30 : Tree 12 := .close 43 0x706276b16175762075b660b475a454a37620a3b8b7a864b761a560b471a4a1936072b541ba40a940762064b760b470a454a3a043a3b8b7a864b7ba84b1936072b490ba4070a4b384b0849143b043a043904380434031
private theorem box27785_10_gram30_checked : box27785_10_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram30_run (by decide +kernel)

def box27785_10_gram28 : Tree 12 := .split 5 0xa041b490a784b184a184 3 4 (96533864651385) box27785_10_gram29 box27785_10_gram30
private theorem box27785_10_gram28_checked : box27785_10_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram28_run box27785_10_gram28_left_eq box27785_10_gram28_right_eq box27785_10_gram29_checked box27785_10_gram30_checked

def box27785_10_gram24 : Tree 12 := .split 6 0xa1939143b043904354314031 4 8 (-97930000292561) box27785_10_gram25 box27785_10_gram28
private theorem box27785_10_gram24_checked : box27785_10_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram24_run box27785_10_gram24_left_eq box27785_10_gram24_right_eq box27785_10_gram25_checked box27785_10_gram28_checked

private def box27785_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram23_right.bind (run row27785Orientation.signs 12 0xa193a3b8ba84b490b083ba73b38473849143904380434031))).map Grid.toRows)
private def box27785_10_gram31_run0 : Option (Grid 12) := box27785_10_gram31_run0Rows.map Grid.ofRows
private theorem box27785_10_gram31_run0_eq : (box27785_10_gram23_right.bind (run row27785Orientation.signs 12 0xa193a3b8ba84b490b083ba73b38473849143904380434031)) = box27785_10_gram31_run0 := by decide +kernel

private theorem box27785_10_gram31_run : box27785_10_gram23_right.bind (run row27785Orientation.signs 12 0xa193a3b8ba84b490b083ba73b38473849143904380434031) = box27785_10_gram31_run0 :=
  box27785_10_gram31_run0_eq

private def box27785_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram31_run0 0 0 4 8 (-97930000292561) false).map Grid.toRows)
private def box27785_10_gram31_left : Option (Grid 12) := box27785_10_gram31_leftRows.map Grid.ofRows
private theorem box27785_10_gram31_left_eq : splitChild? row27785Orientation.signs box27785_10_gram31_run0 0 0 4 8 (-97930000292561) false = box27785_10_gram31_left := by decide +kernel

private def box27785_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram31_run0 0 0 4 8 (-97930000292561) true).map Grid.toRows)
private def box27785_10_gram31_right : Option (Grid 12) := box27785_10_gram31_rightRows.map Grid.ofRows
private theorem box27785_10_gram31_right_eq : splitChild? row27785Orientation.signs box27785_10_gram31_run0 0 0 4 8 (-97930000292561) true = box27785_10_gram31_right := by decide +kernel

private def box27785_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram31_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_10_gram32_run0 : Option (Grid 12) := box27785_10_gram32_run0Rows.map Grid.ofRows
private theorem box27785_10_gram32_run0_eq : (box27785_10_gram31_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_10_gram32_run0 := by decide +kernel

private theorem box27785_10_gram32_run : box27785_10_gram31_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_10_gram32_run0 :=
  box27785_10_gram32_run0_eq

def box27785_10_gram32 : Tree 12 := .close 1 0x8043
private theorem box27785_10_gram32_checked : box27785_10_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram32_run (by decide +kernel)

private def box27785_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram31_right.bind (run row27785Orientation.signs 13 0xa273327064b770a4a084a041a3b8b7a8a287ba84a7847384a184))).map Grid.toRows)
private def box27785_10_gram33_run0 : Option (Grid 12) := box27785_10_gram33_run0Rows.map Grid.ofRows
private theorem box27785_10_gram33_run0_eq : (box27785_10_gram31_right.bind (run row27785Orientation.signs 13 0xa273327064b770a4a084a041a3b8b7a8a287ba84a7847384a184)) = box27785_10_gram33_run0 := by decide +kernel

private theorem box27785_10_gram33_run : box27785_10_gram31_right.bind (run row27785Orientation.signs 13 0xa273327064b770a4a084a041a3b8b7a8a287ba84a7847384a184) = box27785_10_gram33_run0 :=
  box27785_10_gram33_run0_eq

private def box27785_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram33_run0 0 0 3 4 (115826104856987) false).map Grid.toRows)
private def box27785_10_gram33_left : Option (Grid 12) := box27785_10_gram33_leftRows.map Grid.ofRows
private theorem box27785_10_gram33_left_eq : splitChild? row27785Orientation.signs box27785_10_gram33_run0 0 0 3 4 (115826104856987) false = box27785_10_gram33_left := by decide +kernel

private def box27785_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram33_run0 0 0 3 4 (115826104856987) true).map Grid.toRows)
private def box27785_10_gram33_right : Option (Grid 12) := box27785_10_gram33_rightRows.map Grid.ofRows
private theorem box27785_10_gram33_right_eq : splitChild? row27785Orientation.signs box27785_10_gram33_run0 0 0 3 4 (115826104856987) true = box27785_10_gram33_right := by decide +kernel

private def box27785_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram33_left.bind (run row27785Orientation.signs 32 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130a620a3b8b7a864b770b460b471a4a184a193a2736072b54132a0b490ba40a94073b481b470a4738454a3b193b083a2739143b043a043904380435431403132a0))).map Grid.toRows)
private def box27785_10_gram34_run0 : Option (Grid 12) := box27785_10_gram34_run0Rows.map Grid.ofRows
private theorem box27785_10_gram34_run0_eq : (box27785_10_gram33_left.bind (run row27785Orientation.signs 32 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130a620a3b8b7a864b770b460b471a4a184a193a2736072b54132a0b490ba40a94073b481b470a4738454a3b193b083a2739143b043a043904380435431403132a0)) = box27785_10_gram34_run0 := by decide +kernel

private def box27785_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram34_run0.bind (run row27785Orientation.signs 25 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130))).map Grid.toRows)
private def box27785_10_gram34_run32 : Option (Grid 12) := box27785_10_gram34_run32Rows.map Grid.ofRows
private theorem box27785_10_gram34_run32_eq : (box27785_10_gram34_run0.bind (run row27785Orientation.signs 25 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130)) = box27785_10_gram34_run32 := by decide +kernel

private theorem box27785_10_gram34_run : box27785_10_gram33_left.bind (run row27785Orientation.signs 57 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130a620a3b8b7a864b770b460b471a4a184a193a2736072b54132a0b490ba40a94073b481b470a4738454a3b193b083a2739143b043a043904380435431403132a0) = box27785_10_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 25 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130a620a3b8b7a864b770b460b471a4a184a193a2736072b54132a0b490ba40a94073b481b470a4738454a3b193b083a2739143b043a043904380435431403132a0 box27785_10_gram34_run0_eq (box27785_10_gram34_run32_eq)

def box27785_10_gram34 : Tree 12 := .close 57 0x706276b1617571a475a3a1937532534132a0a940762052b661a573b470b460b475a354a352a3a193a273a0436072b2712130a620a3b8b7a864b770b460b471a4a184a193a2736072b54132a0b490ba40a94073b481b470a4738454a3b193b083a2739143b043a043904380435431403132a0
private theorem box27785_10_gram34_checked : box27785_10_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram34_run (by decide +kernel)

private def box27785_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram33_right.bind (run row27785Orientation.signs 2 0xb394b384))).map Grid.toRows)
private def box27785_10_gram35_run0 : Option (Grid 12) := box27785_10_gram35_run0Rows.map Grid.ofRows
private theorem box27785_10_gram35_run0_eq : (box27785_10_gram33_right.bind (run row27785Orientation.signs 2 0xb394b384)) = box27785_10_gram35_run0 := by decide +kernel

private theorem box27785_10_gram35_run : box27785_10_gram33_right.bind (run row27785Orientation.signs 2 0xb394b384) = box27785_10_gram35_run0 :=
  box27785_10_gram35_run0_eq

def box27785_10_gram35 : Tree 12 := .close 2 0xb394b384
private theorem box27785_10_gram35_checked : box27785_10_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram35_run (by decide +kernel)

def box27785_10_gram33 : Tree 12 := .split 13 0xa273327064b770a4a084a041a3b8b7a8a287ba84a7847384a184 3 4 (115826104856987) box27785_10_gram34 box27785_10_gram35
private theorem box27785_10_gram33_checked : box27785_10_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram33_run box27785_10_gram33_left_eq box27785_10_gram33_right_eq box27785_10_gram34_checked box27785_10_gram35_checked

def box27785_10_gram31 : Tree 12 := .split 12 0xa193a3b8ba84b490b083ba73b38473849143904380434031 4 8 (-97930000292561) box27785_10_gram32 box27785_10_gram33
private theorem box27785_10_gram31_checked : box27785_10_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram31_run box27785_10_gram31_left_eq box27785_10_gram31_right_eq box27785_10_gram32_checked box27785_10_gram33_checked

def box27785_10_gram23 : Tree 12 := .split 3 0xb384b0836481 3 4 (106179984754186) box27785_10_gram24 box27785_10_gram31
theorem box27785_10_gram23_checked : box27785_10_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram23_run box27785_10_gram23_left_eq box27785_10_gram23_right_eq box27785_10_gram24_checked box27785_10_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
