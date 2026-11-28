module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07.Bounds

/-! # Gram checks for row 27516 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_7_gram21_run0 : Option (Grid 12) := box27516_7_gram21_run0Rows.map Grid.ofRows
private theorem box27516_7_gram21_run0_eq : (box27516_7_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_7_gram21_run0 := by decide +kernel

private theorem box27516_7_gram21_run : box27516_7_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_7_gram21_run0 :=
  box27516_7_gram21_run0_eq

private def box27516_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_run0 0 0 5 9 (-62621260234894) false).map Grid.toRows)
private def box27516_7_gram21_left : Option (Grid 12) := box27516_7_gram21_leftRows.map Grid.ofRows
private theorem box27516_7_gram21_left_eq : splitChild? row27516Orientation.signs box27516_7_gram21_run0 0 0 5 9 (-62621260234894) false = box27516_7_gram21_left := by decide +kernel

private def box27516_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_run0 0 0 5 9 (-62621260234894) true).map Grid.toRows)
private def box27516_7_gram21_right : Option (Grid 12) := box27516_7_gram21_rightRows.map Grid.ofRows
private theorem box27516_7_gram21_right_eq : splitChild? row27516Orientation.signs box27516_7_gram21_run0 0 0 5 9 (-62621260234894) true = box27516_7_gram21_right := by decide +kernel

private theorem box27516_7_gram22_run : box27516_7_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram21_left

private def box27516_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_left 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27516_7_gram22_left : Option (Grid 12) := box27516_7_gram22_leftRows.map Grid.ofRows
private theorem box27516_7_gram22_left_eq : splitChild? row27516Orientation.signs box27516_7_gram21_left 0 0 1 9 (89722844770605) false = box27516_7_gram22_left := by decide +kernel

private def box27516_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_left 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27516_7_gram22_right : Option (Grid 12) := box27516_7_gram22_rightRows.map Grid.ofRows
private theorem box27516_7_gram22_right_eq : splitChild? row27516Orientation.signs box27516_7_gram21_left 0 0 1 9 (89722844770605) true = box27516_7_gram22_right := by decide +kernel

private def box27516_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram22_left.bind (run row27516Orientation.signs 15 0x639460948741903140318193706265b97194609491848493769143919641))).map Grid.toRows)
private def box27516_7_gram23_run0 : Option (Grid 12) := box27516_7_gram23_run0Rows.map Grid.ofRows
private theorem box27516_7_gram23_run0_eq : (box27516_7_gram22_left.bind (run row27516Orientation.signs 15 0x639460948741903140318193706265b97194609491848493769143919641)) = box27516_7_gram23_run0 := by decide +kernel

private theorem box27516_7_gram23_run : box27516_7_gram22_left.bind (run row27516Orientation.signs 15 0x639460948741903140318193706265b97194609491848493769143919641) = box27516_7_gram23_run0 :=
  box27516_7_gram23_run0_eq

private def box27516_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram23_run0 0 0 5 9 (-83358589615951) false).map Grid.toRows)
private def box27516_7_gram23_left : Option (Grid 12) := box27516_7_gram23_leftRows.map Grid.ofRows
private theorem box27516_7_gram23_left_eq : splitChild? row27516Orientation.signs box27516_7_gram23_run0 0 0 5 9 (-83358589615951) false = box27516_7_gram23_left := by decide +kernel

private def box27516_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram23_run0 0 0 5 9 (-83358589615951) true).map Grid.toRows)
private def box27516_7_gram23_right : Option (Grid 12) := box27516_7_gram23_rightRows.map Grid.ofRows
private theorem box27516_7_gram23_right_eq : splitChild? row27516Orientation.signs box27516_7_gram23_run0 0 0 5 9 (-83358589615951) true = box27516_7_gram23_right := by decide +kernel

private def box27516_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_7_gram24_run0 : Option (Grid 12) := box27516_7_gram24_run0Rows.map Grid.ofRows
private theorem box27516_7_gram24_run0_eq : (box27516_7_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_7_gram24_run0 := by decide +kernel

private theorem box27516_7_gram24_run : box27516_7_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_7_gram24_run0 :=
  box27516_7_gram24_run0_eq

private def box27516_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram24_run0 0 0 1 9 (70737800467718) false).map Grid.toRows)
private def box27516_7_gram24_left : Option (Grid 12) := box27516_7_gram24_leftRows.map Grid.ofRows
private theorem box27516_7_gram24_left_eq : splitChild? row27516Orientation.signs box27516_7_gram24_run0 0 0 1 9 (70737800467718) false = box27516_7_gram24_left := by decide +kernel

private def box27516_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram24_run0 0 0 1 9 (70737800467718) true).map Grid.toRows)
private def box27516_7_gram24_right : Option (Grid 12) := box27516_7_gram24_rightRows.map Grid.ofRows
private theorem box27516_7_gram24_right_eq : splitChild? row27516Orientation.signs box27516_7_gram24_run0 0 0 1 9 (70737800467718) true = box27516_7_gram24_right := by decide +kernel

private def box27516_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram24_left.bind (run row27516Orientation.signs 23 0x976171909740762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190))).map Grid.toRows)
private def box27516_7_gram25_run0 : Option (Grid 12) := box27516_7_gram25_run0Rows.map Grid.ofRows
private theorem box27516_7_gram25_run0_eq : (box27516_7_gram24_left.bind (run row27516Orientation.signs 23 0x976171909740762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190)) = box27516_7_gram25_run0 := by decide +kernel

private theorem box27516_7_gram25_run : box27516_7_gram24_left.bind (run row27516Orientation.signs 23 0x976171909740762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190) = box27516_7_gram25_run0 :=
  box27516_7_gram25_run0_eq

def box27516_7_gram25 : Tree 12 := .close 23 0x976171909740762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190
private theorem box27516_7_gram25_checked : box27516_7_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram25_run (by decide +kernel)

private def box27516_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram24_right.bind (run row27516Orientation.signs 24 0x408787a57062769187417590719075a87062769185918491809150918741503171906094859381937062539196419031))).map Grid.toRows)
private def box27516_7_gram26_run0 : Option (Grid 12) := box27516_7_gram26_run0Rows.map Grid.ofRows
private theorem box27516_7_gram26_run0_eq : (box27516_7_gram24_right.bind (run row27516Orientation.signs 24 0x408787a57062769187417590719075a87062769185918491809150918741503171906094859381937062539196419031)) = box27516_7_gram26_run0 := by decide +kernel

private theorem box27516_7_gram26_run : box27516_7_gram24_right.bind (run row27516Orientation.signs 24 0x408787a57062769187417590719075a87062769185918491809150918741503171906094859381937062539196419031) = box27516_7_gram26_run0 :=
  box27516_7_gram26_run0_eq

def box27516_7_gram26 : Tree 12 := .close 24 0x408787a57062769187417590719075a87062769185918491809150918741503171906094859381937062539196419031
private theorem box27516_7_gram26_checked : box27516_7_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram26_run (by decide +kernel)

def box27516_7_gram24 : Tree 12 := .split 1 0x8593 1 9 (70737800467718) box27516_7_gram25 box27516_7_gram26
private theorem box27516_7_gram24_checked : box27516_7_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram24_run box27516_7_gram24_left_eq box27516_7_gram24_right_eq box27516_7_gram25_checked box27516_7_gram26_checked

private def box27516_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_7_gram27_run0 : Option (Grid 12) := box27516_7_gram27_run0Rows.map Grid.ofRows
private theorem box27516_7_gram27_run0_eq : (box27516_7_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_7_gram27_run0 := by decide +kernel

private theorem box27516_7_gram27_run : box27516_7_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_7_gram27_run0 :=
  box27516_7_gram27_run0_eq

private def box27516_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram27_run0 0 0 1 9 (70737800467718) false).map Grid.toRows)
private def box27516_7_gram27_left : Option (Grid 12) := box27516_7_gram27_leftRows.map Grid.ofRows
private theorem box27516_7_gram27_left_eq : splitChild? row27516Orientation.signs box27516_7_gram27_run0 0 0 1 9 (70737800467718) false = box27516_7_gram27_left := by decide +kernel

private def box27516_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram27_run0 0 0 1 9 (70737800467718) true).map Grid.toRows)
private def box27516_7_gram27_right : Option (Grid 12) := box27516_7_gram27_rightRows.map Grid.ofRows
private theorem box27516_7_gram27_right_eq : splitChild? row27516Orientation.signs box27516_7_gram27_run0 0 0 1 9 (70737800467718) true = box27516_7_gram27_right := by decide +kernel

private def box27516_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram27_left.bind (run row27516Orientation.signs 15 0x619596846184865465b38493549386918591659154916391539143919641))).map Grid.toRows)
private def box27516_7_gram28_run0 : Option (Grid 12) := box27516_7_gram28_run0Rows.map Grid.ofRows
private theorem box27516_7_gram28_run0_eq : (box27516_7_gram27_left.bind (run row27516Orientation.signs 15 0x619596846184865465b38493549386918591659154916391539143919641)) = box27516_7_gram28_run0 := by decide +kernel

private theorem box27516_7_gram28_run : box27516_7_gram27_left.bind (run row27516Orientation.signs 15 0x619596846184865465b38493549386918591659154916391539143919641) = box27516_7_gram28_run0 :=
  box27516_7_gram28_run0_eq

def box27516_7_gram28 : Tree 12 := .close 15 0x619596846184865465b38493549386918591659154916391539143919641
private theorem box27516_7_gram28_checked : box27516_7_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram28_run (by decide +kernel)

private def box27516_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram27_right.bind (run row27516Orientation.signs 15 0x87a58741854175905490719075a885938193706276915491539150919031))).map Grid.toRows)
private def box27516_7_gram29_run0 : Option (Grid 12) := box27516_7_gram29_run0Rows.map Grid.ofRows
private theorem box27516_7_gram29_run0_eq : (box27516_7_gram27_right.bind (run row27516Orientation.signs 15 0x87a58741854175905490719075a885938193706276915491539150919031)) = box27516_7_gram29_run0 := by decide +kernel

private theorem box27516_7_gram29_run : box27516_7_gram27_right.bind (run row27516Orientation.signs 15 0x87a58741854175905490719075a885938193706276915491539150919031) = box27516_7_gram29_run0 :=
  box27516_7_gram29_run0_eq

def box27516_7_gram29 : Tree 12 := .close 15 0x87a58741854175905490719075a885938193706276915491539150919031
private theorem box27516_7_gram29_checked : box27516_7_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram29_run (by decide +kernel)

def box27516_7_gram27 : Tree 12 := .split 3 0x86b9b8958593 1 9 (70737800467718) box27516_7_gram28 box27516_7_gram29
private theorem box27516_7_gram27_checked : box27516_7_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram27_run box27516_7_gram27_left_eq box27516_7_gram27_right_eq box27516_7_gram28_checked box27516_7_gram29_checked

def box27516_7_gram23 : Tree 12 := .split 15 0x639460948741903140318193706265b97194609491848493769143919641 5 9 (-83358589615951) box27516_7_gram24 box27516_7_gram27
private theorem box27516_7_gram23_checked : box27516_7_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram23_run box27516_7_gram23_left_eq box27516_7_gram23_right_eq box27516_7_gram24_checked box27516_7_gram27_checked

private theorem box27516_7_gram30_run : box27516_7_gram22_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram22_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram22_right

private def box27516_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram22_right 0 0 5 9 (-83358589615951) false).map Grid.toRows)
private def box27516_7_gram30_left : Option (Grid 12) := box27516_7_gram30_leftRows.map Grid.ofRows
private theorem box27516_7_gram30_left_eq : splitChild? row27516Orientation.signs box27516_7_gram22_right 0 0 5 9 (-83358589615951) false = box27516_7_gram30_left := by decide +kernel

private def box27516_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram22_right 0 0 5 9 (-83358589615951) true).map Grid.toRows)
private def box27516_7_gram30_right : Option (Grid 12) := box27516_7_gram30_rightRows.map Grid.ofRows
private theorem box27516_7_gram30_right_eq : splitChild? row27516Orientation.signs box27516_7_gram22_right 0 0 5 9 (-83358589615951) true = box27516_7_gram30_right := by decide +kernel

private theorem box27516_7_gram31_run : box27516_7_gram30_left.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram30_left :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram30_left

private def box27516_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram30_left 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27516_7_gram31_left : Option (Grid 12) := box27516_7_gram31_leftRows.map Grid.ofRows
private theorem box27516_7_gram31_left_eq : splitChild? row27516Orientation.signs box27516_7_gram30_left 0 0 1 9 (109226265707833) false = box27516_7_gram31_left := by decide +kernel

private def box27516_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram30_left 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27516_7_gram31_right : Option (Grid 12) := box27516_7_gram31_rightRows.map Grid.ofRows
private theorem box27516_7_gram31_right_eq : splitChild? row27516Orientation.signs box27516_7_gram30_left 0 0 1 9 (109226265707833) true = box27516_7_gram31_right := by decide +kernel

private def box27516_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram31_left.bind (run row27516Orientation.signs 15 0x706276918790719070627691609480914031216071948193439196419031))).map Grid.toRows)
private def box27516_7_gram32_run0 : Option (Grid 12) := box27516_7_gram32_run0Rows.map Grid.ofRows
private theorem box27516_7_gram32_run0_eq : (box27516_7_gram31_left.bind (run row27516Orientation.signs 15 0x706276918790719070627691609480914031216071948193439196419031)) = box27516_7_gram32_run0 := by decide +kernel

private theorem box27516_7_gram32_run : box27516_7_gram31_left.bind (run row27516Orientation.signs 15 0x706276918790719070627691609480914031216071948193439196419031) = box27516_7_gram32_run0 :=
  box27516_7_gram32_run0_eq

private def box27516_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram32_run0 0 0 5 9 (-93727254306480) false).map Grid.toRows)
private def box27516_7_gram32_left : Option (Grid 12) := box27516_7_gram32_leftRows.map Grid.ofRows
private theorem box27516_7_gram32_left_eq : splitChild? row27516Orientation.signs box27516_7_gram32_run0 0 0 5 9 (-93727254306480) false = box27516_7_gram32_left := by decide +kernel

private def box27516_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram32_run0 0 0 5 9 (-93727254306480) true).map Grid.toRows)
private def box27516_7_gram32_right : Option (Grid 12) := box27516_7_gram32_rightRows.map Grid.ofRows
private theorem box27516_7_gram32_right_eq : splitChild? row27516Orientation.signs box27516_7_gram32_run0 0 0 5 9 (-93727254306480) true = box27516_7_gram32_right := by decide +kernel

private def box27516_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram32_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_7_gram33_run0 : Option (Grid 12) := box27516_7_gram33_run0Rows.map Grid.ofRows
private theorem box27516_7_gram33_run0_eq : (box27516_7_gram32_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_7_gram33_run0 := by decide +kernel

private theorem box27516_7_gram33_run : box27516_7_gram32_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_7_gram33_run0 :=
  box27516_7_gram33_run0_eq

private def box27516_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram33_run0 0 0 1 9 (99474555239219) false).map Grid.toRows)
private def box27516_7_gram33_left : Option (Grid 12) := box27516_7_gram33_leftRows.map Grid.ofRows
private theorem box27516_7_gram33_left_eq : splitChild? row27516Orientation.signs box27516_7_gram33_run0 0 0 1 9 (99474555239219) false = box27516_7_gram33_left := by decide +kernel

private def box27516_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram33_run0 0 0 1 9 (99474555239219) true).map Grid.toRows)
private def box27516_7_gram33_right : Option (Grid 12) := box27516_7_gram33_rightRows.map Grid.ofRows
private theorem box27516_7_gram33_right_eq : splitChild? row27516Orientation.signs box27516_7_gram33_run0 0 0 1 9 (99474555239219) true = box27516_7_gram33_right := by decide +kernel

private def box27516_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram33_left.bind (run row27516Orientation.signs 32 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a3986094a054a9837062769185918491a3818741964173414031a4907190a9706120a095609484938193a08370627691849154914391809150914091964190317190))).map Grid.toRows)
private def box27516_7_gram34_run0 : Option (Grid 12) := box27516_7_gram34_run0Rows.map Grid.ofRows
private theorem box27516_7_gram34_run0_eq : (box27516_7_gram33_left.bind (run row27516Orientation.signs 32 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a3986094a054a9837062769185918491a3818741964173414031a4907190a9706120a095609484938193a08370627691849154914391809150914091964190317190)) = box27516_7_gram34_run0 := by decide +kernel

private def box27516_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram34_run0.bind (run row27516Orientation.signs 32 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a398))).map Grid.toRows)
private def box27516_7_gram34_run32 : Option (Grid 12) := box27516_7_gram34_run32Rows.map Grid.ofRows
private theorem box27516_7_gram34_run32_eq : (box27516_7_gram34_run0.bind (run row27516Orientation.signs 32 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a398)) = box27516_7_gram34_run32 := by decide +kernel

private def box27516_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram34_run32.bind (run row27516Orientation.signs 1 0x6541))).map Grid.toRows)
private def box27516_7_gram34_run64 : Option (Grid 12) := box27516_7_gram34_run64Rows.map Grid.ofRows
private theorem box27516_7_gram34_run64_eq : (box27516_7_gram34_run32.bind (run row27516Orientation.signs 1 0x6541)) = box27516_7_gram34_run64 := by decide +kernel

private theorem box27516_7_gram34_run : box27516_7_gram33_left.bind (run row27516Orientation.signs 65 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a3986094a054a9837062769185918491a3818741964173414031a4907190a9706120a095609484938193a08370627691849154914391809150914091964190317190) = box27516_7_gram34_run64 :=
  run_from_eq row27516Orientation.signs 32 33 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a3986094a054a9837062769185918491a3818741964173414031a4907190a9706120a095609484938193a08370627691849154914391809150914091964190317190 box27516_7_gram34_run0_eq (run_from_eq row27516Orientation.signs 32 1 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a398 box27516_7_gram34_run32_eq (box27516_7_gram34_run64_eq))

def box27516_7_gram34 : Tree 12 := .close 65 0x65415470612065b975a885a787a5609475a37062769187419641759071909740612073a8a39885a76094a983706276918741964175907190a9709740612075a8a3986094a054a9837062769185918491a3818741964173414031a4907190a9706120a095609484938193a08370627691849154914391809150914091964190317190
private theorem box27516_7_gram34_checked : box27516_7_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram34_run (by decide +kernel)

private def box27516_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram33_right.bind (run row27516Orientation.signs 32 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641719021808270974082306120321060947062769184918091b4814031879071902160b21086b9b895b195b095639460948193b09396b143918091509140919031))).map Grid.toRows)
private def box27516_7_gram35_run0 : Option (Grid 12) := box27516_7_gram35_run0Rows.map Grid.ofRows
private theorem box27516_7_gram35_run0_eq : (box27516_7_gram33_right.bind (run row27516Orientation.signs 32 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641719021808270974082306120321060947062769184918091b4814031879071902160b21086b9b895b195b095639460948193b09396b143918091509140919031)) = box27516_7_gram35_run0 := by decide +kernel

private def box27516_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram35_run0.bind (run row27516Orientation.signs 32 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641))).map Grid.toRows)
private def box27516_7_gram35_run32 : Option (Grid 12) := box27516_7_gram35_run32Rows.map Grid.ofRows
private theorem box27516_7_gram35_run32_eq : (box27516_7_gram35_run0.bind (run row27516Orientation.signs 32 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641)) = box27516_7_gram35_run32 := by decide +kernel

private def box27516_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram35_run32.bind (run row27516Orientation.signs 15 0xb062b0616031632160212190328082606120b210b09792b6b79563946094))).map Grid.toRows)
private def box27516_7_gram35_run64 : Option (Grid 12) := box27516_7_gram35_run64Rows.map Grid.ofRows
private theorem box27516_7_gram35_run64_eq : (box27516_7_gram35_run32.bind (run row27516Orientation.signs 15 0xb062b0616031632160212190328082606120b210b09792b6b79563946094)) = box27516_7_gram35_run64 := by decide +kernel

private theorem box27516_7_gram35_run : box27516_7_gram33_right.bind (run row27516Orientation.signs 79 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641719021808270974082306120321060947062769184918091b4814031879071902160b21086b9b895b195b095639460948193b09396b143918091509140919031) = box27516_7_gram35_run64 :=
  run_from_eq row27516Orientation.signs 32 47 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641719021808270974082306120321060947062769184918091b4814031879071902160b21086b9b895b195b095639460948193b09396b143918091509140919031 box27516_7_gram35_run0_eq (run_from_eq row27516Orientation.signs 32 15 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641 box27516_7_gram35_run32_eq (box27516_7_gram35_run64_eq))

def box27516_7_gram35 : Tree 12 := .close 79 0xb062b0616031632160212190328082606120b210b09792b6b79563946094b763b75396726372b762706276919281b26182617341923160217590719021808270b740974087409230823086206120321075a8609470628691769187419641719021808270974082306120321060947062769184918091b4814031879071902160b21086b9b895b195b095639460948193b09396b143918091509140919031
private theorem box27516_7_gram35_checked : box27516_7_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram35_run (by decide +kernel)

def box27516_7_gram33 : Tree 12 := .split 1 0x8593 1 9 (99474555239219) box27516_7_gram34 box27516_7_gram35
private theorem box27516_7_gram33_checked : box27516_7_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram33_run box27516_7_gram33_left_eq box27516_7_gram33_right_eq box27516_7_gram34_checked box27516_7_gram35_checked

private def box27516_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram32_right.bind (run row27516Orientation.signs 4 0x86b965b9b8958593))).map Grid.toRows)
private def box27516_7_gram36_run0 : Option (Grid 12) := box27516_7_gram36_run0Rows.map Grid.ofRows
private theorem box27516_7_gram36_run0_eq : (box27516_7_gram32_right.bind (run row27516Orientation.signs 4 0x86b965b9b8958593)) = box27516_7_gram36_run0 := by decide +kernel

private theorem box27516_7_gram36_run : box27516_7_gram32_right.bind (run row27516Orientation.signs 4 0x86b965b9b8958593) = box27516_7_gram36_run0 :=
  box27516_7_gram36_run0_eq

private def box27516_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram36_run0 0 0 1 9 (99474555239219) false).map Grid.toRows)
private def box27516_7_gram36_left : Option (Grid 12) := box27516_7_gram36_leftRows.map Grid.ofRows
private theorem box27516_7_gram36_left_eq : splitChild? row27516Orientation.signs box27516_7_gram36_run0 0 0 1 9 (99474555239219) false = box27516_7_gram36_left := by decide +kernel

private def box27516_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram36_run0 0 0 1 9 (99474555239219) true).map Grid.toRows)
private def box27516_7_gram36_right : Option (Grid 12) := box27516_7_gram36_rightRows.map Grid.ofRows
private theorem box27516_7_gram36_right_eq : splitChild? row27516Orientation.signs box27516_7_gram36_run0 0 0 1 9 (99474555239219) true = box27516_7_gram36_right := by decide +kernel

private def box27516_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram36_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a9858593a083859153915091))).map Grid.toRows)
private def box27516_7_gram37_run0 : Option (Grid 12) := box27516_7_gram37_run0Rows.map Grid.ofRows
private theorem box27516_7_gram37_run0_eq : (box27516_7_gram36_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a9858593a083859153915091)) = box27516_7_gram37_run0 := by decide +kernel

private theorem box27516_7_gram37_run : box27516_7_gram36_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a9858593a083859153915091) = box27516_7_gram37_run0 :=
  box27516_7_gram37_run0_eq

def box27516_7_gram37 : Tree 12 := .close 9 0x80a7a097a095a9858593a083859153915091
private theorem box27516_7_gram37_checked : box27516_7_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram37_run (by decide +kernel)

private def box27516_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram36_right.bind (run row27516Orientation.signs 32 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741964160217190218082709740874092308230612032106094706276918591849180918741403171902160b195609484938193706296b176914391409190317190))).map Grid.toRows)
private def box27516_7_gram38_run0 : Option (Grid 12) := box27516_7_gram38_run0Rows.map Grid.ofRows
private theorem box27516_7_gram38_run0_eq : (box27516_7_gram36_right.bind (run row27516Orientation.signs 32 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741964160217190218082709740874092308230612032106094706276918591849180918741403171902160b195609484938193706296b176914391409190317190)) = box27516_7_gram38_run0 := by decide +kernel

private def box27516_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram38_run0.bind (run row27516Orientation.signs 32 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741))).map Grid.toRows)
private def box27516_7_gram38_run32 : Option (Grid 12) := box27516_7_gram38_run32Rows.map Grid.ofRows
private theorem box27516_7_gram38_run32_eq : (box27516_7_gram38_run0.bind (run row27516Orientation.signs 32 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741)) = box27516_7_gram38_run32 := by decide +kernel

private def box27516_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram38_run32.bind (run row27516Orientation.signs 5 0x95b2b261926152619231))).map Grid.toRows)
private def box27516_7_gram38_run64 : Option (Grid 12) := box27516_7_gram38_run64Rows.map Grid.ofRows
private theorem box27516_7_gram38_run64_eq : (box27516_7_gram38_run32.bind (run row27516Orientation.signs 5 0x95b2b261926152619231)) = box27516_7_gram38_run64 := by decide +kernel

private theorem box27516_7_gram38_run : box27516_7_gram36_right.bind (run row27516Orientation.signs 69 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741964160217190218082709740874092308230612032106094706276918591849180918741403171902160b195609484938193706296b176914391409190317190) = box27516_7_gram38_run64 :=
  run_from_eq row27516Orientation.signs 32 37 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741964160217190218082709740874092308230612032106094706276918591849180918741403171902160b195609484938193706296b176914391409190317190 box27516_7_gram38_run0_eq (run_from_eq row27516Orientation.signs 32 5 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741 box27516_7_gram38_run32_eq (box27516_7_gram38_run64_eq))

def box27516_7_gram38 : Tree 12 := .close 69 0x95b2b26192615261923121606120521032105097609465b396726372706276919281826173419231602171902180827097408740823086206120321075a8639460947062869176918741964160217190218082709740874092308230612032106094706276918591849180918741403171902160b195609484938193706296b176914391409190317190
private theorem box27516_7_gram38_checked : box27516_7_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram38_run (by decide +kernel)

def box27516_7_gram36 : Tree 12 := .split 4 0x86b965b9b8958593 1 9 (99474555239219) box27516_7_gram37 box27516_7_gram38
private theorem box27516_7_gram36_checked : box27516_7_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram36_run box27516_7_gram36_left_eq box27516_7_gram36_right_eq box27516_7_gram37_checked box27516_7_gram38_checked

def box27516_7_gram32 : Tree 12 := .split 15 0x706276918790719070627691609480914031216071948193439196419031 5 9 (-93727254306480) box27516_7_gram33 box27516_7_gram36
private theorem box27516_7_gram32_checked : box27516_7_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram32_run box27516_7_gram32_left_eq box27516_7_gram32_right_eq box27516_7_gram33_checked box27516_7_gram36_checked

private def box27516_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram31_right.bind (run row27516Orientation.signs 17 0x602182702160874070627640612060948091403184938193b09396b1439150919031))).map Grid.toRows)
private def box27516_7_gram39_run0 : Option (Grid 12) := box27516_7_gram39_run0Rows.map Grid.ofRows
private theorem box27516_7_gram39_run0_eq : (box27516_7_gram31_right.bind (run row27516Orientation.signs 17 0x602182702160874070627640612060948091403184938193b09396b1439150919031)) = box27516_7_gram39_run0 := by decide +kernel

private theorem box27516_7_gram39_run : box27516_7_gram31_right.bind (run row27516Orientation.signs 17 0x602182702160874070627640612060948091403184938193b09396b1439150919031) = box27516_7_gram39_run0 :=
  box27516_7_gram39_run0_eq

private def box27516_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram39_run0 0 0 5 9 (-93727254306480) false).map Grid.toRows)
private def box27516_7_gram39_left : Option (Grid 12) := box27516_7_gram39_leftRows.map Grid.ofRows
private theorem box27516_7_gram39_left_eq : splitChild? row27516Orientation.signs box27516_7_gram39_run0 0 0 5 9 (-93727254306480) false = box27516_7_gram39_left := by decide +kernel

private def box27516_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram39_run0 0 0 5 9 (-93727254306480) true).map Grid.toRows)
private def box27516_7_gram39_right : Option (Grid 12) := box27516_7_gram39_rightRows.map Grid.ofRows
private theorem box27516_7_gram39_right_eq : splitChild? row27516Orientation.signs box27516_7_gram39_run0 0 0 5 9 (-93727254306480) true = box27516_7_gram39_right := by decide +kernel

private def box27516_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram39_left.bind (run row27516Orientation.signs 20 0x4321219032409230321092b642b621b6b481b261b210b895b195b095b094b4538591549150912160))).map Grid.toRows)
private def box27516_7_gram40_run0 : Option (Grid 12) := box27516_7_gram40_run0Rows.map Grid.ofRows
private theorem box27516_7_gram40_run0_eq : (box27516_7_gram39_left.bind (run row27516Orientation.signs 20 0x4321219032409230321092b642b621b6b481b261b210b895b195b095b094b4538591549150912160)) = box27516_7_gram40_run0 := by decide +kernel

private theorem box27516_7_gram40_run : box27516_7_gram39_left.bind (run row27516Orientation.signs 20 0x4321219032409230321092b642b621b6b481b261b210b895b195b095b094b4538591549150912160) = box27516_7_gram40_run0 :=
  box27516_7_gram40_run0_eq

def box27516_7_gram40 : Tree 12 := .close 20 0x4321219032409230321092b642b621b6b481b261b210b895b195b095b094b4538591549150912160
private theorem box27516_7_gram40_checked : box27516_7_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram40_run (by decide +kernel)

private def box27516_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram39_right.bind (run row27516Orientation.signs 10 0x82b1b210b095b261b0313210b895b19585932160))).map Grid.toRows)
private def box27516_7_gram41_run0 : Option (Grid 12) := box27516_7_gram41_run0Rows.map Grid.ofRows
private theorem box27516_7_gram41_run0_eq : (box27516_7_gram39_right.bind (run row27516Orientation.signs 10 0x82b1b210b095b261b0313210b895b19585932160)) = box27516_7_gram41_run0 := by decide +kernel

private theorem box27516_7_gram41_run : box27516_7_gram39_right.bind (run row27516Orientation.signs 10 0x82b1b210b095b261b0313210b895b19585932160) = box27516_7_gram41_run0 :=
  box27516_7_gram41_run0_eq

private def box27516_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram41_run0 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27516_7_gram41_left : Option (Grid 12) := box27516_7_gram41_leftRows.map Grid.ofRows
private theorem box27516_7_gram41_left_eq : splitChild? row27516Orientation.signs box27516_7_gram41_run0 0 0 1 9 (118977976176447) false = box27516_7_gram41_left := by decide +kernel

private def box27516_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram41_run0 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27516_7_gram41_right : Option (Grid 12) := box27516_7_gram41_rightRows.map Grid.ofRows
private theorem box27516_7_gram41_right_eq : splitChild? row27516Orientation.signs box27516_7_gram41_run0 0 0 1 9 (118977976176447) true = box27516_7_gram41_right := by decide +kernel

private def box27516_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram41_left.bind (run row27516Orientation.signs 9 0x612060949641403161206094439196419031))).map Grid.toRows)
private def box27516_7_gram42_run0 : Option (Grid 12) := box27516_7_gram42_run0Rows.map Grid.ofRows
private theorem box27516_7_gram42_run0_eq : (box27516_7_gram41_left.bind (run row27516Orientation.signs 9 0x612060949641403161206094439196419031)) = box27516_7_gram42_run0 := by decide +kernel

private theorem box27516_7_gram42_run : box27516_7_gram41_left.bind (run row27516Orientation.signs 9 0x612060949641403161206094439196419031) = box27516_7_gram42_run0 :=
  box27516_7_gram42_run0_eq

def box27516_7_gram42 : Tree 12 := .close 9 0x612060949641403161206094439196419031
private theorem box27516_7_gram42_checked : box27516_7_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram42_run (by decide +kernel)

private def box27516_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram41_right.bind (run row27516Orientation.signs 23 0xb26363b2635263b132b1b26152612180823061206310b210521065b9b395b195b095609496b15391809150919031))).map Grid.toRows)
private def box27516_7_gram43_run0 : Option (Grid 12) := box27516_7_gram43_run0Rows.map Grid.ofRows
private theorem box27516_7_gram43_run0_eq : (box27516_7_gram41_right.bind (run row27516Orientation.signs 23 0xb26363b2635263b132b1b26152612180823061206310b210521065b9b395b195b095609496b15391809150919031)) = box27516_7_gram43_run0 := by decide +kernel

private theorem box27516_7_gram43_run : box27516_7_gram41_right.bind (run row27516Orientation.signs 23 0xb26363b2635263b132b1b26152612180823061206310b210521065b9b395b195b095609496b15391809150919031) = box27516_7_gram43_run0 :=
  box27516_7_gram43_run0_eq

def box27516_7_gram43 : Tree 12 := .close 23 0xb26363b2635263b132b1b26152612180823061206310b210521065b9b395b195b095609496b15391809150919031
private theorem box27516_7_gram43_checked : box27516_7_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram43_run (by decide +kernel)

def box27516_7_gram41 : Tree 12 := .split 10 0x82b1b210b095b261b0313210b895b19585932160 1 9 (118977976176447) box27516_7_gram42 box27516_7_gram43
private theorem box27516_7_gram41_checked : box27516_7_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram41_run box27516_7_gram41_left_eq box27516_7_gram41_right_eq box27516_7_gram42_checked box27516_7_gram43_checked

def box27516_7_gram39 : Tree 12 := .split 17 0x602182702160874070627640612060948091403184938193b09396b1439150919031 5 9 (-93727254306480) box27516_7_gram40 box27516_7_gram41
private theorem box27516_7_gram39_checked : box27516_7_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram39_run box27516_7_gram39_left_eq box27516_7_gram39_right_eq box27516_7_gram40_checked box27516_7_gram41_checked

def box27516_7_gram31 : Tree 12 := .split 0 0x0 1 9 (109226265707833) box27516_7_gram32 box27516_7_gram39
private theorem box27516_7_gram31_checked : box27516_7_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram31_run box27516_7_gram31_left_eq box27516_7_gram31_right_eq box27516_7_gram32_checked box27516_7_gram39_checked

private theorem box27516_7_gram44_run : box27516_7_gram30_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram30_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram30_right

private def box27516_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram30_right 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27516_7_gram44_left : Option (Grid 12) := box27516_7_gram44_leftRows.map Grid.ofRows
private theorem box27516_7_gram44_left_eq : splitChild? row27516Orientation.signs box27516_7_gram30_right 0 0 1 9 (109226265707833) false = box27516_7_gram44_left := by decide +kernel

private def box27516_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram30_right 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27516_7_gram44_right : Option (Grid 12) := box27516_7_gram44_rightRows.map Grid.ofRows
private theorem box27516_7_gram44_right_eq : splitChild? row27516Orientation.signs box27516_7_gram30_right 0 0 1 9 (109226265707833) true = box27516_7_gram44_right := by decide +kernel

private def box27516_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram44_left.bind (run row27516Orientation.signs 32 0x9750974075a885a7509787a5859370628741854153417590764075a8609496548593706276918591849154918741854140315490719071946094819343917091509196419031))).map Grid.toRows)
private def box27516_7_gram45_run0 : Option (Grid 12) := box27516_7_gram45_run0Rows.map Grid.ofRows
private theorem box27516_7_gram45_run0_eq : (box27516_7_gram44_left.bind (run row27516Orientation.signs 32 0x9750974075a885a7509787a5859370628741854153417590764075a8609496548593706276918591849154918741854140315490719071946094819343917091509196419031)) = box27516_7_gram45_run0 := by decide +kernel

private def box27516_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram45_run0.bind (run row27516Orientation.signs 3 0x9750974075a8))).map Grid.toRows)
private def box27516_7_gram45_run32 : Option (Grid 12) := box27516_7_gram45_run32Rows.map Grid.ofRows
private theorem box27516_7_gram45_run32_eq : (box27516_7_gram45_run0.bind (run row27516Orientation.signs 3 0x9750974075a8)) = box27516_7_gram45_run32 := by decide +kernel

private theorem box27516_7_gram45_run : box27516_7_gram44_left.bind (run row27516Orientation.signs 35 0x9750974075a885a7509787a5859370628741854153417590764075a8609496548593706276918591849154918741854140315490719071946094819343917091509196419031) = box27516_7_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x9750974075a885a7509787a5859370628741854153417590764075a8609496548593706276918591849154918741854140315490719071946094819343917091509196419031 box27516_7_gram45_run0_eq (box27516_7_gram45_run32_eq)

def box27516_7_gram45 : Tree 12 := .close 35 0x9750974075a885a7509787a5859370628741854153417590764075a8609496548593706276918591849154918741854140315490719071946094819343917091509196419031
private theorem box27516_7_gram45_checked : box27516_7_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram45_run (by decide +kernel)

private def box27516_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram44_right.bind (run row27516Orientation.signs 7 0x609440317094819396b143919031))).map Grid.toRows)
private def box27516_7_gram46_run0 : Option (Grid 12) := box27516_7_gram46_run0Rows.map Grid.ofRows
private theorem box27516_7_gram46_run0_eq : (box27516_7_gram44_right.bind (run row27516Orientation.signs 7 0x609440317094819396b143919031)) = box27516_7_gram46_run0 := by decide +kernel

private theorem box27516_7_gram46_run : box27516_7_gram44_right.bind (run row27516Orientation.signs 7 0x609440317094819396b143919031) = box27516_7_gram46_run0 :=
  box27516_7_gram46_run0_eq

private def box27516_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_run0 0 0 5 9 (-72989924925423) false).map Grid.toRows)
private def box27516_7_gram46_left : Option (Grid 12) := box27516_7_gram46_leftRows.map Grid.ofRows
private theorem box27516_7_gram46_left_eq : splitChild? row27516Orientation.signs box27516_7_gram46_run0 0 0 5 9 (-72989924925423) false = box27516_7_gram46_left := by decide +kernel

private def box27516_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_run0 0 0 5 9 (-72989924925423) true).map Grid.toRows)
private def box27516_7_gram46_right : Option (Grid 12) := box27516_7_gram46_rightRows.map Grid.ofRows
private theorem box27516_7_gram46_right_eq : splitChild? row27516Orientation.signs box27516_7_gram46_run0 0 0 5 9 (-72989924925423) true = box27516_7_gram46_right := by decide +kernel

private theorem box27516_7_gram47_run : box27516_7_gram46_left.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram46_left :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram46_left

private def box27516_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_left 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27516_7_gram47_left : Option (Grid 12) := box27516_7_gram47_leftRows.map Grid.ofRows
private theorem box27516_7_gram47_left_eq : splitChild? row27516Orientation.signs box27516_7_gram46_left 0 0 1 9 (118977976176447) false = box27516_7_gram47_left := by decide +kernel

private def box27516_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_left 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27516_7_gram47_right : Option (Grid 12) := box27516_7_gram47_rightRows.map Grid.ofRows
private theorem box27516_7_gram47_right_eq : splitChild? row27516Orientation.signs box27516_7_gram46_left 0 0 1 9 (118977976176447) true = box27516_7_gram47_right := by decide +kernel

private def box27516_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram47_left.bind (run row27516Orientation.signs 29 0x70a880a7a095a98570627691859180915091874150317190a9709740a095a9856094859384938193a08370627691539143918091509190317190))).map Grid.toRows)
private def box27516_7_gram48_run0 : Option (Grid 12) := box27516_7_gram48_run0Rows.map Grid.ofRows
private theorem box27516_7_gram48_run0_eq : (box27516_7_gram47_left.bind (run row27516Orientation.signs 29 0x70a880a7a095a98570627691859180915091874150317190a9709740a095a9856094859384938193a08370627691539143918091509190317190)) = box27516_7_gram48_run0 := by decide +kernel

private theorem box27516_7_gram48_run : box27516_7_gram47_left.bind (run row27516Orientation.signs 29 0x70a880a7a095a98570627691859180915091874150317190a9709740a095a9856094859384938193a08370627691539143918091509190317190) = box27516_7_gram48_run0 :=
  box27516_7_gram48_run0_eq

def box27516_7_gram48 : Tree 12 := .close 29 0x70a880a7a095a98570627691859180915091874150317190a9709740a095a9856094859384938193a08370627691539143918091509190317190
private theorem box27516_7_gram48_checked : box27516_7_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram48_run (by decide +kernel)

private def box27516_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram47_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031))).map Grid.toRows)
private def box27516_7_gram49_run0 : Option (Grid 12) := box27516_7_gram49_run0Rows.map Grid.ofRows
private theorem box27516_7_gram49_run0_eq : (box27516_7_gram47_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031)) = box27516_7_gram49_run0 := by decide +kernel

private theorem box27516_7_gram49_run : box27516_7_gram47_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031) = box27516_7_gram49_run0 :=
  box27516_7_gram49_run0_eq

def box27516_7_gram49 : Tree 12 := .close 7 0x6120609496416120609496b19031
private theorem box27516_7_gram49_checked : box27516_7_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram49_run (by decide +kernel)

def box27516_7_gram47 : Tree 12 := .split 0 0x0 1 9 (118977976176447) box27516_7_gram48 box27516_7_gram49
private theorem box27516_7_gram47_checked : box27516_7_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram47_run box27516_7_gram47_left_eq box27516_7_gram47_right_eq box27516_7_gram48_checked box27516_7_gram49_checked

private theorem box27516_7_gram50_run : box27516_7_gram46_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram46_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram46_right

private def box27516_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_right 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27516_7_gram50_left : Option (Grid 12) := box27516_7_gram50_leftRows.map Grid.ofRows
private theorem box27516_7_gram50_left_eq : splitChild? row27516Orientation.signs box27516_7_gram46_right 0 0 1 9 (118977976176447) false = box27516_7_gram50_left := by decide +kernel

private def box27516_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram46_right 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27516_7_gram50_right : Option (Grid 12) := box27516_7_gram50_rightRows.map Grid.ofRows
private theorem box27516_7_gram50_right_eq : splitChild? row27516Orientation.signs box27516_7_gram46_right 0 0 1 9 (118977976176447) true = box27516_7_gram50_right := by decide +kernel

private def box27516_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram50_left.bind (run row27516Orientation.signs 13 0x80a7a097a095a9858593a0837062769153918091509187417190))).map Grid.toRows)
private def box27516_7_gram51_run0 : Option (Grid 12) := box27516_7_gram51_run0Rows.map Grid.ofRows
private theorem box27516_7_gram51_run0_eq : (box27516_7_gram50_left.bind (run row27516Orientation.signs 13 0x80a7a097a095a9858593a0837062769153918091509187417190)) = box27516_7_gram51_run0 := by decide +kernel

private theorem box27516_7_gram51_run : box27516_7_gram50_left.bind (run row27516Orientation.signs 13 0x80a7a097a095a9858593a0837062769153918091509187417190) = box27516_7_gram51_run0 :=
  box27516_7_gram51_run0_eq

def box27516_7_gram51 : Tree 12 := .close 13 0x80a7a097a095a9858593a0837062769153918091509187417190
private theorem box27516_7_gram51_checked : box27516_7_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram51_run (by decide +kernel)

private def box27516_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram50_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031))).map Grid.toRows)
private def box27516_7_gram52_run0 : Option (Grid 12) := box27516_7_gram52_run0Rows.map Grid.ofRows
private theorem box27516_7_gram52_run0_eq : (box27516_7_gram50_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031)) = box27516_7_gram52_run0 := by decide +kernel

private theorem box27516_7_gram52_run : box27516_7_gram50_right.bind (run row27516Orientation.signs 7 0x6120609496416120609496b19031) = box27516_7_gram52_run0 :=
  box27516_7_gram52_run0_eq

def box27516_7_gram52 : Tree 12 := .close 7 0x6120609496416120609496b19031
private theorem box27516_7_gram52_checked : box27516_7_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram52_run (by decide +kernel)

def box27516_7_gram50 : Tree 12 := .split 0 0x0 1 9 (118977976176447) box27516_7_gram51 box27516_7_gram52
private theorem box27516_7_gram50_checked : box27516_7_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram50_run box27516_7_gram50_left_eq box27516_7_gram50_right_eq box27516_7_gram51_checked box27516_7_gram52_checked

def box27516_7_gram46 : Tree 12 := .split 7 0x609440317094819396b143919031 5 9 (-72989924925423) box27516_7_gram47 box27516_7_gram50
private theorem box27516_7_gram46_checked : box27516_7_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram46_run box27516_7_gram46_left_eq box27516_7_gram46_right_eq box27516_7_gram47_checked box27516_7_gram50_checked

def box27516_7_gram44 : Tree 12 := .split 0 0x0 1 9 (109226265707833) box27516_7_gram45 box27516_7_gram46
private theorem box27516_7_gram44_checked : box27516_7_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram44_run box27516_7_gram44_left_eq box27516_7_gram44_right_eq box27516_7_gram45_checked box27516_7_gram46_checked

def box27516_7_gram30 : Tree 12 := .split 0 0x0 5 9 (-83358589615951) box27516_7_gram31 box27516_7_gram44
private theorem box27516_7_gram30_checked : box27516_7_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram30_run box27516_7_gram30_left_eq box27516_7_gram30_right_eq box27516_7_gram31_checked box27516_7_gram44_checked

def box27516_7_gram22 : Tree 12 := .split 0 0x0 1 9 (89722844770605) box27516_7_gram23 box27516_7_gram30
private theorem box27516_7_gram22_checked : box27516_7_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram22_run box27516_7_gram22_left_eq box27516_7_gram22_right_eq box27516_7_gram23_checked box27516_7_gram30_checked

private theorem box27516_7_gram53_run : box27516_7_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram21_right

private def box27516_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_right 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27516_7_gram53_left : Option (Grid 12) := box27516_7_gram53_leftRows.map Grid.ofRows
private theorem box27516_7_gram53_left_eq : splitChild? row27516Orientation.signs box27516_7_gram21_right 0 0 1 9 (89722844770605) false = box27516_7_gram53_left := by decide +kernel

private def box27516_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram21_right 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27516_7_gram53_right : Option (Grid 12) := box27516_7_gram53_rightRows.map Grid.ofRows
private theorem box27516_7_gram53_right_eq : splitChild? row27516Orientation.signs box27516_7_gram21_right 0 0 1 9 (89722844770605) true = box27516_7_gram53_right := by decide +kernel

private def box27516_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram53_left.bind (run row27516Orientation.signs 22 0x65306510531063b56395609465b3905365915061605140319650651063946094659143915091409196419031))).map Grid.toRows)
private def box27516_7_gram54_run0 : Option (Grid 12) := box27516_7_gram54_run0Rows.map Grid.ofRows
private theorem box27516_7_gram54_run0_eq : (box27516_7_gram53_left.bind (run row27516Orientation.signs 22 0x65306510531063b56395609465b3905365915061605140319650651063946094659143915091409196419031)) = box27516_7_gram54_run0 := by decide +kernel

private theorem box27516_7_gram54_run : box27516_7_gram53_left.bind (run row27516Orientation.signs 22 0x65306510531063b56395609465b3905365915061605140319650651063946094659143915091409196419031) = box27516_7_gram54_run0 :=
  box27516_7_gram54_run0_eq

def box27516_7_gram54 : Tree 12 := .close 22 0x65306510531063b56395609465b3905365915061605140319650651063946094659143915091409196419031
private theorem box27516_7_gram54_checked : box27516_7_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram54_run (by decide +kernel)

private def box27516_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram53_right.bind (run row27516Orientation.signs 5 0x87414031819343919031))).map Grid.toRows)
private def box27516_7_gram55_run0 : Option (Grid 12) := box27516_7_gram55_run0Rows.map Grid.ofRows
private theorem box27516_7_gram55_run0_eq : (box27516_7_gram53_right.bind (run row27516Orientation.signs 5 0x87414031819343919031)) = box27516_7_gram55_run0 := by decide +kernel

private theorem box27516_7_gram55_run : box27516_7_gram53_right.bind (run row27516Orientation.signs 5 0x87414031819343919031) = box27516_7_gram55_run0 :=
  box27516_7_gram55_run0_eq

private def box27516_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram55_run0 0 0 5 9 (-41883930853837) false).map Grid.toRows)
private def box27516_7_gram55_left : Option (Grid 12) := box27516_7_gram55_leftRows.map Grid.ofRows
private theorem box27516_7_gram55_left_eq : splitChild? row27516Orientation.signs box27516_7_gram55_run0 0 0 5 9 (-41883930853837) false = box27516_7_gram55_left := by decide +kernel

private def box27516_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram55_run0 0 0 5 9 (-41883930853837) true).map Grid.toRows)
private def box27516_7_gram55_right : Option (Grid 12) := box27516_7_gram55_rightRows.map Grid.ofRows
private theorem box27516_7_gram55_right_eq : splitChild? row27516Orientation.signs box27516_7_gram55_run0 0 0 5 9 (-41883930853837) true = box27516_7_gram55_right := by decide +kernel

private theorem box27516_7_gram56_run : box27516_7_gram55_left.bind (run row27516Orientation.signs 0 0x0) = box27516_7_gram55_left :=
  run_from_zero row27516Orientation.signs 0 box27516_7_gram55_left

private def box27516_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram55_left 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27516_7_gram56_left : Option (Grid 12) := box27516_7_gram56_leftRows.map Grid.ofRows
private theorem box27516_7_gram56_left_eq : splitChild? row27516Orientation.signs box27516_7_gram55_left 0 0 1 9 (109226265707833) false = box27516_7_gram56_left := by decide +kernel

private def box27516_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_7_gram55_left 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27516_7_gram56_right : Option (Grid 12) := box27516_7_gram56_rightRows.map Grid.ofRows
private theorem box27516_7_gram56_right_eq : splitChild? row27516Orientation.signs box27516_7_gram55_left 0 0 1 9 (109226265707833) true = box27516_7_gram56_right := by decide +kernel

private def box27516_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram56_left.bind (run row27516Orientation.signs 24 0x70a880a7a097a095a98585937062769180918741534154907190719460948193a0835491439180917091509196419031))).map Grid.toRows)
private def box27516_7_gram57_run0 : Option (Grid 12) := box27516_7_gram57_run0Rows.map Grid.ofRows
private theorem box27516_7_gram57_run0_eq : (box27516_7_gram56_left.bind (run row27516Orientation.signs 24 0x70a880a7a097a095a98585937062769180918741534154907190719460948193a0835491439180917091509196419031)) = box27516_7_gram57_run0 := by decide +kernel

private theorem box27516_7_gram57_run : box27516_7_gram56_left.bind (run row27516Orientation.signs 24 0x70a880a7a097a095a98585937062769180918741534154907190719460948193a0835491439180917091509196419031) = box27516_7_gram57_run0 :=
  box27516_7_gram57_run0_eq

def box27516_7_gram57 : Tree 12 := .close 24 0x70a880a7a097a095a98585937062769180918741534154907190719460948193a0835491439180917091509196419031
private theorem box27516_7_gram57_checked : box27516_7_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_7_gram57_run (by decide +kernel)

private def box27516_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram56_right.bind (run row27516Orientation.signs 29 0x9750974075a887a57062854187907590764075a86094965485937062549180918741534140315490764060948493819396b14391509140919031))).map Grid.toRows)
private def box27516_7_gram58_run0 : Option (Grid 12) := box27516_7_gram58_run0Rows.map Grid.ofRows
private theorem box27516_7_gram58_run0_eq : (box27516_7_gram56_right.bind (run row27516Orientation.signs 29 0x9750974075a887a57062854187907590764075a86094965485937062549180918741534140315490764060948493819396b14391509140919031)) = box27516_7_gram58_run0 := by decide +kernel

private theorem box27516_7_gram58_run : box27516_7_gram56_right.bind (run row27516Orientation.signs 29 0x9750974075a887a57062854187907590764075a86094965485937062549180918741534140315490764060948493819396b14391509140919031) = box27516_7_gram58_run0 :=
  box27516_7_gram58_run0_eq

def box27516_7_gram58 : Tree 12 := .close 29 0x9750974075a887a57062854187907590764075a86094965485937062549180918741534140315490764060948493819396b14391509140919031
private theorem box27516_7_gram58_checked : box27516_7_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram58_run (by decide +kernel)

def box27516_7_gram56 : Tree 12 := .split 0 0x0 1 9 (109226265707833) box27516_7_gram57 box27516_7_gram58
private theorem box27516_7_gram56_checked : box27516_7_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram56_run box27516_7_gram56_left_eq box27516_7_gram56_right_eq box27516_7_gram57_checked box27516_7_gram58_checked

private def box27516_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram55_right.bind (run row27516Orientation.signs 32 0x81979187718697a587a587957590713075a887a57395a9858593706253417590764060947062546196b46094618486b186919681764086b973a8b198b895b495a395a98560949654859386b154915341549085b953b9b895b19585935091))).map Grid.toRows)
private def box27516_7_gram59_run0 : Option (Grid 12) := box27516_7_gram59_run0Rows.map Grid.ofRows
private theorem box27516_7_gram59_run0_eq : (box27516_7_gram55_right.bind (run row27516Orientation.signs 32 0x81979187718697a587a587957590713075a887a57395a9858593706253417590764060947062546196b46094618486b186919681764086b973a8b198b895b495a395a98560949654859386b154915341549085b953b9b895b19585935091)) = box27516_7_gram59_run0 := by decide +kernel

private def box27516_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_7_gram59_run0.bind (run row27516Orientation.signs 15 0x81979187718697a587a587957590713075a887a57395a985859370625341))).map Grid.toRows)
private def box27516_7_gram59_run32 : Option (Grid 12) := box27516_7_gram59_run32Rows.map Grid.ofRows
private theorem box27516_7_gram59_run32_eq : (box27516_7_gram59_run0.bind (run row27516Orientation.signs 15 0x81979187718697a587a587957590713075a887a57395a985859370625341)) = box27516_7_gram59_run32 := by decide +kernel

private theorem box27516_7_gram59_run : box27516_7_gram55_right.bind (run row27516Orientation.signs 47 0x81979187718697a587a587957590713075a887a57395a9858593706253417590764060947062546196b46094618486b186919681764086b973a8b198b895b495a395a98560949654859386b154915341549085b953b9b895b19585935091) = box27516_7_gram59_run32 :=
  run_from_eq row27516Orientation.signs 32 15 0x81979187718697a587a587957590713075a887a57395a9858593706253417590764060947062546196b46094618486b186919681764086b973a8b198b895b495a395a98560949654859386b154915341549085b953b9b895b19585935091 box27516_7_gram59_run0_eq (box27516_7_gram59_run32_eq)

def box27516_7_gram59 : Tree 12 := .close 47 0x81979187718697a587a587957590713075a887a57395a9858593706253417590764060947062546196b46094618486b186919681764086b973a8b198b895b495a395a98560949654859386b154915341549085b953b9b895b19585935091
private theorem box27516_7_gram59_checked : box27516_7_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_7_gram59_run (by decide +kernel)

def box27516_7_gram55 : Tree 12 := .split 5 0x87414031819343919031 5 9 (-41883930853837) box27516_7_gram56 box27516_7_gram59
private theorem box27516_7_gram55_checked : box27516_7_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram55_run box27516_7_gram55_left_eq box27516_7_gram55_right_eq box27516_7_gram56_checked box27516_7_gram59_checked

def box27516_7_gram53 : Tree 12 := .split 0 0x0 1 9 (89722844770605) box27516_7_gram54 box27516_7_gram55
private theorem box27516_7_gram53_checked : box27516_7_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_7_gram53_run box27516_7_gram53_left_eq box27516_7_gram53_right_eq box27516_7_gram54_checked box27516_7_gram55_checked

def box27516_7_gram21 : Tree 12 := .split 1 0x7194 5 9 (-62621260234894) box27516_7_gram22 box27516_7_gram53
theorem box27516_7_gram21_checked : box27516_7_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_7_gram21_run box27516_7_gram21_left_eq box27516_7_gram21_right_eq box27516_7_gram22_checked box27516_7_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
