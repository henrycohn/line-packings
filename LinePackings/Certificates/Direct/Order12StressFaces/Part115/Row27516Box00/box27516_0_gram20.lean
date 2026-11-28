module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box00.Bounds

/-! # Gram checks for row 27516 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_0_gram20_run : box27516_0_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_0_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_0_gram0_right

private def box27516_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram0_right 0 0 1 9 (124298901499677) false).map Grid.toRows)
private def box27516_0_gram20_left : Option (Grid 12) := box27516_0_gram20_leftRows.map Grid.ofRows
private theorem box27516_0_gram20_left_eq : splitChild? row27516Orientation.signs box27516_0_gram0_right 0 0 1 9 (124298901499677) false = box27516_0_gram20_left := by decide +kernel

private def box27516_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram0_right 0 0 1 9 (124298901499677) true).map Grid.toRows)
private def box27516_0_gram20_right : Option (Grid 12) := box27516_0_gram20_rightRows.map Grid.ofRows
private theorem box27516_0_gram20_right_eq : splitChild? row27516Orientation.signs box27516_0_gram0_right 0 0 1 9 (124298901499677) true = box27516_0_gram20_right := by decide +kernel

private def box27516_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_0_gram21_run0 : Option (Grid 12) := box27516_0_gram21_run0Rows.map Grid.ofRows
private theorem box27516_0_gram21_run0_eq : (box27516_0_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_0_gram21_run0 := by decide +kernel

private theorem box27516_0_gram21_run : box27516_0_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_0_gram21_run0 :=
  box27516_0_gram21_run0_eq

private def box27516_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram21_run0 0 0 5 9 (-58253375634566) false).map Grid.toRows)
private def box27516_0_gram21_left : Option (Grid 12) := box27516_0_gram21_leftRows.map Grid.ofRows
private theorem box27516_0_gram21_left_eq : splitChild? row27516Orientation.signs box27516_0_gram21_run0 0 0 5 9 (-58253375634566) false = box27516_0_gram21_left := by decide +kernel

private def box27516_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram21_run0 0 0 5 9 (-58253375634566) true).map Grid.toRows)
private def box27516_0_gram21_right : Option (Grid 12) := box27516_0_gram21_rightRows.map Grid.ofRows
private theorem box27516_0_gram21_right_eq : splitChild? row27516Orientation.signs box27516_0_gram21_run0 0 0 5 9 (-58253375634566) true = box27516_0_gram21_right := by decide +kernel

private def box27516_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram21_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_0_gram22_run0 : Option (Grid 12) := box27516_0_gram22_run0Rows.map Grid.ofRows
private theorem box27516_0_gram22_run0_eq : (box27516_0_gram21_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_0_gram22_run0 := by decide +kernel

private theorem box27516_0_gram22_run : box27516_0_gram21_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_0_gram22_run0 :=
  box27516_0_gram22_run0_eq

private def box27516_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram22_run0 0 0 1 9 (84369692726793) false).map Grid.toRows)
private def box27516_0_gram22_left : Option (Grid 12) := box27516_0_gram22_leftRows.map Grid.ofRows
private theorem box27516_0_gram22_left_eq : splitChild? row27516Orientation.signs box27516_0_gram22_run0 0 0 1 9 (84369692726793) false = box27516_0_gram22_left := by decide +kernel

private def box27516_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram22_run0 0 0 1 9 (84369692726793) true).map Grid.toRows)
private def box27516_0_gram22_right : Option (Grid 12) := box27516_0_gram22_rightRows.map Grid.ofRows
private theorem box27516_0_gram22_right_eq : splitChild? row27516Orientation.signs box27516_0_gram22_run0 0 0 1 9 (84369692726793) true = box27516_0_gram22_right := by decide +kernel

private def box27516_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram22_left.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b381937062769184914391964190314031719061206394609491848193706276918491439196419031403171909740612060949184819370627691849143919641612060949641612060949641903140319184849381934391))).map Grid.toRows)
private def box27516_0_gram23_run0 : Option (Grid 12) := box27516_0_gram23_run0Rows.map Grid.ofRows
private theorem box27516_0_gram23_run0_eq : (box27516_0_gram22_left.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b381937062769184914391964190314031719061206394609491848193706276918491439196419031403171909740612060949184819370627691849143919641612060949641612060949641903140319184849381934391)) = box27516_0_gram23_run0 := by decide +kernel

private def box27516_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_run0.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b3819370627691849143919641903140317190612063946094))).map Grid.toRows)
private def box27516_0_gram23_run32 : Option (Grid 12) := box27516_0_gram23_run32Rows.map Grid.ofRows
private theorem box27516_0_gram23_run32_eq : (box27516_0_gram23_run0.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b3819370627691849143919641903140317190612063946094)) = box27516_0_gram23_run32 := by decide +kernel

private def box27516_0_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_run32.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a8))).map Grid.toRows)
private def box27516_0_gram23_run64 : Option (Grid 12) := box27516_0_gram23_run64Rows.map Grid.ofRows
private theorem box27516_0_gram23_run64_eq : (box27516_0_gram23_run32.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a8)) = box27516_0_gram23_run64 := by decide +kernel

private def box27516_0_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_run64.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a8))).map Grid.toRows)
private def box27516_0_gram23_run96 : Option (Grid 12) := box27516_0_gram23_run96Rows.map Grid.ofRows
private theorem box27516_0_gram23_run96_eq : (box27516_0_gram23_run64.bind (run row27516Orientation.signs 32 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a8)) = box27516_0_gram23_run96 := by decide +kernel

private def box27516_0_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_run96.bind (run row27516Orientation.signs 22 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a75097))).map Grid.toRows)
private def box27516_0_gram23_run128 : Option (Grid 12) := box27516_0_gram23_run128Rows.map Grid.ofRows
private theorem box27516_0_gram23_run128_eq : (box27516_0_gram23_run96.bind (run row27516Orientation.signs 22 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a75097)) = box27516_0_gram23_run128 := by decide +kernel

private theorem box27516_0_gram23_run : box27516_0_gram22_left.bind (run row27516Orientation.signs 150 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b381937062769184914391964190314031719061206394609491848193706276918491439196419031403171909740612060949184819370627691849143919641612060949641612060949641903140319184849381934391) = box27516_0_gram23_run128 :=
  run_from_eq row27516Orientation.signs 32 118 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b381937062769184914391964190314031719061206394609491848193706276918491439196419031403171909740612060949184819370627691849143919641612060949641612060949641903140319184849381934391 box27516_0_gram23_run0_eq (run_from_eq row27516Orientation.signs 32 86 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b3819370627691849143919641903140317190612063946094 box27516_0_gram23_run32_eq (run_from_eq row27516Orientation.signs 32 54 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a8 box27516_0_gram23_run64_eq (run_from_eq row27516Orientation.signs 32 22 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a8 box27516_0_gram23_run96_eq (box27516_0_gram23_run128_eq))))

private def box27516_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram23_run128 0 0 5 9 (-80575124414894) false).map Grid.toRows)
private def box27516_0_gram23_left : Option (Grid 12) := box27516_0_gram23_leftRows.map Grid.ofRows
private theorem box27516_0_gram23_left_eq : splitChild? row27516Orientation.signs box27516_0_gram23_run128 0 0 5 9 (-80575124414894) false = box27516_0_gram23_left := by decide +kernel

private def box27516_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram23_run128 0 0 5 9 (-80575124414894) true).map Grid.toRows)
private def box27516_0_gram23_right : Option (Grid 12) := box27516_0_gram23_rightRows.map Grid.ofRows
private theorem box27516_0_gram23_right_eq : splitChild? row27516Orientation.signs box27516_0_gram23_run128 0 0 5 9 (-80575124414894) true = box27516_0_gram23_right := by decide +kernel

private def box27516_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_left.bind (run row27516Orientation.signs 17 0x87a575b38793b763b753765373526352859175915261974071302130612052103210))).map Grid.toRows)
private def box27516_0_gram24_run0 : Option (Grid 12) := box27516_0_gram24_run0Rows.map Grid.ofRows
private theorem box27516_0_gram24_run0_eq : (box27516_0_gram23_left.bind (run row27516Orientation.signs 17 0x87a575b38793b763b753765373526352859175915261974071302130612052103210)) = box27516_0_gram24_run0 := by decide +kernel

private theorem box27516_0_gram24_run : box27516_0_gram23_left.bind (run row27516Orientation.signs 17 0x87a575b38793b763b753765373526352859175915261974071302130612052103210) = box27516_0_gram24_run0 :=
  box27516_0_gram24_run0_eq

def box27516_0_gram24 : Tree 12 := .close 17 0x87a575b38793b763b753765373526352859175915261974071302130612052103210
private theorem box27516_0_gram24_checked : box27516_0_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram24_run (by decide +kernel)

private def box27516_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram23_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_0_gram25_run0 : Option (Grid 12) := box27516_0_gram25_run0Rows.map Grid.ofRows
private theorem box27516_0_gram25_run0_eq : (box27516_0_gram23_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_0_gram25_run0 := by decide +kernel

private theorem box27516_0_gram25_run : box27516_0_gram23_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_0_gram25_run0 :=
  box27516_0_gram25_run0_eq

def box27516_0_gram25 : Tree 12 := .close 1 0x9051
private theorem box27516_0_gram25_checked : box27516_0_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram25_run (by decide +kernel)

def box27516_0_gram23 : Tree 12 := .split 150 0x75a885a7509787a573953265609465b37593907370628741734160217190974021305210321075a885a7509787a573953265639465b37593765370625261965187417341719021709740521075a885a750977395639465b37593b763765370629651874173417190974075a885a77395639465b3759376537062769184919651874173417190974075a873956394609465b375938193706276914391965187417341903171909740612075a863946094918465b381937062769184919651874196419031403171909740612063946094918465b381937062769184914391964190314031719061206394609491848193706276918491439196419031403171909740612060949184819370627691849143919641612060949641612060949641903140319184849381934391 5 9 (-80575124414894) box27516_0_gram24 box27516_0_gram25
private theorem box27516_0_gram23_checked : box27516_0_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram23_run box27516_0_gram23_left_eq box27516_0_gram23_right_eq box27516_0_gram24_checked box27516_0_gram25_checked

private def box27516_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram22_right.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_0_gram26_run0 : Option (Grid 12) := box27516_0_gram26_run0Rows.map Grid.ofRows
private theorem box27516_0_gram26_run0_eq : (box27516_0_gram22_right.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_0_gram26_run0 := by decide +kernel

private theorem box27516_0_gram26_run : box27516_0_gram22_right.bind (run row27516Orientation.signs 2 0x40314391) = box27516_0_gram26_run0 :=
  box27516_0_gram26_run0_eq

private def box27516_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram26_run0 0 0 5 9 (-80575124414894) false).map Grid.toRows)
private def box27516_0_gram26_left : Option (Grid 12) := box27516_0_gram26_leftRows.map Grid.ofRows
private theorem box27516_0_gram26_left_eq : splitChild? row27516Orientation.signs box27516_0_gram26_run0 0 0 5 9 (-80575124414894) false = box27516_0_gram26_left := by decide +kernel

private def box27516_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram26_run0 0 0 5 9 (-80575124414894) true).map Grid.toRows)
private def box27516_0_gram26_right : Option (Grid 12) := box27516_0_gram26_rightRows.map Grid.ofRows
private theorem box27516_0_gram26_right_eq : splitChild? row27516Orientation.signs box27516_0_gram26_run0 0 0 5 9 (-80575124414894) true = box27516_0_gram26_right := by decide +kernel

private def box27516_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram26_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_0_gram27_run0 : Option (Grid 12) := box27516_0_gram27_run0Rows.map Grid.ofRows
private theorem box27516_0_gram27_run0_eq : (box27516_0_gram26_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_0_gram27_run0 := by decide +kernel

private theorem box27516_0_gram27_run : box27516_0_gram26_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_0_gram27_run0 :=
  box27516_0_gram27_run0_eq

private def box27516_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram27_run0 0 0 1 9 (104334297113235) false).map Grid.toRows)
private def box27516_0_gram27_left : Option (Grid 12) := box27516_0_gram27_leftRows.map Grid.ofRows
private theorem box27516_0_gram27_left_eq : splitChild? row27516Orientation.signs box27516_0_gram27_run0 0 0 1 9 (104334297113235) false = box27516_0_gram27_left := by decide +kernel

private def box27516_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram27_run0 0 0 1 9 (104334297113235) true).map Grid.toRows)
private def box27516_0_gram27_right : Option (Grid 12) := box27516_0_gram27_rightRows.map Grid.ofRows
private theorem box27516_0_gram27_right_eq : splitChild? row27516Orientation.signs box27516_0_gram27_run0 0 0 1 9 (104334297113235) true = box27516_0_gram27_right := by decide +kernel

private def box27516_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram27_left.bind (run row27516Orientation.signs 32 0x958787a585937590974075a8539885a787a570627691874175907190974075a885a770627691874175907190974075a8706276918741719060947062769140317190609484938193706276914391609196419031))).map Grid.toRows)
private def box27516_0_gram28_run0 : Option (Grid 12) := box27516_0_gram28_run0Rows.map Grid.ofRows
private theorem box27516_0_gram28_run0_eq : (box27516_0_gram27_left.bind (run row27516Orientation.signs 32 0x958787a585937590974075a8539885a787a570627691874175907190974075a885a770627691874175907190974075a8706276918741719060947062769140317190609484938193706276914391609196419031)) = box27516_0_gram28_run0 := by decide +kernel

private def box27516_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram28_run0.bind (run row27516Orientation.signs 10 0x958787a585937590974075a8539885a787a57062))).map Grid.toRows)
private def box27516_0_gram28_run32 : Option (Grid 12) := box27516_0_gram28_run32Rows.map Grid.ofRows
private theorem box27516_0_gram28_run32_eq : (box27516_0_gram28_run0.bind (run row27516Orientation.signs 10 0x958787a585937590974075a8539885a787a57062)) = box27516_0_gram28_run32 := by decide +kernel

private theorem box27516_0_gram28_run : box27516_0_gram27_left.bind (run row27516Orientation.signs 42 0x958787a585937590974075a8539885a787a570627691874175907190974075a885a770627691874175907190974075a8706276918741719060947062769140317190609484938193706276914391609196419031) = box27516_0_gram28_run32 :=
  run_from_eq row27516Orientation.signs 32 10 0x958787a585937590974075a8539885a787a570627691874175907190974075a885a770627691874175907190974075a8706276918741719060947062769140317190609484938193706276914391609196419031 box27516_0_gram28_run0_eq (box27516_0_gram28_run32_eq)

def box27516_0_gram28 : Tree 12 := .close 42 0x958787a585937590974075a8539885a787a570627691874175907190974075a885a770627691874175907190974075a8706276918741719060947062769140317190609484938193706276914391609196419031
private theorem box27516_0_gram28_checked : box27516_0_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram28_run (by decide +kernel)

private def box27516_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram27_right.bind (run row27516Orientation.signs 26 0x8790216082a7706276916021879071902160706276916021719021607062769160948091403171908193b09396b1439170919031))).map Grid.toRows)
private def box27516_0_gram29_run0 : Option (Grid 12) := box27516_0_gram29_run0Rows.map Grid.ofRows
private theorem box27516_0_gram29_run0_eq : (box27516_0_gram27_right.bind (run row27516Orientation.signs 26 0x8790216082a7706276916021879071902160706276916021719021607062769160948091403171908193b09396b1439170919031)) = box27516_0_gram29_run0 := by decide +kernel

private theorem box27516_0_gram29_run : box27516_0_gram27_right.bind (run row27516Orientation.signs 26 0x8790216082a7706276916021879071902160706276916021719021607062769160948091403171908193b09396b1439170919031) = box27516_0_gram29_run0 :=
  box27516_0_gram29_run0_eq

private def box27516_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram29_run0 0 0 5 9 (-91735998805058) false).map Grid.toRows)
private def box27516_0_gram29_left : Option (Grid 12) := box27516_0_gram29_leftRows.map Grid.ofRows
private theorem box27516_0_gram29_left_eq : splitChild? row27516Orientation.signs box27516_0_gram29_run0 0 0 5 9 (-91735998805058) false = box27516_0_gram29_left := by decide +kernel

private def box27516_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram29_run0 0 0 5 9 (-91735998805058) true).map Grid.toRows)
private def box27516_0_gram29_right : Option (Grid 12) := box27516_0_gram29_rightRows.map Grid.ofRows
private theorem box27516_0_gram29_right_eq : splitChild? row27516Orientation.signs box27516_0_gram29_run0 0 0 5 9 (-91735998805058) true = box27516_0_gram29_right := by decide +kernel

private def box27516_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram29_left.bind (run row27516Orientation.signs 12 0x82b1b261b210b895b195b095b0948593b453549150913210))).map Grid.toRows)
private def box27516_0_gram30_run0 : Option (Grid 12) := box27516_0_gram30_run0Rows.map Grid.ofRows
private theorem box27516_0_gram30_run0_eq : (box27516_0_gram29_left.bind (run row27516Orientation.signs 12 0x82b1b261b210b895b195b095b0948593b453549150913210)) = box27516_0_gram30_run0 := by decide +kernel

private theorem box27516_0_gram30_run : box27516_0_gram29_left.bind (run row27516Orientation.signs 12 0x82b1b261b210b895b195b095b0948593b453549150913210) = box27516_0_gram30_run0 :=
  box27516_0_gram30_run0_eq

private def box27516_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram30_run0 0 0 1 9 (114316599306456) false).map Grid.toRows)
private def box27516_0_gram30_left : Option (Grid 12) := box27516_0_gram30_leftRows.map Grid.ofRows
private theorem box27516_0_gram30_left_eq : splitChild? row27516Orientation.signs box27516_0_gram30_run0 0 0 1 9 (114316599306456) false = box27516_0_gram30_left := by decide +kernel

private def box27516_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram30_run0 0 0 1 9 (114316599306456) true).map Grid.toRows)
private def box27516_0_gram30_right : Option (Grid 12) := box27516_0_gram30_rightRows.map Grid.ofRows
private theorem box27516_0_gram30_right_eq : splitChild? row27516Orientation.signs box27516_0_gram30_run0 0 0 1 9 (114316599306456) true = box27516_0_gram30_right := by decide +kernel

private def box27516_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram30_left.bind (run row27516Orientation.signs 24 0x328082403240321042b6b48140312180827087408230b210b895b0958493819370627691859143918091509190317190))).map Grid.toRows)
private def box27516_0_gram31_run0 : Option (Grid 12) := box27516_0_gram31_run0Rows.map Grid.ofRows
private theorem box27516_0_gram31_run0_eq : (box27516_0_gram30_left.bind (run row27516Orientation.signs 24 0x328082403240321042b6b48140312180827087408230b210b895b0958493819370627691859143918091509190317190)) = box27516_0_gram31_run0 := by decide +kernel

private theorem box27516_0_gram31_run : box27516_0_gram30_left.bind (run row27516Orientation.signs 24 0x328082403240321042b6b48140312180827087408230b210b895b0958493819370627691859143918091509190317190) = box27516_0_gram31_run0 :=
  box27516_0_gram31_run0_eq

def box27516_0_gram31 : Tree 12 := .close 24 0x328082403240321042b6b48140312180827087408230b210b895b0958493819370627691859143918091509190317190
private theorem box27516_0_gram31_checked : box27516_0_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram31_run (by decide +kernel)

private def box27516_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram30_right.bind (run row27516Orientation.signs 11 0x32808240324042b6b495b45354915391439180919031))).map Grid.toRows)
private def box27516_0_gram32_run0 : Option (Grid 12) := box27516_0_gram32_run0Rows.map Grid.ofRows
private theorem box27516_0_gram32_run0_eq : (box27516_0_gram30_right.bind (run row27516Orientation.signs 11 0x32808240324042b6b495b45354915391439180919031)) = box27516_0_gram32_run0 := by decide +kernel

private theorem box27516_0_gram32_run : box27516_0_gram30_right.bind (run row27516Orientation.signs 11 0x32808240324042b6b495b45354915391439180919031) = box27516_0_gram32_run0 :=
  box27516_0_gram32_run0_eq

def box27516_0_gram32 : Tree 12 := .close 11 0x32808240324042b6b495b45354915391439180919031
private theorem box27516_0_gram32_checked : box27516_0_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram32_run (by decide +kernel)

def box27516_0_gram30 : Tree 12 := .split 12 0x82b1b261b210b895b195b095b0948593b453549150913210 1 9 (114316599306456) box27516_0_gram31 box27516_0_gram32
private theorem box27516_0_gram30_checked : box27516_0_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram30_run box27516_0_gram30_left_eq box27516_0_gram30_right_eq box27516_0_gram31_checked box27516_0_gram32_checked

private def box27516_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram29_right.bind (run row27516Orientation.signs 2 0x85933210))).map Grid.toRows)
private def box27516_0_gram33_run0 : Option (Grid 12) := box27516_0_gram33_run0Rows.map Grid.ofRows
private theorem box27516_0_gram33_run0_eq : (box27516_0_gram29_right.bind (run row27516Orientation.signs 2 0x85933210)) = box27516_0_gram33_run0 := by decide +kernel

private theorem box27516_0_gram33_run : box27516_0_gram29_right.bind (run row27516Orientation.signs 2 0x85933210) = box27516_0_gram33_run0 :=
  box27516_0_gram33_run0_eq

private def box27516_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram33_run0 0 0 1 9 (114316599306456) false).map Grid.toRows)
private def box27516_0_gram33_left : Option (Grid 12) := box27516_0_gram33_leftRows.map Grid.ofRows
private theorem box27516_0_gram33_left_eq : splitChild? row27516Orientation.signs box27516_0_gram33_run0 0 0 1 9 (114316599306456) false = box27516_0_gram33_left := by decide +kernel

private def box27516_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram33_run0 0 0 1 9 (114316599306456) true).map Grid.toRows)
private def box27516_0_gram33_right : Option (Grid 12) := box27516_0_gram33_rightRows.map Grid.ofRows
private theorem box27516_0_gram33_right_eq : splitChild? row27516Orientation.signs box27516_0_gram33_run0 0 0 1 9 (114316599306456) true = box27516_0_gram33_right := by decide +kernel

private def box27516_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram33_left.bind (run row27516Orientation.signs 23 0x408787a570627691859180918741403175907190974075a860948593849381937062769153914391874190317190))).map Grid.toRows)
private def box27516_0_gram34_run0 : Option (Grid 12) := box27516_0_gram34_run0Rows.map Grid.ofRows
private theorem box27516_0_gram34_run0_eq : (box27516_0_gram33_left.bind (run row27516Orientation.signs 23 0x408787a570627691859180918741403175907190974075a860948593849381937062769153914391874190317190)) = box27516_0_gram34_run0 := by decide +kernel

private theorem box27516_0_gram34_run : box27516_0_gram33_left.bind (run row27516Orientation.signs 23 0x408787a570627691859180918741403175907190974075a860948593849381937062769153914391874190317190) = box27516_0_gram34_run0 :=
  box27516_0_gram34_run0_eq

def box27516_0_gram34 : Tree 12 := .close 23 0x408787a570627691859180918741403175907190974075a860948593849381937062769153914391874190317190
private theorem box27516_0_gram34_checked : box27516_0_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram34_run (by decide +kernel)

private def box27516_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram33_right.bind (run row27516Orientation.signs 32 0x32404230321042b632b6b395637232b17691b481b26153414031719021809740734082306120b210b895b195b0956394609484938193b093706296b1769185915491439180915091734190317190))).map Grid.toRows)
private def box27516_0_gram35_run0 : Option (Grid 12) := box27516_0_gram35_run0Rows.map Grid.ofRows
private theorem box27516_0_gram35_run0_eq : (box27516_0_gram33_right.bind (run row27516Orientation.signs 32 0x32404230321042b632b6b395637232b17691b481b26153414031719021809740734082306120b210b895b195b0956394609484938193b093706296b1769185915491439180915091734190317190)) = box27516_0_gram35_run0 := by decide +kernel

private def box27516_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram35_run0.bind (run row27516Orientation.signs 7 0x32404230321042b632b6b3956372))).map Grid.toRows)
private def box27516_0_gram35_run32 : Option (Grid 12) := box27516_0_gram35_run32Rows.map Grid.ofRows
private theorem box27516_0_gram35_run32_eq : (box27516_0_gram35_run0.bind (run row27516Orientation.signs 7 0x32404230321042b632b6b3956372)) = box27516_0_gram35_run32 := by decide +kernel

private theorem box27516_0_gram35_run : box27516_0_gram33_right.bind (run row27516Orientation.signs 39 0x32404230321042b632b6b395637232b17691b481b26153414031719021809740734082306120b210b895b195b0956394609484938193b093706296b1769185915491439180915091734190317190) = box27516_0_gram35_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x32404230321042b632b6b395637232b17691b481b26153414031719021809740734082306120b210b895b195b0956394609484938193b093706296b1769185915491439180915091734190317190 box27516_0_gram35_run0_eq (box27516_0_gram35_run32_eq)

def box27516_0_gram35 : Tree 12 := .close 39 0x32404230321042b632b6b395637232b17691b481b26153414031719021809740734082306120b210b895b195b0956394609484938193b093706296b1769185915491439180915091734190317190
private theorem box27516_0_gram35_checked : box27516_0_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram35_run (by decide +kernel)

def box27516_0_gram33 : Tree 12 := .split 2 0x85933210 1 9 (114316599306456) box27516_0_gram34 box27516_0_gram35
private theorem box27516_0_gram33_checked : box27516_0_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram33_run box27516_0_gram33_left_eq box27516_0_gram33_right_eq box27516_0_gram34_checked box27516_0_gram35_checked

def box27516_0_gram29 : Tree 12 := .split 26 0x8790216082a7706276916021879071902160706276916021719021607062769160948091403171908193b09396b1439170919031 5 9 (-91735998805058) box27516_0_gram30 box27516_0_gram33
private theorem box27516_0_gram29_checked : box27516_0_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram29_run box27516_0_gram29_left_eq box27516_0_gram29_right_eq box27516_0_gram30_checked box27516_0_gram33_checked

def box27516_0_gram27 : Tree 12 := .split 1 0x8593 1 9 (104334297113235) box27516_0_gram28 box27516_0_gram29
private theorem box27516_0_gram27_checked : box27516_0_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram27_run box27516_0_gram27_left_eq box27516_0_gram27_right_eq box27516_0_gram28_checked box27516_0_gram29_checked

private theorem box27516_0_gram36_run : box27516_0_gram26_right.bind (run row27516Orientation.signs 0 0x0) = box27516_0_gram26_right :=
  run_from_zero row27516Orientation.signs 0 box27516_0_gram26_right

private def box27516_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram26_right 0 0 1 9 (104334297113235) false).map Grid.toRows)
private def box27516_0_gram36_left : Option (Grid 12) := box27516_0_gram36_leftRows.map Grid.ofRows
private theorem box27516_0_gram36_left_eq : splitChild? row27516Orientation.signs box27516_0_gram26_right 0 0 1 9 (104334297113235) false = box27516_0_gram36_left := by decide +kernel

private def box27516_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram26_right 0 0 1 9 (104334297113235) true).map Grid.toRows)
private def box27516_0_gram36_right : Option (Grid 12) := box27516_0_gram36_rightRows.map Grid.ofRows
private theorem box27516_0_gram36_right_eq : splitChild? row27516Orientation.signs box27516_0_gram26_right 0 0 1 9 (104334297113235) true = box27516_0_gram36_right := by decide +kernel

private def box27516_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram36_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054908193706276916091509196419031))).map Grid.toRows)
private def box27516_0_gram37_run0 : Option (Grid 12) := box27516_0_gram37_run0Rows.map Grid.ofRows
private theorem box27516_0_gram37_run0_eq : (box27516_0_gram36_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054908193706276916091509196419031)) = box27516_0_gram37_run0 := by decide +kernel

private theorem box27516_0_gram37_run : box27516_0_gram36_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054908193706276916091509196419031) = box27516_0_gram37_run0 :=
  box27516_0_gram37_run0_eq

def box27516_0_gram37 : Tree 12 := .close 13 0x85a787a587418541759054908193706276916091509196419031
private theorem box27516_0_gram37_checked : box27516_0_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram37_run (by decide +kernel)

private def box27516_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram36_right.bind (run row27516Orientation.signs 17 0x87907062769171906094706276918091403171906094819396b14391509140919031))).map Grid.toRows)
private def box27516_0_gram38_run0 : Option (Grid 12) := box27516_0_gram38_run0Rows.map Grid.ofRows
private theorem box27516_0_gram38_run0_eq : (box27516_0_gram36_right.bind (run row27516Orientation.signs 17 0x87907062769171906094706276918091403171906094819396b14391509140919031)) = box27516_0_gram38_run0 := by decide +kernel

private theorem box27516_0_gram38_run : box27516_0_gram36_right.bind (run row27516Orientation.signs 17 0x87907062769171906094706276918091403171906094819396b14391509140919031) = box27516_0_gram38_run0 :=
  box27516_0_gram38_run0_eq

private def box27516_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram38_run0 0 0 5 9 (-69414250024730) false).map Grid.toRows)
private def box27516_0_gram38_left : Option (Grid 12) := box27516_0_gram38_leftRows.map Grid.ofRows
private theorem box27516_0_gram38_left_eq : splitChild? row27516Orientation.signs box27516_0_gram38_run0 0 0 5 9 (-69414250024730) false = box27516_0_gram38_left := by decide +kernel

private def box27516_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram38_run0 0 0 5 9 (-69414250024730) true).map Grid.toRows)
private def box27516_0_gram38_right : Option (Grid 12) := box27516_0_gram38_rightRows.map Grid.ofRows
private theorem box27516_0_gram38_right_eq : splitChild? row27516Orientation.signs box27516_0_gram38_run0 0 0 5 9 (-69414250024730) true = box27516_0_gram38_right := by decide +kernel

private def box27516_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram38_left.bind (run row27516Orientation.signs 2 0x75a88593))).map Grid.toRows)
private def box27516_0_gram39_run0 : Option (Grid 12) := box27516_0_gram39_run0Rows.map Grid.ofRows
private theorem box27516_0_gram39_run0_eq : (box27516_0_gram38_left.bind (run row27516Orientation.signs 2 0x75a88593)) = box27516_0_gram39_run0 := by decide +kernel

private theorem box27516_0_gram39_run : box27516_0_gram38_left.bind (run row27516Orientation.signs 2 0x75a88593) = box27516_0_gram39_run0 :=
  box27516_0_gram39_run0_eq

private def box27516_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram39_run0 0 0 1 9 (114316599306456) false).map Grid.toRows)
private def box27516_0_gram39_left : Option (Grid 12) := box27516_0_gram39_leftRows.map Grid.ofRows
private theorem box27516_0_gram39_left_eq : splitChild? row27516Orientation.signs box27516_0_gram39_run0 0 0 1 9 (114316599306456) false = box27516_0_gram39_left := by decide +kernel

private def box27516_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram39_run0 0 0 1 9 (114316599306456) true).map Grid.toRows)
private def box27516_0_gram39_right : Option (Grid 12) := box27516_0_gram39_rightRows.map Grid.ofRows
private theorem box27516_0_gram39_right_eq : splitChild? row27516Orientation.signs box27516_0_gram39_run0 0 0 1 9 (114316599306456) true = box27516_0_gram39_right := by decide +kernel

private def box27516_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram39_left.bind (run row27516Orientation.signs 8 0xa097a0957095a9858593539150919031))).map Grid.toRows)
private def box27516_0_gram40_run0 : Option (Grid 12) := box27516_0_gram40_run0Rows.map Grid.ofRows
private theorem box27516_0_gram40_run0_eq : (box27516_0_gram39_left.bind (run row27516Orientation.signs 8 0xa097a0957095a9858593539150919031)) = box27516_0_gram40_run0 := by decide +kernel

private theorem box27516_0_gram40_run : box27516_0_gram39_left.bind (run row27516Orientation.signs 8 0xa097a0957095a9858593539150919031) = box27516_0_gram40_run0 :=
  box27516_0_gram40_run0_eq

def box27516_0_gram40 : Tree 12 := .close 8 0xa097a0957095a9858593539150919031
private theorem box27516_0_gram40_checked : box27516_0_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram40_run (by decide +kernel)

private def box27516_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram39_right.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190))).map Grid.toRows)
private def box27516_0_gram41_run0 : Option (Grid 12) := box27516_0_gram41_run0Rows.map Grid.ofRows
private theorem box27516_0_gram41_run0_eq : (box27516_0_gram39_right.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190)) = box27516_0_gram41_run0 := by decide +kernel

private theorem box27516_0_gram41_run : box27516_0_gram39_right.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190) = box27516_0_gram41_run0 :=
  box27516_0_gram41_run0_eq

def box27516_0_gram41 : Tree 12 := .close 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190
private theorem box27516_0_gram41_checked : box27516_0_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram41_run (by decide +kernel)

def box27516_0_gram39 : Tree 12 := .split 2 0x75a88593 1 9 (114316599306456) box27516_0_gram40 box27516_0_gram41
private theorem box27516_0_gram39_checked : box27516_0_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram39_run box27516_0_gram39_left_eq box27516_0_gram39_right_eq box27516_0_gram40_checked box27516_0_gram41_checked

private def box27516_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram38_right.bind (run row27516Orientation.signs 5 0x61206094965454915490))).map Grid.toRows)
private def box27516_0_gram42_run0 : Option (Grid 12) := box27516_0_gram42_run0Rows.map Grid.ofRows
private theorem box27516_0_gram42_run0_eq : (box27516_0_gram38_right.bind (run row27516Orientation.signs 5 0x61206094965454915490)) = box27516_0_gram42_run0 := by decide +kernel

private theorem box27516_0_gram42_run : box27516_0_gram38_right.bind (run row27516Orientation.signs 5 0x61206094965454915490) = box27516_0_gram42_run0 :=
  box27516_0_gram42_run0_eq

def box27516_0_gram42 : Tree 12 := .close 5 0x61206094965454915490
private theorem box27516_0_gram42_checked : box27516_0_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram42_run (by decide +kernel)

def box27516_0_gram38 : Tree 12 := .split 17 0x87907062769171906094706276918091403171906094819396b14391509140919031 5 9 (-69414250024730) box27516_0_gram39 box27516_0_gram42
private theorem box27516_0_gram38_checked : box27516_0_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram38_run box27516_0_gram38_left_eq box27516_0_gram38_right_eq box27516_0_gram39_checked box27516_0_gram42_checked

def box27516_0_gram36 : Tree 12 := .split 0 0x0 1 9 (104334297113235) box27516_0_gram37 box27516_0_gram38
private theorem box27516_0_gram36_checked : box27516_0_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram36_run box27516_0_gram36_left_eq box27516_0_gram36_right_eq box27516_0_gram37_checked box27516_0_gram38_checked

def box27516_0_gram26 : Tree 12 := .split 2 0x40314391 5 9 (-80575124414894) box27516_0_gram27 box27516_0_gram36
private theorem box27516_0_gram26_checked : box27516_0_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram26_run box27516_0_gram26_left_eq box27516_0_gram26_right_eq box27516_0_gram27_checked box27516_0_gram36_checked

def box27516_0_gram22 : Tree 12 := .split 1 0x8593 1 9 (84369692726793) box27516_0_gram23 box27516_0_gram26
private theorem box27516_0_gram22_checked : box27516_0_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram22_run box27516_0_gram22_left_eq box27516_0_gram22_right_eq box27516_0_gram23_checked box27516_0_gram26_checked

private theorem box27516_0_gram43_run : box27516_0_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_0_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_0_gram21_right

private def box27516_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram21_right 0 0 1 9 (84369692726793) false).map Grid.toRows)
private def box27516_0_gram43_left : Option (Grid 12) := box27516_0_gram43_leftRows.map Grid.ofRows
private theorem box27516_0_gram43_left_eq : splitChild? row27516Orientation.signs box27516_0_gram21_right 0 0 1 9 (84369692726793) false = box27516_0_gram43_left := by decide +kernel

private def box27516_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram21_right 0 0 1 9 (84369692726793) true).map Grid.toRows)
private def box27516_0_gram43_right : Option (Grid 12) := box27516_0_gram43_rightRows.map Grid.ofRows
private theorem box27516_0_gram43_right_eq : splitChild? row27516Orientation.signs box27516_0_gram21_right 0 0 1 9 (84369692726793) true = box27516_0_gram43_right := by decide +kernel

private def box27516_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram43_left.bind (run row27516Orientation.signs 11 0x3061605163b563946574549376916591439150919641))).map Grid.toRows)
private def box27516_0_gram44_run0 : Option (Grid 12) := box27516_0_gram44_run0Rows.map Grid.ofRows
private theorem box27516_0_gram44_run0_eq : (box27516_0_gram43_left.bind (run row27516Orientation.signs 11 0x3061605163b563946574549376916591439150919641)) = box27516_0_gram44_run0 := by decide +kernel

private theorem box27516_0_gram44_run : box27516_0_gram43_left.bind (run row27516Orientation.signs 11 0x3061605163b563946574549376916591439150919641) = box27516_0_gram44_run0 :=
  box27516_0_gram44_run0_eq

def box27516_0_gram44 : Tree 12 := .close 11 0x3061605163b563946574549376916591439150919641
private theorem box27516_0_gram44_checked : box27516_0_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram44_run (by decide +kernel)

private def box27516_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram43_right.bind (run row27516Orientation.signs 32 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a571938741719075a887a573957095321075a887a5754165415490216075a887a56051874185417541734153414031549063947094819343916091509196419031))).map Grid.toRows)
private def box27516_0_gram45_run0 : Option (Grid 12) := box27516_0_gram45_run0Rows.map Grid.ofRows
private theorem box27516_0_gram45_run0_eq : (box27516_0_gram43_right.bind (run row27516Orientation.signs 32 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a571938741719075a887a573957095321075a887a5754165415490216075a887a56051874185417541734153414031549063947094819343916091509196419031)) = box27516_0_gram45_run0 := by decide +kernel

private def box27516_0_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram45_run0.bind (run row27516Orientation.signs 30 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a5))).map Grid.toRows)
private def box27516_0_gram45_run32 : Option (Grid 12) := box27516_0_gram45_run32Rows.map Grid.ofRows
private theorem box27516_0_gram45_run32_eq : (box27516_0_gram45_run0.bind (run row27516Orientation.signs 30 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a5)) = box27516_0_gram45_run32 := by decide +kernel

private theorem box27516_0_gram45_run : box27516_0_gram43_right.bind (run row27516Orientation.signs 62 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a571938741719075a887a573957095321075a887a5754165415490216075a887a56051874185417541734153414031549063947094819343916091509196419031) = box27516_0_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 30 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a571938741719075a887a573957095321075a887a5754165415490216075a887a56051874185417541734153414031549063947094819343916091509196419031 box27516_0_gram45_run0_eq (box27516_0_gram45_run32_eq)

def box27516_0_gram45 : Tree 12 := .close 62 0x70627690967076407620609460727062769196507130509773957095609565b36372607270627691713075a887a57395709570627691874175a887a571938741719075a887a573957095321075a887a5754165415490216075a887a56051874185417541734153414031549063947094819343916091509196419031
private theorem box27516_0_gram45_checked : box27516_0_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram45_run (by decide +kernel)

def box27516_0_gram43 : Tree 12 := .split 0 0x0 1 9 (84369692726793) box27516_0_gram44 box27516_0_gram45
private theorem box27516_0_gram43_checked : box27516_0_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram43_run box27516_0_gram43_left_eq box27516_0_gram43_right_eq box27516_0_gram44_checked box27516_0_gram45_checked

def box27516_0_gram21 : Tree 12 := .split 1 0x7194 5 9 (-58253375634566) box27516_0_gram22 box27516_0_gram43
private theorem box27516_0_gram21_checked : box27516_0_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram21_run box27516_0_gram21_left_eq box27516_0_gram21_right_eq box27516_0_gram22_checked box27516_0_gram43_checked

private def box27516_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_0_gram46_run0 : Option (Grid 12) := box27516_0_gram46_run0Rows.map Grid.ofRows
private theorem box27516_0_gram46_run0_eq : (box27516_0_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_0_gram46_run0 := by decide +kernel

private theorem box27516_0_gram46_run : box27516_0_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_0_gram46_run0 :=
  box27516_0_gram46_run0_eq

private def box27516_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram46_run0 0 0 5 9 (-58253375634566) false).map Grid.toRows)
private def box27516_0_gram46_left : Option (Grid 12) := box27516_0_gram46_leftRows.map Grid.ofRows
private theorem box27516_0_gram46_left_eq : splitChild? row27516Orientation.signs box27516_0_gram46_run0 0 0 5 9 (-58253375634566) false = box27516_0_gram46_left := by decide +kernel

private def box27516_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram46_run0 0 0 5 9 (-58253375634566) true).map Grid.toRows)
private def box27516_0_gram46_right : Option (Grid 12) := box27516_0_gram46_rightRows.map Grid.ofRows
private theorem box27516_0_gram46_right_eq : splitChild? row27516Orientation.signs box27516_0_gram46_run0 0 0 5 9 (-58253375634566) true = box27516_0_gram46_right := by decide +kernel

private def box27516_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram46_left.bind (run row27516Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27516_0_gram47_run0 : Option (Grid 12) := box27516_0_gram47_run0Rows.map Grid.ofRows
private theorem box27516_0_gram47_run0_eq : (box27516_0_gram46_left.bind (run row27516Orientation.signs 1 0xb195)) = box27516_0_gram47_run0 := by decide +kernel

private theorem box27516_0_gram47_run : box27516_0_gram46_left.bind (run row27516Orientation.signs 1 0xb195) = box27516_0_gram47_run0 :=
  box27516_0_gram47_run0_eq

private def box27516_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram47_run0 0 0 1 9 (153645132423752) false).map Grid.toRows)
private def box27516_0_gram47_left : Option (Grid 12) := box27516_0_gram47_leftRows.map Grid.ofRows
private theorem box27516_0_gram47_left_eq : splitChild? row27516Orientation.signs box27516_0_gram47_run0 0 0 1 9 (153645132423752) false = box27516_0_gram47_left := by decide +kernel

private def box27516_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram47_run0 0 0 1 9 (153645132423752) true).map Grid.toRows)
private def box27516_0_gram47_right : Option (Grid 12) := box27516_0_gram47_rightRows.map Grid.ofRows
private theorem box27516_0_gram47_right_eq : splitChild? row27516Orientation.signs box27516_0_gram47_run0 0 0 1 9 (153645132423752) true = box27516_0_gram47_right := by decide +kernel

private def box27516_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram47_left.bind (run row27516Orientation.signs 20 0x82a760218790216070626021216076406120609465b1403163948043438180318193b09343919031))).map Grid.toRows)
private def box27516_0_gram48_run0 : Option (Grid 12) := box27516_0_gram48_run0Rows.map Grid.ofRows
private theorem box27516_0_gram48_run0_eq : (box27516_0_gram47_left.bind (run row27516Orientation.signs 20 0x82a760218790216070626021216076406120609465b1403163948043438180318193b09343919031)) = box27516_0_gram48_run0 := by decide +kernel

private theorem box27516_0_gram48_run : box27516_0_gram47_left.bind (run row27516Orientation.signs 20 0x82a760218790216070626021216076406120609465b1403163948043438180318193b09343919031) = box27516_0_gram48_run0 :=
  box27516_0_gram48_run0_eq

private def box27516_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram48_run0 0 0 5 9 (-80575124414894) false).map Grid.toRows)
private def box27516_0_gram48_left : Option (Grid 12) := box27516_0_gram48_leftRows.map Grid.ofRows
private theorem box27516_0_gram48_left_eq : splitChild? row27516Orientation.signs box27516_0_gram48_run0 0 0 5 9 (-80575124414894) false = box27516_0_gram48_left := by decide +kernel

private def box27516_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram48_run0 0 0 5 9 (-80575124414894) true).map Grid.toRows)
private def box27516_0_gram48_right : Option (Grid 12) := box27516_0_gram48_rightRows.map Grid.ofRows
private theorem box27516_0_gram48_right_eq : splitChild? row27516Orientation.signs box27516_0_gram48_run0 0 0 5 9 (-80575124414894) true = box27516_0_gram48_right := by decide +kernel

private def box27516_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram48_left.bind (run row27516Orientation.signs 25 0x2165619465b352b321b3965363b2635232b1b26152612130b210b09565b363b132b1b261b0312160631052103210b1955091))).map Grid.toRows)
private def box27516_0_gram49_run0 : Option (Grid 12) := box27516_0_gram49_run0Rows.map Grid.ofRows
private theorem box27516_0_gram49_run0_eq : (box27516_0_gram48_left.bind (run row27516Orientation.signs 25 0x2165619465b352b321b3965363b2635232b1b26152612130b210b09565b363b132b1b261b0312160631052103210b1955091)) = box27516_0_gram49_run0 := by decide +kernel

private theorem box27516_0_gram49_run : box27516_0_gram48_left.bind (run row27516Orientation.signs 25 0x2165619465b352b321b3965363b2635232b1b26152612130b210b09565b363b132b1b261b0312160631052103210b1955091) = box27516_0_gram49_run0 :=
  box27516_0_gram49_run0_eq

def box27516_0_gram49 : Tree 12 := .close 25 0x2165619465b352b321b3965363b2635232b1b26152612130b210b09565b363b132b1b261b0312160631052103210b1955091
private theorem box27516_0_gram49_checked : box27516_0_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram49_run (by decide +kernel)

private def box27516_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram48_right.bind (run row27516Orientation.signs 8 0x65b36310321086b9b895b19585932160))).map Grid.toRows)
private def box27516_0_gram50_run0 : Option (Grid 12) := box27516_0_gram50_run0Rows.map Grid.ofRows
private theorem box27516_0_gram50_run0_eq : (box27516_0_gram48_right.bind (run row27516Orientation.signs 8 0x65b36310321086b9b895b19585932160)) = box27516_0_gram50_run0 := by decide +kernel

private theorem box27516_0_gram50_run : box27516_0_gram48_right.bind (run row27516Orientation.signs 8 0x65b36310321086b9b895b19585932160) = box27516_0_gram50_run0 :=
  box27516_0_gram50_run0_eq

private def box27516_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram50_run0 0 0 1 9 (138972016961714) false).map Grid.toRows)
private def box27516_0_gram50_left : Option (Grid 12) := box27516_0_gram50_leftRows.map Grid.ofRows
private theorem box27516_0_gram50_left_eq : splitChild? row27516Orientation.signs box27516_0_gram50_run0 0 0 1 9 (138972016961714) false = box27516_0_gram50_left := by decide +kernel

private def box27516_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram50_run0 0 0 1 9 (138972016961714) true).map Grid.toRows)
private def box27516_0_gram50_right : Option (Grid 12) := box27516_0_gram50_rightRows.map Grid.ofRows
private theorem box27516_0_gram50_right_eq : splitChild? row27516Orientation.signs box27516_0_gram50_run0 0 0 1 9 (138972016961714) true = box27516_0_gram50_right := by decide +kernel

private def box27516_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram50_left.bind (run row27516Orientation.signs 32 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a885a787a560948593706286b182b18491b26153418031403187907590218097407640923082306120521075a86094819380938043549143915091874190317190))).map Grid.toRows)
private def box27516_0_gram51_run0 : Option (Grid 12) := box27516_0_gram51_run0Rows.map Grid.ofRows
private theorem box27516_0_gram51_run0_eq : (box27516_0_gram50_left.bind (run row27516Orientation.signs 32 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a885a787a560948593706286b182b18491b26153418031403187907590218097407640923082306120521075a86094819380938043549143915091874190317190)) = box27516_0_gram51_run0 := by decide +kernel

private def box27516_0_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram51_run0.bind (run row27516Orientation.signs 21 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a8))).map Grid.toRows)
private def box27516_0_gram51_run32 : Option (Grid 12) := box27516_0_gram51_run32Rows.map Grid.ofRows
private theorem box27516_0_gram51_run32_eq : (box27516_0_gram51_run0.bind (run row27516Orientation.signs 21 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a8)) = box27516_0_gram51_run32 := by decide +kernel

private theorem box27516_0_gram51_run : box27516_0_gram50_left.bind (run row27516Orientation.signs 53 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a885a787a560948593706286b182b18491b26153418031403187907590218097407640923082306120521075a86094819380938043549143915091874190317190) = box27516_0_gram51_run32 :=
  run_from_eq row27516Orientation.signs 32 21 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a885a787a560948593706286b182b18491b26153418031403187907590218097407640923082306120521075a86094819380938043549143915091874190317190 box27516_0_gram51_run0_eq (box27516_0_gram51_run32_eq)

def box27516_0_gram51 : Tree 12 := .close 53 0x9275926452b3b253967292814281b26182615261923175904280218097407640823086206120321075a885a787a560948593706286b182b18491b26153418031403187907590218097407640923082306120521075a86094819380938043549143915091874190317190
private theorem box27516_0_gram51_checked : box27516_0_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram51_run (by decide +kernel)

private def box27516_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram50_right.bind (run row27516Orientation.signs 20 0xb263b25353b2b352635263b132b1b26152612180823061205210b1956094804396b1439150919031))).map Grid.toRows)
private def box27516_0_gram52_run0 : Option (Grid 12) := box27516_0_gram52_run0Rows.map Grid.ofRows
private theorem box27516_0_gram52_run0_eq : (box27516_0_gram50_right.bind (run row27516Orientation.signs 20 0xb263b25353b2b352635263b132b1b26152612180823061205210b1956094804396b1439150919031)) = box27516_0_gram52_run0 := by decide +kernel

private theorem box27516_0_gram52_run : box27516_0_gram50_right.bind (run row27516Orientation.signs 20 0xb263b25353b2b352635263b132b1b26152612180823061205210b1956094804396b1439150919031) = box27516_0_gram52_run0 :=
  box27516_0_gram52_run0_eq

def box27516_0_gram52 : Tree 12 := .close 20 0xb263b25353b2b352635263b132b1b26152612180823061205210b1956094804396b1439150919031
private theorem box27516_0_gram52_checked : box27516_0_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram52_run (by decide +kernel)

def box27516_0_gram50 : Tree 12 := .split 8 0x65b36310321086b9b895b19585932160 1 9 (138972016961714) box27516_0_gram51 box27516_0_gram52
private theorem box27516_0_gram50_checked : box27516_0_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram50_run box27516_0_gram50_left_eq box27516_0_gram50_right_eq box27516_0_gram51_checked box27516_0_gram52_checked

def box27516_0_gram48 : Tree 12 := .split 20 0x82a760218790216070626021216076406120609465b1403163948043438180318193b09343919031 5 9 (-80575124414894) box27516_0_gram49 box27516_0_gram50
private theorem box27516_0_gram48_checked : box27516_0_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram48_run box27516_0_gram48_left_eq box27516_0_gram48_right_eq box27516_0_gram49_checked box27516_0_gram50_checked

private def box27516_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram47_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_0_gram53_run0 : Option (Grid 12) := box27516_0_gram53_run0Rows.map Grid.ofRows
private theorem box27516_0_gram53_run0_eq : (box27516_0_gram47_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_0_gram53_run0 := by decide +kernel

private theorem box27516_0_gram53_run : box27516_0_gram47_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_0_gram53_run0 :=
  box27516_0_gram53_run0_eq

def box27516_0_gram53 : Tree 12 := .close 1 0x9051
private theorem box27516_0_gram53_checked : box27516_0_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram53_run (by decide +kernel)

def box27516_0_gram47 : Tree 12 := .split 1 0xb195 1 9 (153645132423752) box27516_0_gram48 box27516_0_gram53
private theorem box27516_0_gram47_checked : box27516_0_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram47_run box27516_0_gram47_left_eq box27516_0_gram47_right_eq box27516_0_gram48_checked box27516_0_gram53_checked

private def box27516_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram46_right.bind (run row27516Orientation.signs 2 0xb8958593))).map Grid.toRows)
private def box27516_0_gram54_run0 : Option (Grid 12) := box27516_0_gram54_run0Rows.map Grid.ofRows
private theorem box27516_0_gram54_run0_eq : (box27516_0_gram46_right.bind (run row27516Orientation.signs 2 0xb8958593)) = box27516_0_gram54_run0 := by decide +kernel

private theorem box27516_0_gram54_run : box27516_0_gram46_right.bind (run row27516Orientation.signs 2 0xb8958593) = box27516_0_gram54_run0 :=
  box27516_0_gram54_run0_eq

private def box27516_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram54_run0 0 0 1 9 (164228110272561) false).map Grid.toRows)
private def box27516_0_gram54_left : Option (Grid 12) := box27516_0_gram54_leftRows.map Grid.ofRows
private theorem box27516_0_gram54_left_eq : splitChild? row27516Orientation.signs box27516_0_gram54_run0 0 0 1 9 (164228110272561) false = box27516_0_gram54_left := by decide +kernel

private def box27516_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram54_run0 0 0 1 9 (164228110272561) true).map Grid.toRows)
private def box27516_0_gram54_right : Option (Grid 12) := box27516_0_gram54_rightRows.map Grid.ofRows
private theorem box27516_0_gram54_right_eq : splitChild? row27516Orientation.signs box27516_0_gram54_run0 0 0 1 9 (164228110272561) true = box27516_0_gram54_right := by decide +kernel

private def box27516_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram54_left.bind (run row27516Orientation.signs 12 0x75a887907062764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_0_gram55_run0 : Option (Grid 12) := box27516_0_gram55_run0Rows.map Grid.ofRows
private theorem box27516_0_gram55_run0_eq : (box27516_0_gram54_left.bind (run row27516Orientation.signs 12 0x75a887907062764060944031438181938043439180919031)) = box27516_0_gram55_run0 := by decide +kernel

private theorem box27516_0_gram55_run : box27516_0_gram54_left.bind (run row27516Orientation.signs 12 0x75a887907062764060944031438181938043439180919031) = box27516_0_gram55_run0 :=
  box27516_0_gram55_run0_eq

private def box27516_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram55_run0 0 0 5 9 (-35931626854238) false).map Grid.toRows)
private def box27516_0_gram55_left : Option (Grid 12) := box27516_0_gram55_leftRows.map Grid.ofRows
private theorem box27516_0_gram55_left_eq : splitChild? row27516Orientation.signs box27516_0_gram55_run0 0 0 5 9 (-35931626854238) false = box27516_0_gram55_left := by decide +kernel

private def box27516_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram55_run0 0 0 5 9 (-35931626854238) true).map Grid.toRows)
private def box27516_0_gram55_right : Option (Grid 12) := box27516_0_gram55_rightRows.map Grid.ofRows
private theorem box27516_0_gram55_right_eq : splitChild? row27516Orientation.signs box27516_0_gram55_run0 0 0 5 9 (-35931626854238) true = box27516_0_gram55_right := by decide +kernel

private theorem box27516_0_gram56_run : box27516_0_gram55_left.bind (run row27516Orientation.signs 0 0x0) = box27516_0_gram55_left :=
  run_from_zero row27516Orientation.signs 0 box27516_0_gram55_left

private def box27516_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram55_left 0 0 1 9 (144263505886119) false).map Grid.toRows)
private def box27516_0_gram56_left : Option (Grid 12) := box27516_0_gram56_leftRows.map Grid.ofRows
private theorem box27516_0_gram56_left_eq : splitChild? row27516Orientation.signs box27516_0_gram55_left 0 0 1 9 (144263505886119) false = box27516_0_gram56_left := by decide +kernel

private def box27516_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_0_gram55_left 0 0 1 9 (144263505886119) true).map Grid.toRows)
private def box27516_0_gram56_right : Option (Grid 12) := box27516_0_gram56_rightRows.map Grid.ofRows
private theorem box27516_0_gram56_right_eq : splitChild? row27516Orientation.signs box27516_0_gram55_left 0 0 1 9 (144263505886119) true = box27516_0_gram56_right := by decide +kernel

private def box27516_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram56_left.bind (run row27516Orientation.signs 32 0x87a58541879075905490974075a885a7509787a5706285418790759084905490764075a860948043706280314031879076406094819354914391809150919031))).map Grid.toRows)
private def box27516_0_gram57_run0 : Option (Grid 12) := box27516_0_gram57_run0Rows.map Grid.ofRows
private theorem box27516_0_gram57_run0_eq : (box27516_0_gram56_left.bind (run row27516Orientation.signs 32 0x87a58541879075905490974075a885a7509787a5706285418790759084905490764075a860948043706280314031879076406094819354914391809150919031)) = box27516_0_gram57_run0 := by decide +kernel

private theorem box27516_0_gram57_run : box27516_0_gram56_left.bind (run row27516Orientation.signs 32 0x87a58541879075905490974075a885a7509787a5706285418790759084905490764075a860948043706280314031879076406094819354914391809150919031) = box27516_0_gram57_run0 :=
  box27516_0_gram57_run0_eq

def box27516_0_gram57 : Tree 12 := .close 32 0x87a58541879075905490974075a885a7509787a5706285418790759084905490764075a860948043706280314031879076406094819354914391809150919031
private theorem box27516_0_gram57_checked : box27516_0_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_0_gram57_run (by decide +kernel)

private def box27516_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram56_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031))).map Grid.toRows)
private def box27516_0_gram58_run0 : Option (Grid 12) := box27516_0_gram58_run0Rows.map Grid.ofRows
private theorem box27516_0_gram58_run0_eq : (box27516_0_gram56_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031)) = box27516_0_gram58_run0 := by decide +kernel

private theorem box27516_0_gram58_run : box27516_0_gram56_right.bind (run row27516Orientation.signs 10 0x612060944081803184908193804396b143919031) = box27516_0_gram58_run0 :=
  box27516_0_gram58_run0_eq

def box27516_0_gram58 : Tree 12 := .close 10 0x612060944081803184908193804396b143919031
private theorem box27516_0_gram58_checked : box27516_0_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram58_run (by decide +kernel)

def box27516_0_gram56 : Tree 12 := .split 0 0x0 1 9 (144263505886119) box27516_0_gram57 box27516_0_gram58
private theorem box27516_0_gram56_checked : box27516_0_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram56_run box27516_0_gram56_left_eq box27516_0_gram56_right_eq box27516_0_gram57_checked box27516_0_gram58_checked

private def box27516_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram55_right.bind (run row27516Orientation.signs 14 0x93a8a395a983a970a398a395a095a9858593a083503185b953b95097))).map Grid.toRows)
private def box27516_0_gram59_run0 : Option (Grid 12) := box27516_0_gram59_run0Rows.map Grid.ofRows
private theorem box27516_0_gram59_run0_eq : (box27516_0_gram55_right.bind (run row27516Orientation.signs 14 0x93a8a395a983a970a398a395a095a9858593a083503185b953b95097)) = box27516_0_gram59_run0 := by decide +kernel

private theorem box27516_0_gram59_run : box27516_0_gram55_right.bind (run row27516Orientation.signs 14 0x93a8a395a983a970a398a395a095a9858593a083503185b953b95097) = box27516_0_gram59_run0 :=
  box27516_0_gram59_run0_eq

def box27516_0_gram59 : Tree 12 := .close 14 0x93a8a395a983a970a398a395a095a9858593a083503185b953b95097
private theorem box27516_0_gram59_checked : box27516_0_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram59_run (by decide +kernel)

def box27516_0_gram55 : Tree 12 := .split 12 0x75a887907062764060944031438181938043439180919031 5 9 (-35931626854238) box27516_0_gram56 box27516_0_gram59
private theorem box27516_0_gram55_checked : box27516_0_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box27516_0_gram55_run box27516_0_gram55_left_eq box27516_0_gram55_right_eq box27516_0_gram56_checked box27516_0_gram59_checked

private def box27516_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_0_gram54_right.bind (run row27516Orientation.signs 32 0x806186416021849021808270874082306120321086b9b8956094706260814081854180316021849054902160764086b9609481938093804396b1439150919031))).map Grid.toRows)
private def box27516_0_gram60_run0 : Option (Grid 12) := box27516_0_gram60_run0Rows.map Grid.ofRows
private theorem box27516_0_gram60_run0_eq : (box27516_0_gram54_right.bind (run row27516Orientation.signs 32 0x806186416021849021808270874082306120321086b9b8956094706260814081854180316021849054902160764086b9609481938093804396b1439150919031)) = box27516_0_gram60_run0 := by decide +kernel

private theorem box27516_0_gram60_run : box27516_0_gram54_right.bind (run row27516Orientation.signs 32 0x806186416021849021808270874082306120321086b9b8956094706260814081854180316021849054902160764086b9609481938093804396b1439150919031) = box27516_0_gram60_run0 :=
  box27516_0_gram60_run0_eq

def box27516_0_gram60 : Tree 12 := .close 32 0x806186416021849021808270874082306120321086b9b8956094706260814081854180316021849054902160764086b9609481938093804396b1439150919031
private theorem box27516_0_gram60_checked : box27516_0_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box27516_0_gram60_run (by decide +kernel)

def box27516_0_gram54 : Tree 12 := .split 2 0xb8958593 1 9 (164228110272561) box27516_0_gram55 box27516_0_gram60
private theorem box27516_0_gram54_checked : box27516_0_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram54_run box27516_0_gram54_left_eq box27516_0_gram54_right_eq box27516_0_gram55_checked box27516_0_gram60_checked

def box27516_0_gram46 : Tree 12 := .split 1 0x96b1 5 9 (-58253375634566) box27516_0_gram47 box27516_0_gram54
private theorem box27516_0_gram46_checked : box27516_0_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram46_run box27516_0_gram46_left_eq box27516_0_gram46_right_eq box27516_0_gram47_checked box27516_0_gram54_checked

def box27516_0_gram20 : Tree 12 := .split 0 0x0 1 9 (124298901499677) box27516_0_gram21 box27516_0_gram46
theorem box27516_0_gram20_checked : box27516_0_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_0_gram20_run box27516_0_gram20_left_eq box27516_0_gram20_right_eq box27516_0_gram21_checked box27516_0_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
