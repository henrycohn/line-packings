module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram173_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_14_gram261_run0 : Option (Grid 11) := box17503_14_gram261_run0Rows.map Grid.ofRows
private theorem box17503_14_gram261_run0_eq : (box17503_14_gram173_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram261_run0 := by decide +kernel

private theorem box17503_14_gram261_run : box17503_14_gram173_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram261_run0 :=
  box17503_14_gram261_run0_eq

private def box17503_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram261_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram261_left : Option (Grid 11) := box17503_14_gram261_leftRows.map Grid.ofRows
private theorem box17503_14_gram261_left_eq : splitChild? row17503Orientation.signs box17503_14_gram261_run0 0 0 1 10 (77382656350752) false = box17503_14_gram261_left := by decide +kernel

private def box17503_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram261_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram261_right : Option (Grid 11) := box17503_14_gram261_rightRows.map Grid.ofRows
private theorem box17503_14_gram261_right_eq : splitChild? row17503Orientation.signs box17503_14_gram261_run0 0 0 1 10 (77382656350752) true = box17503_14_gram261_right := by decide +kernel

private theorem box17503_14_gram262_run : box17503_14_gram261_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram261_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram261_left

private def box17503_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram261_left 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram262_left : Option (Grid 11) := box17503_14_gram262_leftRows.map Grid.ofRows
private theorem box17503_14_gram262_left_eq : splitChild? row17503Orientation.signs box17503_14_gram261_left 0 0 8 10 (-176009099206376) false = box17503_14_gram262_left := by decide +kernel

private def box17503_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram261_left 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram262_right : Option (Grid 11) := box17503_14_gram262_rightRows.map Grid.ofRows
private theorem box17503_14_gram262_right_eq : splitChild? row17503Orientation.signs box17503_14_gram261_left 0 0 8 10 (-176009099206376) true = box17503_14_gram262_right := by decide +kernel

private def box17503_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram262_left.bind (run row17503Orientation.signs 5 0x619464a9a94191a887a1))).map Grid.toRows)
private def box17503_14_gram263_run0 : Option (Grid 11) := box17503_14_gram263_run0Rows.map Grid.ofRows
private theorem box17503_14_gram263_run0_eq : (box17503_14_gram262_left.bind (run row17503Orientation.signs 5 0x619464a9a94191a887a1)) = box17503_14_gram263_run0 := by decide +kernel

private theorem box17503_14_gram263_run : box17503_14_gram262_left.bind (run row17503Orientation.signs 5 0x619464a9a94191a887a1) = box17503_14_gram263_run0 :=
  box17503_14_gram263_run0_eq

private def box17503_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram263_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram263_left : Option (Grid 11) := box17503_14_gram263_leftRows.map Grid.ofRows
private theorem box17503_14_gram263_left_eq : splitChild? row17503Orientation.signs box17503_14_gram263_run0 0 0 1 8 (176708850399454) false = box17503_14_gram263_left := by decide +kernel

private def box17503_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram263_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram263_right : Option (Grid 11) := box17503_14_gram263_rightRows.map Grid.ofRows
private theorem box17503_14_gram263_right_eq : splitChild? row17503Orientation.signs box17503_14_gram263_run0 0 0 1 8 (176708850399454) true = box17503_14_gram263_right := by decide +kernel

private def box17503_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram263_left.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a14381a0414031718384a14381a0818031))).map Grid.toRows)
private def box17503_14_gram264_run0 : Option (Grid 11) := box17503_14_gram264_run0Rows.map Grid.ofRows
private theorem box17503_14_gram264_run0_eq : (box17503_14_gram263_left.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a14381a0414031718384a14381a0818031)) = box17503_14_gram264_run0 := by decide +kernel

private def box17503_14_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram264_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a1))).map Grid.toRows)
private def box17503_14_gram264_run8 : Option (Grid 11) := box17503_14_gram264_run8Rows.map Grid.ofRows
private theorem box17503_14_gram264_run8_eq : (box17503_14_gram264_run0.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a1)) = box17503_14_gram264_run8 := by decide +kernel

private def box17503_14_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram264_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a1))).map Grid.toRows)
private def box17503_14_gram264_run16 : Option (Grid 11) := box17503_14_gram264_run16Rows.map Grid.ofRows
private theorem box17503_14_gram264_run16_eq : (box17503_14_gram264_run8.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a1)) = box17503_14_gram264_run16 := by decide +kernel

private def box17503_14_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram264_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671))).map Grid.toRows)
private def box17503_14_gram264_run24 : Option (Grid 11) := box17503_14_gram264_run24Rows.map Grid.ofRows
private theorem box17503_14_gram264_run24_eq : (box17503_14_gram264_run16.bind (run row17503Orientation.signs 8 0x8271876172612180862060a982a5a671)) = box17503_14_gram264_run24 := by decide +kernel

private theorem box17503_14_gram264_run : box17503_14_gram263_left.bind (run row17503Orientation.signs 32 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a14381a0414031718384a14381a0818031) = box17503_14_gram264_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a14381a0414031718384a14381a0818031 box17503_14_gram264_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a1 box17503_14_gram264_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a1 box17503_14_gram264_run16_eq (box17503_14_gram264_run24_eq)))

def box17503_14_gram264 : Tree 11 := .close 32 0x8271876172612180862060a982a5a671a271726161a9a67121a061a9729692a190a1a671a041403121a061a9a69797a14381a0414031718384a14381a0818031
private theorem box17503_14_gram264_checked : box17503_14_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram264_run (by decide +kernel)

private def box17503_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram263_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_14_gram265_run0 : Option (Grid 11) := box17503_14_gram265_run0Rows.map Grid.ofRows
private theorem box17503_14_gram265_run0_eq : (box17503_14_gram263_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_14_gram265_run0 := by decide +kernel

private theorem box17503_14_gram265_run : box17503_14_gram263_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_14_gram265_run0 :=
  box17503_14_gram265_run0_eq

def box17503_14_gram265 : Tree 11 := .close 2 0xa0848431
private theorem box17503_14_gram265_checked : box17503_14_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram265_run (by decide +kernel)

def box17503_14_gram263 : Tree 11 := .split 5 0x619464a9a94191a887a1 1 8 (176708850399454) box17503_14_gram264 box17503_14_gram265
private theorem box17503_14_gram263_checked : box17503_14_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram262_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram263_run box17503_14_gram263_left_eq box17503_14_gram263_right_eq box17503_14_gram264_checked box17503_14_gram265_checked

private def box17503_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram262_right.bind (run row17503Orientation.signs 3 0xa28591a882a5))).map Grid.toRows)
private def box17503_14_gram266_run0 : Option (Grid 11) := box17503_14_gram266_run0Rows.map Grid.ofRows
private theorem box17503_14_gram266_run0_eq : (box17503_14_gram262_right.bind (run row17503Orientation.signs 3 0xa28591a882a5)) = box17503_14_gram266_run0 := by decide +kernel

private theorem box17503_14_gram266_run : box17503_14_gram262_right.bind (run row17503Orientation.signs 3 0xa28591a882a5) = box17503_14_gram266_run0 :=
  box17503_14_gram266_run0_eq

private def box17503_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram266_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram266_left : Option (Grid 11) := box17503_14_gram266_leftRows.map Grid.ofRows
private theorem box17503_14_gram266_left_eq : splitChild? row17503Orientation.signs box17503_14_gram266_run0 0 0 1 8 (176708850399454) false = box17503_14_gram266_left := by decide +kernel

private def box17503_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram266_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram266_right : Option (Grid 11) := box17503_14_gram266_rightRows.map Grid.ofRows
private theorem box17503_14_gram266_right_eq : splitChild? row17503Orientation.signs box17503_14_gram266_run0 0 0 1 8 (176708850399454) true = box17503_14_gram266_right := by decide +kernel

private def box17503_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram266_left.bind (run row17503Orientation.signs 4 0x90839381a0818031))).map Grid.toRows)
private def box17503_14_gram267_run0 : Option (Grid 11) := box17503_14_gram267_run0Rows.map Grid.ofRows
private theorem box17503_14_gram267_run0_eq : (box17503_14_gram266_left.bind (run row17503Orientation.signs 4 0x90839381a0818031)) = box17503_14_gram267_run0 := by decide +kernel

private theorem box17503_14_gram267_run : box17503_14_gram266_left.bind (run row17503Orientation.signs 4 0x90839381a0818031) = box17503_14_gram267_run0 :=
  box17503_14_gram267_run0_eq

private def box17503_14_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram267_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram267_left : Option (Grid 11) := box17503_14_gram267_leftRows.map Grid.ofRows
private theorem box17503_14_gram267_left_eq : splitChild? row17503Orientation.signs box17503_14_gram267_run0 0 0 1 10 (65054350993799) false = box17503_14_gram267_left := by decide +kernel

private def box17503_14_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram267_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram267_right : Option (Grid 11) := box17503_14_gram267_rightRows.map Grid.ofRows
private theorem box17503_14_gram267_right_eq : splitChild? row17503Orientation.signs box17503_14_gram267_run0 0 0 1 10 (65054350993799) true = box17503_14_gram267_right := by decide +kernel

private def box17503_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram267_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1))).map Grid.toRows)
private def box17503_14_gram268_run0 : Option (Grid 11) := box17503_14_gram268_run0Rows.map Grid.ofRows
private theorem box17503_14_gram268_run0_eq : (box17503_14_gram267_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1)) = box17503_14_gram268_run0 := by decide +kernel

private theorem box17503_14_gram268_run : box17503_14_gram267_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1) = box17503_14_gram268_run0 :=
  box17503_14_gram268_run0_eq

private def box17503_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram268_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram268_left : Option (Grid 11) := box17503_14_gram268_leftRows.map Grid.ofRows
private theorem box17503_14_gram268_left_eq : splitChild? row17503Orientation.signs box17503_14_gram268_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram268_left := by decide +kernel

private def box17503_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram268_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram268_right : Option (Grid 11) := box17503_14_gram268_rightRows.map Grid.ofRows
private theorem box17503_14_gram268_right_eq : splitChild? row17503Orientation.signs box17503_14_gram268_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram268_right := by decide +kernel

private def box17503_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram268_left.bind (run row17503Orientation.signs 7 0x90a1a0414031a980438187a184a1))).map Grid.toRows)
private def box17503_14_gram269_run0 : Option (Grid 11) := box17503_14_gram269_run0Rows.map Grid.ofRows
private theorem box17503_14_gram269_run0_eq : (box17503_14_gram268_left.bind (run row17503Orientation.signs 7 0x90a1a0414031a980438187a184a1)) = box17503_14_gram269_run0 := by decide +kernel

private theorem box17503_14_gram269_run : box17503_14_gram268_left.bind (run row17503Orientation.signs 7 0x90a1a0414031a980438187a184a1) = box17503_14_gram269_run0 :=
  box17503_14_gram269_run0_eq

private def box17503_14_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram269_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram269_left : Option (Grid 11) := box17503_14_gram269_leftRows.map Grid.ofRows
private theorem box17503_14_gram269_left_eq : splitChild? row17503Orientation.signs box17503_14_gram269_run0 0 0 1 8 (164730420639040) false = box17503_14_gram269_left := by decide +kernel

private def box17503_14_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram269_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram269_right : Option (Grid 11) := box17503_14_gram269_rightRows.map Grid.ofRows
private theorem box17503_14_gram269_right_eq : splitChild? row17503Orientation.signs box17503_14_gram269_run0 0 0 1 8 (164730420639040) true = box17503_14_gram269_right := by decide +kernel

private def box17503_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram269_left.bind (run row17503Orientation.signs 8 0x715275a172a121a051a8729697a192a1a251a041403121a0a980512051a850a8918471834381a08190818031))).map Grid.toRows)
private def box17503_14_gram270_run0 : Option (Grid 11) := box17503_14_gram270_run0Rows.map Grid.ofRows
private theorem box17503_14_gram270_run0_eq : (box17503_14_gram269_left.bind (run row17503Orientation.signs 8 0x715275a172a121a051a8729697a192a1a251a041403121a0a980512051a850a8918471834381a08190818031)) = box17503_14_gram270_run0 := by decide +kernel

private def box17503_14_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram270_run0.bind (run row17503Orientation.signs 8 0x715275a172a121a051a8729697a192a1a251a041403121a0a9805120))).map Grid.toRows)
private def box17503_14_gram270_run8 : Option (Grid 11) := box17503_14_gram270_run8Rows.map Grid.ofRows
private theorem box17503_14_gram270_run8_eq : (box17503_14_gram270_run0.bind (run row17503Orientation.signs 8 0x715275a172a121a051a8729697a192a1a251a041403121a0a9805120)) = box17503_14_gram270_run8 := by decide +kernel

private def box17503_14_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram270_run8.bind (run row17503Orientation.signs 6 0x715275a172a121a051a87296))).map Grid.toRows)
private def box17503_14_gram270_run16 : Option (Grid 11) := box17503_14_gram270_run16Rows.map Grid.ofRows
private theorem box17503_14_gram270_run16_eq : (box17503_14_gram270_run8.bind (run row17503Orientation.signs 6 0x715275a172a121a051a87296)) = box17503_14_gram270_run16 := by decide +kernel

private theorem box17503_14_gram270_run : box17503_14_gram269_left.bind (run row17503Orientation.signs 22 0x715275a172a121a051a8729697a192a1a251a041403121a0a980512051a850a8918471834381a08190818031) = box17503_14_gram270_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x715275a172a121a051a8729697a192a1a251a041403121a0a980512051a850a8918471834381a08190818031 box17503_14_gram270_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x715275a172a121a051a8729697a192a1a251a041403121a0a9805120 box17503_14_gram270_run8_eq (box17503_14_gram270_run16_eq))

def box17503_14_gram270 : Tree 11 := .close 22 0x715275a172a121a051a8729697a192a1a251a041403121a0a980512051a850a8918471834381a08190818031
private theorem box17503_14_gram270_checked : box17503_14_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram269_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram270_run (by decide +kernel)

private def box17503_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram269_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a89084718387a1a081408184318031))).map Grid.toRows)
private def box17503_14_gram271_run0 : Option (Grid 11) := box17503_14_gram271_run0Rows.map Grid.ofRows
private theorem box17503_14_gram271_run0_eq : (box17503_14_gram269_right.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a850a89084718387a1a081408184318031)) = box17503_14_gram271_run0 := by decide +kernel

private def box17503_14_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram271_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a8))).map Grid.toRows)
private def box17503_14_gram271_run8 : Option (Grid 11) := box17503_14_gram271_run8Rows.map Grid.ofRows
private theorem box17503_14_gram271_run8_eq : (box17503_14_gram271_run0.bind (run row17503Orientation.signs 8 0x21a77296927697a192a172a1a25121a0a980512051a8)) = box17503_14_gram271_run8 := by decide +kernel

private def box17503_14_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram271_run8.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_14_gram271_run16 : Option (Grid 11) := box17503_14_gram271_run16Rows.map Grid.ofRows
private theorem box17503_14_gram271_run16_eq : (box17503_14_gram271_run8.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_14_gram271_run16 := by decide +kernel

private theorem box17503_14_gram271_run : box17503_14_gram269_right.bind (run row17503Orientation.signs 19 0x21a77296927697a192a172a1a25121a0a980512051a850a89084718387a1a081408184318031) = box17503_14_gram271_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296927697a192a172a1a25121a0a980512051a850a89084718387a1a081408184318031 box17503_14_gram271_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296927697a192a172a1a25121a0a980512051a8 box17503_14_gram271_run8_eq (box17503_14_gram271_run16_eq))

def box17503_14_gram271 : Tree 11 := .close 19 0x21a77296927697a192a172a1a25121a0a980512051a850a89084718387a1a081408184318031
private theorem box17503_14_gram271_checked : box17503_14_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram269_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram271_run (by decide +kernel)

def box17503_14_gram269 : Tree 11 := .split 7 0x90a1a0414031a980438187a184a1 1 8 (164730420639040) box17503_14_gram270 box17503_14_gram271
private theorem box17503_14_gram269_checked : box17503_14_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram268_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram269_run box17503_14_gram269_left_eq box17503_14_gram269_right_eq box17503_14_gram270_checked box17503_14_gram271_checked

private def box17503_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram268_right.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980))).map Grid.toRows)
private def box17503_14_gram272_run0 : Option (Grid 11) := box17503_14_gram272_run0Rows.map Grid.ofRows
private theorem box17503_14_gram272_run0_eq : (box17503_14_gram268_right.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980)) = box17503_14_gram272_run0 := by decide +kernel

private theorem box17503_14_gram272_run : box17503_14_gram268_right.bind (run row17503Orientation.signs 6 0x90a1a98090a1a98090a1a980) = box17503_14_gram272_run0 :=
  box17503_14_gram272_run0_eq

private def box17503_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram272_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram272_left : Option (Grid 11) := box17503_14_gram272_leftRows.map Grid.ofRows
private theorem box17503_14_gram272_left_eq : splitChild? row17503Orientation.signs box17503_14_gram272_run0 0 0 1 8 (164730420639040) false = box17503_14_gram272_left := by decide +kernel

private def box17503_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram272_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram272_right : Option (Grid 11) := box17503_14_gram272_rightRows.map Grid.ofRows
private theorem box17503_14_gram272_right_eq : splitChild? row17503Orientation.signs box17503_14_gram272_run0 0 0 1 8 (164730420639040) true = box17503_14_gram272_right := by decide +kernel

private def box17503_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram272_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28582a0a08190818031))).map Grid.toRows)
private def box17503_14_gram273_run0 : Option (Grid 11) := box17503_14_gram273_run0Rows.map Grid.ofRows
private theorem box17503_14_gram273_run0_eq : (box17503_14_gram272_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28582a0a08190818031)) = box17503_14_gram273_run0 := by decide +kernel

private def box17503_14_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram273_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_14_gram273_run8 : Option (Grid 11) := box17503_14_gram273_run8Rows.map Grid.ofRows
private theorem box17503_14_gram273_run8_eq : (box17503_14_gram273_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_14_gram273_run8 := by decide +kernel

private theorem box17503_14_gram273_run : box17503_14_gram272_left.bind (run row17503Orientation.signs 11 0x927697a192a172a121a0a980a28582a0a08190818031) = box17503_14_gram273_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a121a0a980a28582a0a08190818031 box17503_14_gram273_run0_eq (box17503_14_gram273_run8_eq)

def box17503_14_gram273 : Tree 11 := .close 11 0x927697a192a172a121a0a980a28582a0a08190818031
private theorem box17503_14_gram273_checked : box17503_14_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram272_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram273_run (by decide +kernel)

private def box17503_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram272_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a850a8918484a14381a081908184318031))).map Grid.toRows)
private def box17503_14_gram274_run0 : Option (Grid 11) := box17503_14_gram274_run0Rows.map Grid.ofRows
private theorem box17503_14_gram274_run0_eq : (box17503_14_gram272_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a850a8918484a14381a081908184318031)) = box17503_14_gram274_run0 := by decide +kernel

private def box17503_14_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram274_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a8))).map Grid.toRows)
private def box17503_14_gram274_run8 : Option (Grid 11) := box17503_14_gram274_run8Rows.map Grid.ofRows
private theorem box17503_14_gram274_run8_eq : (box17503_14_gram274_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a8)) = box17503_14_gram274_run8 := by decide +kernel

private def box17503_14_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram274_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a1))).map Grid.toRows)
private def box17503_14_gram274_run16 : Option (Grid 11) := box17503_14_gram274_run16Rows.map Grid.ofRows
private theorem box17503_14_gram274_run16_eq : (box17503_14_gram274_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a1)) = box17503_14_gram274_run16 := by decide +kernel

private def box17503_14_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram274_run16.bind (run row17503Orientation.signs 7 0x219821a77296927682a597a192a1))).map Grid.toRows)
private def box17503_14_gram274_run24 : Option (Grid 11) := box17503_14_gram274_run24Rows.map Grid.ofRows
private theorem box17503_14_gram274_run24_eq : (box17503_14_gram274_run16.bind (run row17503Orientation.signs 7 0x219821a77296927682a597a192a1)) = box17503_14_gram274_run24 := by decide +kernel

private theorem box17503_14_gram274_run : box17503_14_gram272_right.bind (run row17503Orientation.signs 31 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a850a8918484a14381a081908184318031) = box17503_14_gram274_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a850a8918484a14381a081908184318031 box17503_14_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a8 box17503_14_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a1 box17503_14_gram274_run16_eq (box17503_14_gram274_run24_eq)))

def box17503_14_gram274 : Tree 11 := .close 31 0x219821a77296927682a597a192a172a1a271a25121a0a98051a8729697a192a1a251a041403121a0a980512051a850a8918484a14381a081908184318031
private theorem box17503_14_gram274_checked : box17503_14_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram272_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram274_run (by decide +kernel)

def box17503_14_gram272 : Tree 11 := .split 6 0x90a1a98090a1a98090a1a980 1 8 (164730420639040) box17503_14_gram273 box17503_14_gram274
private theorem box17503_14_gram272_checked : box17503_14_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram268_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram272_run box17503_14_gram272_left_eq box17503_14_gram272_right_eq box17503_14_gram273_checked box17503_14_gram274_checked

def box17503_14_gram268 : Tree 11 := .split 5 0xa04140314381918484a1 8 10 (-163680793849423) box17503_14_gram269 box17503_14_gram272
private theorem box17503_14_gram268_checked : box17503_14_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram267_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram268_run box17503_14_gram268_left_eq box17503_14_gram268_right_eq box17503_14_gram269_checked box17503_14_gram272_checked

private def box17503_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram267_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram275_run0 : Option (Grid 11) := box17503_14_gram275_run0Rows.map Grid.ofRows
private theorem box17503_14_gram275_run0_eq : (box17503_14_gram267_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram275_run0 := by decide +kernel

private theorem box17503_14_gram275_run : box17503_14_gram267_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram275_run0 :=
  box17503_14_gram275_run0_eq

private def box17503_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram275_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram275_left : Option (Grid 11) := box17503_14_gram275_leftRows.map Grid.ofRows
private theorem box17503_14_gram275_left_eq : splitChild? row17503Orientation.signs box17503_14_gram275_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram275_left := by decide +kernel

private def box17503_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram275_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram275_right : Option (Grid 11) := box17503_14_gram275_rightRows.map Grid.ofRows
private theorem box17503_14_gram275_right_eq : splitChild? row17503Orientation.signs box17503_14_gram275_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram275_right := by decide +kernel

private def box17503_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram275_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a94121a091a87483718387a184a140a1a081))).map Grid.toRows)
private def box17503_14_gram276_run0 : Option (Grid 11) := box17503_14_gram276_run0Rows.map Grid.ofRows
private theorem box17503_14_gram276_run0_eq : (box17503_14_gram275_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a94121a091a87483718387a184a140a1a081)) = box17503_14_gram276_run0 := by decide +kernel

private def box17503_14_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a941))).map Grid.toRows)
private def box17503_14_gram276_run8 : Option (Grid 11) := box17503_14_gram276_run8Rows.map Grid.ofRows
private theorem box17503_14_gram276_run8_eq : (box17503_14_gram276_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a941)) = box17503_14_gram276_run8 := by decide +kernel

private def box17503_14_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a07296))).map Grid.toRows)
private def box17503_14_gram276_run16 : Option (Grid 11) := box17503_14_gram276_run16Rows.map Grid.ofRows
private theorem box17503_14_gram276_run16_eq : (box17503_14_gram276_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a07296)) = box17503_14_gram276_run16 := by decide +kernel

private def box17503_14_gram276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a2717296))).map Grid.toRows)
private def box17503_14_gram276_run24 : Option (Grid 11) := box17503_14_gram276_run24Rows.map Grid.ofRows
private theorem box17503_14_gram276_run24_eq : (box17503_14_gram276_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a2717296)) = box17503_14_gram276_run24 := by decide +kernel

private def box17503_14_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a285))).map Grid.toRows)
private def box17503_14_gram276_run32 : Option (Grid 11) := box17503_14_gram276_run32Rows.map Grid.ofRows
private theorem box17503_14_gram276_run32_eq : (box17503_14_gram276_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a285)) = box17503_14_gram276_run32 := by decide +kernel

private def box17503_14_gram276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a24142802180321072964276))).map Grid.toRows)
private def box17503_14_gram276_run40 : Option (Grid 11) := box17503_14_gram276_run40Rows.map Grid.ofRows
private theorem box17503_14_gram276_run40_eq : (box17503_14_gram276_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a1a271a24142802180321072964276)) = box17503_14_gram276_run40 := by decide +kernel

private def box17503_14_gram276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram276_run40.bind (run row17503Orientation.signs 7 0x21a921a772969276a285824392a1))).map Grid.toRows)
private def box17503_14_gram276_run48 : Option (Grid 11) := box17503_14_gram276_run48Rows.map Grid.ofRows
private theorem box17503_14_gram276_run48_eq : (box17503_14_gram276_run40.bind (run row17503Orientation.signs 7 0x21a921a772969276a285824392a1)) = box17503_14_gram276_run48 := by decide +kernel

private theorem box17503_14_gram276_run : box17503_14_gram275_left.bind (run row17503Orientation.signs 55 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a94121a091a87483718387a184a140a1a081) = box17503_14_gram276_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a94121a091a87483718387a184a140a1a081 box17503_14_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a941 box17503_14_gram276_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a07296 box17503_14_gram276_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a2717296 box17503_14_gram276_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a285 box17503_14_gram276_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a285824392a172a1a271a24142802180321072964276 box17503_14_gram276_run40_eq (box17503_14_gram276_run48_eq))))))

def box17503_14_gram276 : Tree 11 := .close 55 0x21a921a772969276a285824392a172a1a271a2414280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a285a271729682a592a1a271729692a1a27121a0729692a1a041403164a997a174a14381a94121a091a87483718387a184a140a1a081
private theorem box17503_14_gram276_checked : box17503_14_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram276_run (by decide +kernel)

private def box17503_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram275_right.bind (run row17503Orientation.signs 3 0x90a1a94191a8))).map Grid.toRows)
private def box17503_14_gram277_run0 : Option (Grid 11) := box17503_14_gram277_run0Rows.map Grid.ofRows
private theorem box17503_14_gram277_run0_eq : (box17503_14_gram275_right.bind (run row17503Orientation.signs 3 0x90a1a94191a8)) = box17503_14_gram277_run0 := by decide +kernel

private theorem box17503_14_gram277_run : box17503_14_gram275_right.bind (run row17503Orientation.signs 3 0x90a1a94191a8) = box17503_14_gram277_run0 :=
  box17503_14_gram277_run0_eq

private def box17503_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram277_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram277_left : Option (Grid 11) := box17503_14_gram277_leftRows.map Grid.ofRows
private theorem box17503_14_gram277_left_eq : splitChild? row17503Orientation.signs box17503_14_gram277_run0 0 0 1 8 (164730420639040) false = box17503_14_gram277_left := by decide +kernel

private def box17503_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram277_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram277_right : Option (Grid 11) := box17503_14_gram277_rightRows.map Grid.ofRows
private theorem box17503_14_gram277_right_eq : splitChild? row17503Orientation.signs box17503_14_gram277_run0 0 0 1 8 (164730420639040) true = box17503_14_gram277_right := by decide +kernel

private def box17503_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram277_left.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a121a0a980512050a89381a08190818031))).map Grid.toRows)
private def box17503_14_gram278_run0 : Option (Grid 11) := box17503_14_gram278_run0Rows.map Grid.ofRows
private theorem box17503_14_gram278_run0_eq : (box17503_14_gram277_left.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a121a0a980512050a89381a08190818031)) = box17503_14_gram278_run0 := by decide +kernel

private def box17503_14_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram278_run0.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a1))).map Grid.toRows)
private def box17503_14_gram278_run8 : Option (Grid 11) := box17503_14_gram278_run8Rows.map Grid.ofRows
private theorem box17503_14_gram278_run8_eq : (box17503_14_gram278_run0.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a1)) = box17503_14_gram278_run8 := by decide +kernel

private def box17503_14_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram278_run8.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a2103210))).map Grid.toRows)
private def box17503_14_gram278_run16 : Option (Grid 11) := box17503_14_gram278_run16Rows.map Grid.ofRows
private theorem box17503_14_gram278_run16_eq : (box17503_14_gram278_run8.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a2103210)) = box17503_14_gram278_run16 := by decide +kernel

private def box17503_14_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram278_run16.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a1))).map Grid.toRows)
private def box17503_14_gram278_run24 : Option (Grid 11) := box17503_14_gram278_run24Rows.map Grid.ofRows
private theorem box17503_14_gram278_run24_eq : (box17503_14_gram278_run16.bind (run row17503Orientation.signs 8 0x907390a270929762a0529342703292a172a1)) = box17503_14_gram278_run24 := by decide +kernel

private def box17503_14_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram278_run24.bind (run row17503Orientation.signs 1 0x9073))).map Grid.toRows)
private def box17503_14_gram278_run32 : Option (Grid 11) := box17503_14_gram278_run32Rows.map Grid.ofRows
private theorem box17503_14_gram278_run32_eq : (box17503_14_gram278_run24.bind (run row17503Orientation.signs 1 0x9073)) = box17503_14_gram278_run32 := by decide +kernel

private theorem box17503_14_gram278_run : box17503_14_gram277_left.bind (run row17503Orientation.signs 33 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a121a0a980512050a89381a08190818031) = box17503_14_gram278_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a121a0a980512050a89381a08190818031 box17503_14_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a1 box17503_14_gram278_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a2103210 box17503_14_gram278_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x907390a270929762a0529342703292a172a1 box17503_14_gram278_run24_eq (box17503_14_gram278_run32_eq))))

def box17503_14_gram278 : Tree 11 := .close 33 0x907390a270929762a0529342703292a172a142a1a271a25142a021a05120a210321021a97296927692a172a1a25151a897a121a0a980512050a89381a08190818031
private theorem box17503_14_gram278_checked : box17503_14_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram277_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram278_run (by decide +kernel)

private def box17503_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram277_right.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a8718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram279_run0 : Option (Grid 11) := box17503_14_gram279_run0Rows.map Grid.ofRows
private theorem box17503_14_gram279_run0_eq : (box17503_14_gram277_right.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a8718387a184a140a1a3814381a08184318031)) = box17503_14_gram279_run0 := by decide +kernel

private def box17503_14_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram279_run0.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a87183))).map Grid.toRows)
private def box17503_14_gram279_run8 : Option (Grid 11) := box17503_14_gram279_run8Rows.map Grid.ofRows
private theorem box17503_14_gram279_run8_eq : (box17503_14_gram279_run0.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a87183)) = box17503_14_gram279_run8 := by decide +kernel

private def box17503_14_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram279_run8.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381))).map Grid.toRows)
private def box17503_14_gram279_run16 : Option (Grid 11) := box17503_14_gram279_run16Rows.map Grid.ofRows
private theorem box17503_14_gram279_run16_eq : (box17503_14_gram279_run8.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381)) = box17503_14_gram279_run16 := by decide +kernel

private def box17503_14_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram279_run16.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a0))).map Grid.toRows)
private def box17503_14_gram279_run24 : Option (Grid 11) := box17503_14_gram279_run24Rows.map Grid.ofRows
private theorem box17503_14_gram279_run24_eq : (box17503_14_gram279_run16.bind (run row17503Orientation.signs 8 0x8230321032a821a7729682a5a285824392a142a1a271a25142a0)) = box17503_14_gram279_run24 := by decide +kernel

private def box17503_14_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram279_run24.bind (run row17503Orientation.signs 5 0x8230321032a821a77296))).map Grid.toRows)
private def box17503_14_gram279_run32 : Option (Grid 11) := box17503_14_gram279_run32Rows.map Grid.ofRows
private theorem box17503_14_gram279_run32_eq : (box17503_14_gram279_run24.bind (run row17503Orientation.signs 5 0x8230321032a821a77296)) = box17503_14_gram279_run32 := by decide +kernel

private theorem box17503_14_gram279_run : box17503_14_gram277_right.bind (run row17503Orientation.signs 37 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a8718387a184a140a1a3814381a08184318031) = box17503_14_gram279_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a8718387a184a140a1a3814381a08184318031 box17503_14_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a87183 box17503_14_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381 box17503_14_gram279_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8230321032a821a7729682a5a285824392a142a1a271a25142a0 box17503_14_gram279_run24_eq (box17503_14_gram279_run32_eq))))

def box17503_14_gram279 : Tree 11 := .close 37 0x8230321032a821a7729682a5a285824392a142a1a271a25142a021a05120321050a8729697a192a14381a941a341a041403121a091a851a8718387a184a140a1a3814381a08184318031
private theorem box17503_14_gram279_checked : box17503_14_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram279_run (by decide +kernel)

def box17503_14_gram277 : Tree 11 := .split 3 0x90a1a94191a8 1 8 (164730420639040) box17503_14_gram278 box17503_14_gram279
private theorem box17503_14_gram277_checked : box17503_14_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram277_run box17503_14_gram277_left_eq box17503_14_gram277_right_eq box17503_14_gram278_checked box17503_14_gram279_checked

def box17503_14_gram275 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-163680793849423) box17503_14_gram276 box17503_14_gram277
private theorem box17503_14_gram275_checked : box17503_14_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram267_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram275_run box17503_14_gram275_left_eq box17503_14_gram275_right_eq box17503_14_gram276_checked box17503_14_gram277_checked

def box17503_14_gram267 : Tree 11 := .split 4 0x90839381a0818031 1 10 (65054350993799) box17503_14_gram268 box17503_14_gram275
private theorem box17503_14_gram267_checked : box17503_14_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram266_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram267_run box17503_14_gram267_left_eq box17503_14_gram267_right_eq box17503_14_gram268_checked box17503_14_gram275_checked

private def box17503_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram266_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a884a14381a0818431))).map Grid.toRows)
private def box17503_14_gram280_run0 : Option (Grid 11) := box17503_14_gram280_run0Rows.map Grid.ofRows
private theorem box17503_14_gram280_run0_eq : (box17503_14_gram266_right.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a041403191a884a14381a0818431)) = box17503_14_gram280_run0 := by decide +kernel

private def box17503_14_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram280_run0.bind (run row17503Orientation.signs 4 0x3210a041403121a0))).map Grid.toRows)
private def box17503_14_gram280_run8 : Option (Grid 11) := box17503_14_gram280_run8Rows.map Grid.ofRows
private theorem box17503_14_gram280_run8_eq : (box17503_14_gram280_run0.bind (run row17503Orientation.signs 4 0x3210a041403121a0)) = box17503_14_gram280_run8 := by decide +kernel

private theorem box17503_14_gram280_run : box17503_14_gram266_right.bind (run row17503Orientation.signs 12 0x3210a041403121a04381a041403191a884a14381a0818431) = box17503_14_gram280_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x3210a041403121a04381a041403191a884a14381a0818431 box17503_14_gram280_run0_eq (box17503_14_gram280_run8_eq)

private def box17503_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram280_run8 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram280_left : Option (Grid 11) := box17503_14_gram280_leftRows.map Grid.ofRows
private theorem box17503_14_gram280_left_eq : splitChild? row17503Orientation.signs box17503_14_gram280_run8 0 0 1 10 (65054350993799) false = box17503_14_gram280_left := by decide +kernel

private def box17503_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram280_run8 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram280_right : Option (Grid 11) := box17503_14_gram280_rightRows.map Grid.ofRows
private theorem box17503_14_gram280_right_eq : splitChild? row17503Orientation.signs box17503_14_gram280_run8 0 0 1 10 (65054350993799) true = box17503_14_gram280_right := by decide +kernel

private def box17503_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram280_left.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_14_gram281_run0 : Option (Grid 11) := box17503_14_gram281_run0Rows.map Grid.ofRows
private theorem box17503_14_gram281_run0_eq : (box17503_14_gram280_left.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0)) = box17503_14_gram281_run0 := by decide +kernel

private def box17503_14_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram281_run0.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a285a271823121a0))).map Grid.toRows)
private def box17503_14_gram281_run8 : Option (Grid 11) := box17503_14_gram281_run8Rows.map Grid.ofRows
private theorem box17503_14_gram281_run8_eq : (box17503_14_gram281_run0.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a285a271823121a0)) = box17503_14_gram281_run8 := by decide +kernel

private def box17503_14_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram281_run8.bind (run row17503Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17503_14_gram281_run16 : Option (Grid 11) := box17503_14_gram281_run16Rows.map Grid.ofRows
private theorem box17503_14_gram281_run16_eq : (box17503_14_gram281_run8.bind (run row17503Orientation.signs 1 0x8132)) = box17503_14_gram281_run16 := by decide +kernel

private theorem box17503_14_gram281_run : box17503_14_gram280_left.bind (run row17503Orientation.signs 17 0x81323281213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0) = box17503_14_gram281_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x81323281213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0 box17503_14_gram281_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x81323281213032a882a5a285a271823121a0 box17503_14_gram281_run8_eq (box17503_14_gram281_run16_eq))

def box17503_14_gram281 : Tree 11 := .close 17 0x81323281213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0
private theorem box17503_14_gram281_checked : box17503_14_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram280_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram281_run (by decide +kernel)

private def box17503_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram280_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941a0418231403142a021a0431091a884a140a1a081))).map Grid.toRows)
private def box17503_14_gram282_run0 : Option (Grid 11) := box17503_14_gram282_run0Rows.map Grid.ofRows
private theorem box17503_14_gram282_run0_eq : (box17503_14_gram280_right.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941a0418231403142a021a0431091a884a140a1a081)) = box17503_14_gram282_run0 := by decide +kernel

private def box17503_14_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram282_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941a0418231))).map Grid.toRows)
private def box17503_14_gram282_run8 : Option (Grid 11) := box17503_14_gram282_run8Rows.map Grid.ofRows
private theorem box17503_14_gram282_run8_eq : (box17503_14_gram282_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a27121a032107296a28597a192a1a941a0418231)) = box17503_14_gram282_run8 := by decide +kernel

private def box17503_14_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram282_run8.bind (run row17503Orientation.signs 5 0xa285824342a1a27121a0))).map Grid.toRows)
private def box17503_14_gram282_run16 : Option (Grid 11) := box17503_14_gram282_run16Rows.map Grid.ofRows
private theorem box17503_14_gram282_run16_eq : (box17503_14_gram282_run8.bind (run row17503Orientation.signs 5 0xa285824342a1a27121a0)) = box17503_14_gram282_run16 := by decide +kernel

private theorem box17503_14_gram282_run : box17503_14_gram280_right.bind (run row17503Orientation.signs 21 0xa285824342a1a27121a032107296a28597a192a1a941a0418231403142a021a0431091a884a140a1a081) = box17503_14_gram282_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa285824342a1a27121a032107296a28597a192a1a941a0418231403142a021a0431091a884a140a1a081 box17503_14_gram282_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa285824342a1a27121a032107296a28597a192a1a941a0418231 box17503_14_gram282_run8_eq (box17503_14_gram282_run16_eq))

def box17503_14_gram282 : Tree 11 := .close 21 0xa285824342a1a27121a032107296a28597a192a1a941a0418231403142a021a0431091a884a140a1a081
private theorem box17503_14_gram282_checked : box17503_14_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram280_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram282_run (by decide +kernel)

def box17503_14_gram280 : Tree 11 := .split 12 0x3210a041403121a04381a041403191a884a14381a0818431 1 10 (65054350993799) box17503_14_gram281 box17503_14_gram282
private theorem box17503_14_gram280_checked : box17503_14_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram266_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram280_run box17503_14_gram280_left_eq box17503_14_gram280_right_eq box17503_14_gram281_checked box17503_14_gram282_checked

def box17503_14_gram266 : Tree 11 := .split 3 0xa28591a882a5 1 8 (176708850399454) box17503_14_gram267 box17503_14_gram280
private theorem box17503_14_gram266_checked : box17503_14_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram262_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram266_run box17503_14_gram266_left_eq box17503_14_gram266_right_eq box17503_14_gram267_checked box17503_14_gram280_checked

def box17503_14_gram262 : Tree 11 := .split 0 0x0 8 10 (-176009099206376) box17503_14_gram263 box17503_14_gram266
private theorem box17503_14_gram262_checked : box17503_14_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram261_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram262_run box17503_14_gram262_left_eq box17503_14_gram262_right_eq box17503_14_gram263_checked box17503_14_gram266_checked

private def box17503_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram261_right.bind (run row17503Orientation.signs 2 0x91a887a1))).map Grid.toRows)
private def box17503_14_gram283_run0 : Option (Grid 11) := box17503_14_gram283_run0Rows.map Grid.ofRows
private theorem box17503_14_gram283_run0_eq : (box17503_14_gram261_right.bind (run row17503Orientation.signs 2 0x91a887a1)) = box17503_14_gram283_run0 := by decide +kernel

private theorem box17503_14_gram283_run : box17503_14_gram261_right.bind (run row17503Orientation.signs 2 0x91a887a1) = box17503_14_gram283_run0 :=
  box17503_14_gram283_run0_eq

private def box17503_14_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram283_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram283_left : Option (Grid 11) := box17503_14_gram283_leftRows.map Grid.ofRows
private theorem box17503_14_gram283_left_eq : splitChild? row17503Orientation.signs box17503_14_gram283_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram283_left := by decide +kernel

private def box17503_14_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram283_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram283_right : Option (Grid 11) := box17503_14_gram283_rightRows.map Grid.ofRows
private theorem box17503_14_gram283_right_eq : splitChild? row17503Orientation.signs box17503_14_gram283_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram283_right := by decide +kernel

private def box17503_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram283_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram284_run0 : Option (Grid 11) := box17503_14_gram284_run0Rows.map Grid.ofRows
private theorem box17503_14_gram284_run0_eq : (box17503_14_gram283_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram284_run0 := by decide +kernel

private theorem box17503_14_gram284_run : box17503_14_gram283_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram284_run0 :=
  box17503_14_gram284_run0_eq

def box17503_14_gram284 : Tree 11 := .close 1 0x91a8
private theorem box17503_14_gram284_checked : box17503_14_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram283_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram284_run (by decide +kernel)

private theorem box17503_14_gram285_run : box17503_14_gram283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram283_right

private def box17503_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram283_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram285_left : Option (Grid 11) := box17503_14_gram285_leftRows.map Grid.ofRows
private theorem box17503_14_gram285_left_eq : splitChild? row17503Orientation.signs box17503_14_gram283_right 0 0 1 8 (176708850399454) false = box17503_14_gram285_left := by decide +kernel

private def box17503_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram283_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram285_right : Option (Grid 11) := box17503_14_gram285_rightRows.map Grid.ofRows
private theorem box17503_14_gram285_right_eq : splitChild? row17503Orientation.signs box17503_14_gram283_right 0 0 1 8 (176708850399454) true = box17503_14_gram285_right := by decide +kernel

private def box17503_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram285_left.bind (run row17503Orientation.signs 4 0x7483438184a18031))).map Grid.toRows)
private def box17503_14_gram286_run0 : Option (Grid 11) := box17503_14_gram286_run0Rows.map Grid.ofRows
private theorem box17503_14_gram286_run0_eq : (box17503_14_gram285_left.bind (run row17503Orientation.signs 4 0x7483438184a18031)) = box17503_14_gram286_run0 := by decide +kernel

private theorem box17503_14_gram286_run : box17503_14_gram285_left.bind (run row17503Orientation.signs 4 0x7483438184a18031) = box17503_14_gram286_run0 :=
  box17503_14_gram286_run0_eq

private def box17503_14_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram286_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram286_left : Option (Grid 11) := box17503_14_gram286_leftRows.map Grid.ofRows
private theorem box17503_14_gram286_left_eq : splitChild? row17503Orientation.signs box17503_14_gram286_run0 0 0 1 10 (89710961707705) false = box17503_14_gram286_left := by decide +kernel

private def box17503_14_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram286_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram286_right : Option (Grid 11) := box17503_14_gram286_rightRows.map Grid.ofRows
private theorem box17503_14_gram286_right_eq : splitChild? row17503Orientation.signs box17503_14_gram286_run0 0 0 1 10 (89710961707705) true = box17503_14_gram286_right := by decide +kernel

private def box17503_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram286_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram287_run0 : Option (Grid 11) := box17503_14_gram287_run0Rows.map Grid.ofRows
private theorem box17503_14_gram287_run0_eq : (box17503_14_gram286_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram287_run0 := by decide +kernel

private theorem box17503_14_gram287_run : box17503_14_gram286_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram287_run0 :=
  box17503_14_gram287_run0_eq

private def box17503_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram287_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram287_left : Option (Grid 11) := box17503_14_gram287_leftRows.map Grid.ofRows
private theorem box17503_14_gram287_left_eq : splitChild? row17503Orientation.signs box17503_14_gram287_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram287_left := by decide +kernel

private def box17503_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram287_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram287_right : Option (Grid 11) := box17503_14_gram287_rightRows.map Grid.ofRows
private theorem box17503_14_gram287_right_eq : splitChild? row17503Orientation.signs box17503_14_gram287_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram287_right := by decide +kernel

private def box17503_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram287_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a021a091a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram288_run0 : Option (Grid 11) := box17503_14_gram288_run0Rows.map Grid.ofRows
private theorem box17503_14_gram288_run0_eq : (box17503_14_gram287_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a021a091a8718387a184a140a1a381a081)) = box17503_14_gram288_run0 := by decide +kernel

private def box17503_14_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram288_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a0))).map Grid.toRows)
private def box17503_14_gram288_run8 : Option (Grid 11) := box17503_14_gram288_run8Rows.map Grid.ofRows
private theorem box17503_14_gram288_run8_eq : (box17503_14_gram288_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a0)) = box17503_14_gram288_run8 := by decide +kernel

private def box17503_14_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram288_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398))).map Grid.toRows)
private def box17503_14_gram288_run16 : Option (Grid 11) := box17503_14_gram288_run16Rows.map Grid.ofRows
private theorem box17503_14_gram288_run16_eq : (box17503_14_gram288_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398)) = box17503_14_gram288_run16 := by decide +kernel

private def box17503_14_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram288_run16.bind (run row17503Orientation.signs 7 0x21a77296a285824392a142802130))).map Grid.toRows)
private def box17503_14_gram288_run24 : Option (Grid 11) := box17503_14_gram288_run24Rows.map Grid.ofRows
private theorem box17503_14_gram288_run24_eq : (box17503_14_gram288_run16.bind (run row17503Orientation.signs 7 0x21a77296a285824392a142802130)) = box17503_14_gram288_run24 := by decide +kernel

private theorem box17503_14_gram288_run : box17503_14_gram287_left.bind (run row17503Orientation.signs 31 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a021a091a8718387a184a140a1a381a081) = box17503_14_gram288_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a021a091a8718387a184a140a1a381a081 box17503_14_gram288_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a0 box17503_14_gram288_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398 box17503_14_gram288_run16_eq (box17503_14_gram288_run24_eq)))

def box17503_14_gram288 : Tree 11 := .close 31 0x21a77296a285824392a14280213032a8427682a572a1a271321064a9a398729697a174a192a193814381a94142a021a091a8718387a184a140a1a381a081
private theorem box17503_14_gram288_checked : box17503_14_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram287_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram288_run (by decide +kernel)

private theorem box17503_14_gram289_run : box17503_14_gram287_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram287_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram287_right

private def box17503_14_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram287_right 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram289_left : Option (Grid 11) := box17503_14_gram289_leftRows.map Grid.ofRows
private theorem box17503_14_gram289_left_eq : splitChild? row17503Orientation.signs box17503_14_gram287_right 0 0 1 8 (164730420639040) false = box17503_14_gram289_left := by decide +kernel

private def box17503_14_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram287_right 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram289_right : Option (Grid 11) := box17503_14_gram289_rightRows.map Grid.ofRows
private theorem box17503_14_gram289_right_eq : splitChild? row17503Orientation.signs box17503_14_gram287_right 0 0 1 8 (164730420639040) true = box17503_14_gram289_right := by decide +kernel

private def box17503_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram289_left.bind (run row17503Orientation.signs 8 0x321075a1a341a041403121a0512050a84381a041403151a8718384a14381a0818031))).map Grid.toRows)
private def box17503_14_gram290_run0 : Option (Grid 11) := box17503_14_gram290_run0Rows.map Grid.ofRows
private theorem box17503_14_gram290_run0_eq : (box17503_14_gram289_left.bind (run row17503Orientation.signs 8 0x321075a1a341a041403121a0512050a84381a041403151a8718384a14381a0818031)) = box17503_14_gram290_run0 := by decide +kernel

private def box17503_14_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram290_run0.bind (run row17503Orientation.signs 8 0x321075a1a341a041403121a0512050a84381))).map Grid.toRows)
private def box17503_14_gram290_run8 : Option (Grid 11) := box17503_14_gram290_run8Rows.map Grid.ofRows
private theorem box17503_14_gram290_run8_eq : (box17503_14_gram290_run0.bind (run row17503Orientation.signs 8 0x321075a1a341a041403121a0512050a84381)) = box17503_14_gram290_run8 := by decide +kernel

private def box17503_14_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram290_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram290_run16 : Option (Grid 11) := box17503_14_gram290_run16Rows.map Grid.ofRows
private theorem box17503_14_gram290_run16_eq : (box17503_14_gram290_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram290_run16 := by decide +kernel

private theorem box17503_14_gram290_run : box17503_14_gram289_left.bind (run row17503Orientation.signs 17 0x321075a1a341a041403121a0512050a84381a041403151a8718384a14381a0818031) = box17503_14_gram290_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321075a1a341a041403121a0512050a84381a041403151a8718384a14381a0818031 box17503_14_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321075a1a341a041403121a0512050a84381 box17503_14_gram290_run8_eq (box17503_14_gram290_run16_eq))

private def box17503_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram290_run16 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram290_left : Option (Grid 11) := box17503_14_gram290_leftRows.map Grid.ofRows
private theorem box17503_14_gram290_left_eq : splitChild? row17503Orientation.signs box17503_14_gram290_run16 0 0 1 10 (83546809029228) false = box17503_14_gram290_left := by decide +kernel

private def box17503_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram290_run16 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram290_right : Option (Grid 11) := box17503_14_gram290_rightRows.map Grid.ofRows
private theorem box17503_14_gram290_right_eq : splitChild? row17503Orientation.signs box17503_14_gram290_run16 0 0 1 10 (83546809029228) true = box17503_14_gram290_right := by decide +kernel

private def box17503_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram290_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a07296a28597a184a192a1a941a041823121a0))).map Grid.toRows)
private def box17503_14_gram291_run0 : Option (Grid 11) := box17503_14_gram291_run0Rows.map Grid.ofRows
private theorem box17503_14_gram291_run0_eq : (box17503_14_gram290_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a07296a28597a184a192a1a941a041823121a0)) = box17503_14_gram291_run0 := by decide +kernel

private def box17503_14_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram291_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a07296))).map Grid.toRows)
private def box17503_14_gram291_run8 : Option (Grid 11) := box17503_14_gram291_run8Rows.map Grid.ofRows
private theorem box17503_14_gram291_run8_eq : (box17503_14_gram291_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a07296)) = box17503_14_gram291_run8 := by decide +kernel

private def box17503_14_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram291_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_14_gram291_run16 : Option (Grid 11) := box17503_14_gram291_run16Rows.map Grid.ofRows
private theorem box17503_14_gram291_run16_eq : (box17503_14_gram291_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_14_gram291_run16 := by decide +kernel

private theorem box17503_14_gram291_run : box17503_14_gram290_left.bind (run row17503Orientation.signs 18 0x21a77296a285824392a142a1a27142a021a07296a28597a184a192a1a941a041823121a0) = box17503_14_gram291_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824392a142a1a27142a021a07296a28597a184a192a1a941a041823121a0 box17503_14_gram291_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824392a142a1a27142a021a07296 box17503_14_gram291_run8_eq (box17503_14_gram291_run16_eq))

def box17503_14_gram291 : Tree 11 := .close 18 0x21a77296a285824392a142a1a27142a021a07296a28597a184a192a1a941a041823121a0
private theorem box17503_14_gram291_checked : box17503_14_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram290_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram291_run (by decide +kernel)

private def box17503_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram290_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a87296718397a187a184a192a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram292_run0 : Option (Grid 11) := box17503_14_gram292_run0Rows.map Grid.ofRows
private theorem box17503_14_gram292_run0_eq : (box17503_14_gram290_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a87296718397a187a184a192a140a1a381a081a941)) = box17503_14_gram292_run0 := by decide +kernel

private def box17503_14_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram292_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a872967183))).map Grid.toRows)
private def box17503_14_gram292_run8 : Option (Grid 11) := box17503_14_gram292_run8Rows.map Grid.ofRows
private theorem box17503_14_gram292_run8_eq : (box17503_14_gram292_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a872967183)) = box17503_14_gram292_run8 := by decide +kernel

private def box17503_14_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram292_run8.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a941))).map Grid.toRows)
private def box17503_14_gram292_run16 : Option (Grid 11) := box17503_14_gram292_run16Rows.map Grid.ofRows
private theorem box17503_14_gram292_run16_eq : (box17503_14_gram292_run8.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a941)) = box17503_14_gram292_run16 := by decide +kernel

private def box17503_14_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram292_run16.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a2858243))).map Grid.toRows)
private def box17503_14_gram292_run24 : Option (Grid 11) := box17503_14_gram292_run24Rows.map Grid.ofRows
private theorem box17503_14_gram292_run24_eq : (box17503_14_gram292_run16.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a7729682a5a2858243)) = box17503_14_gram292_run24 := by decide +kernel

private def box17503_14_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram292_run24.bind (run row17503Orientation.signs 3 0xa852a2718231))).map Grid.toRows)
private def box17503_14_gram292_run32 : Option (Grid 11) := box17503_14_gram292_run32Rows.map Grid.ofRows
private theorem box17503_14_gram292_run32_eq : (box17503_14_gram292_run24.bind (run row17503Orientation.signs 3 0xa852a2718231)) = box17503_14_gram292_run32 := by decide +kernel

private theorem box17503_14_gram292_run : box17503_14_gram290_right.bind (run row17503Orientation.signs 35 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a87296718397a187a184a192a140a1a381a081a941) = box17503_14_gram292_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a87296718397a187a184a192a140a1a381a081a941 box17503_14_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a872967183 box17503_14_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a941 box17503_14_gram292_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27182312130321032a821a7729682a5a2858243 box17503_14_gram292_run24_eq (box17503_14_gram292_run32_eq))))

def box17503_14_gram292 : Tree 11 := .close 35 0xa852a27182312130321032a821a7729682a5a285824397a192a142a14381a271a2517251a94142a021a0512091a851a850a87296718397a187a184a192a140a1a381a081a941
private theorem box17503_14_gram292_checked : box17503_14_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram290_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram292_run (by decide +kernel)

def box17503_14_gram290 : Tree 11 := .split 17 0x321075a1a341a041403121a0512050a84381a041403151a8718384a14381a0818031 1 10 (83546809029228) box17503_14_gram291 box17503_14_gram292
private theorem box17503_14_gram290_checked : box17503_14_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram290_run box17503_14_gram290_left_eq box17503_14_gram290_right_eq box17503_14_gram291_checked box17503_14_gram292_checked

private def box17503_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram289_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031))).map Grid.toRows)
private def box17503_14_gram293_run0 : Option (Grid 11) := box17503_14_gram293_run0Rows.map Grid.ofRows
private theorem box17503_14_gram293_run0_eq : (box17503_14_gram289_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031)) = box17503_14_gram293_run0 := by decide +kernel

private def box17503_14_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram293_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0))).map Grid.toRows)
private def box17503_14_gram293_run8 : Option (Grid 11) := box17503_14_gram293_run8Rows.map Grid.ofRows
private theorem box17503_14_gram293_run8_eq : (box17503_14_gram293_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0)) = box17503_14_gram293_run8 := by decide +kernel

private def box17503_14_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram293_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210))).map Grid.toRows)
private def box17503_14_gram293_run16 : Option (Grid 11) := box17503_14_gram293_run16Rows.map Grid.ofRows
private theorem box17503_14_gram293_run16_eq : (box17503_14_gram293_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27142a021a03210)) = box17503_14_gram293_run16 := by decide +kernel

private def box17503_14_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram293_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_14_gram293_run24 : Option (Grid 11) := box17503_14_gram293_run24Rows.map Grid.ofRows
private theorem box17503_14_gram293_run24_eq : (box17503_14_gram293_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_14_gram293_run24 := by decide +kernel

private theorem box17503_14_gram293_run : box17503_14_gram289_right.bind (run row17503Orientation.signs 26 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031) = box17503_14_gram293_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031 box17503_14_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a0 box17503_14_gram293_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824392a142a1a27142a021a03210 box17503_14_gram293_run16_eq (box17503_14_gram293_run24_eq)))

def box17503_14_gram293 : Tree 11 := .close 26 0x21a77296a285824392a142a1a27142a021a03210729697a192a14381a941a041403121a091a8718387a184a14381a08184318031
private theorem box17503_14_gram293_checked : box17503_14_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram289_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram293_run (by decide +kernel)

def box17503_14_gram289 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram290 box17503_14_gram293
private theorem box17503_14_gram289_checked : box17503_14_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram287_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram289_run box17503_14_gram289_left_eq box17503_14_gram289_right_eq box17503_14_gram290_checked box17503_14_gram293_checked

def box17503_14_gram287 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-163680793849423) box17503_14_gram288 box17503_14_gram289
private theorem box17503_14_gram287_checked : box17503_14_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram286_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram287_run box17503_14_gram287_left_eq box17503_14_gram287_right_eq box17503_14_gram288_checked box17503_14_gram289_checked

private def box17503_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram286_right.bind (run row17503Orientation.signs 8 0xa041403164a94381a94191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram294_run0 : Option (Grid 11) := box17503_14_gram294_run0Rows.map Grid.ofRows
private theorem box17503_14_gram294_run0_eq : (box17503_14_gram286_right.bind (run row17503Orientation.signs 8 0xa041403164a94381a94191a891a4718387a184a1a081)) = box17503_14_gram294_run0 := by decide +kernel

private def box17503_14_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram294_run0.bind (run row17503Orientation.signs 3 0xa041403164a9))).map Grid.toRows)
private def box17503_14_gram294_run8 : Option (Grid 11) := box17503_14_gram294_run8Rows.map Grid.ofRows
private theorem box17503_14_gram294_run8_eq : (box17503_14_gram294_run0.bind (run row17503Orientation.signs 3 0xa041403164a9)) = box17503_14_gram294_run8 := by decide +kernel

private theorem box17503_14_gram294_run : box17503_14_gram286_right.bind (run row17503Orientation.signs 11 0xa041403164a94381a94191a891a4718387a184a1a081) = box17503_14_gram294_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403164a94381a94191a891a4718387a184a1a081 box17503_14_gram294_run0_eq (box17503_14_gram294_run8_eq)

private def box17503_14_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram294_run8 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram294_left : Option (Grid 11) := box17503_14_gram294_leftRows.map Grid.ofRows
private theorem box17503_14_gram294_left_eq : splitChild? row17503Orientation.signs box17503_14_gram294_run8 0 0 8 10 (-163680793849423) false = box17503_14_gram294_left := by decide +kernel

private def box17503_14_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram294_run8 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram294_right : Option (Grid 11) := box17503_14_gram294_rightRows.map Grid.ofRows
private theorem box17503_14_gram294_right_eq : splitChild? row17503Orientation.signs box17503_14_gram294_run8 0 0 8 10 (-163680793849423) true = box17503_14_gram294_right := by decide +kernel

private def box17503_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram294_left.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a891a851a887a184a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram295_run0 : Option (Grid 11) := box17503_14_gram295_run0Rows.map Grid.ofRows
private theorem box17503_14_gram295_run0_eq : (box17503_14_gram294_left.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a891a851a887a184a140a1a981a381a081)) = box17503_14_gram295_run0 := by decide +kernel

private def box17503_14_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a8))).map Grid.toRows)
private def box17503_14_gram295_run8 : Option (Grid 11) := box17503_14_gram295_run8Rows.map Grid.ofRows
private theorem box17503_14_gram295_run8_eq : (box17503_14_gram295_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a8)) = box17503_14_gram295_run8 := by decide +kernel

private def box17503_14_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381))).map Grid.toRows)
private def box17503_14_gram295_run16 : Option (Grid 11) := box17503_14_gram295_run16Rows.map Grid.ofRows
private theorem box17503_14_gram295_run16_eq : (box17503_14_gram295_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381)) = box17503_14_gram295_run16 := by decide +kernel

private def box17503_14_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run16.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a9))).map Grid.toRows)
private def box17503_14_gram295_run24 : Option (Grid 11) := box17503_14_gram295_run24Rows.map Grid.ofRows
private theorem box17503_14_gram295_run24_eq : (box17503_14_gram295_run16.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a9)) = box17503_14_gram295_run24 := by decide +kernel

private def box17503_14_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run24.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a19381))).map Grid.toRows)
private def box17503_14_gram295_run32 : Option (Grid 11) := box17503_14_gram295_run32Rows.map Grid.ofRows
private theorem box17503_14_gram295_run32_eq : (box17503_14_gram295_run24.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a19381)) = box17503_14_gram295_run32 := by decide +kernel

private def box17503_14_gram295_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run32.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285))).map Grid.toRows)
private def box17503_14_gram295_run40 : Option (Grid 11) := box17503_14_gram295_run40Rows.map Grid.ofRows
private theorem box17503_14_gram295_run40_eq : (box17503_14_gram295_run32.bind (run row17503Orientation.signs 8 0x726172512130321032a851a8a398519882a5a285)) = box17503_14_gram295_run40 := by decide +kernel

private def box17503_14_gram295_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram295_run40.bind (run row17503Orientation.signs 2 0x72617251))).map Grid.toRows)
private def box17503_14_gram295_run48 : Option (Grid 11) := box17503_14_gram295_run48Rows.map Grid.ofRows
private theorem box17503_14_gram295_run48_eq : (box17503_14_gram295_run40.bind (run row17503Orientation.signs 2 0x72617251)) = box17503_14_gram295_run48 := by decide +kernel

private theorem box17503_14_gram295_run : box17503_14_gram294_left.bind (run row17503Orientation.signs 50 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a891a851a887a184a140a1a981a381a081) = box17503_14_gram295_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a891a851a887a184a140a1a981a381a081 box17503_14_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a8 box17503_14_gram295_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381 box17503_14_gram295_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a9 box17503_14_gram295_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a19381 box17503_14_gram295_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x726172512130321032a851a8a398519882a5a285 box17503_14_gram295_run40_eq (box17503_14_gram295_run48_eq))))))

def box17503_14_gram295 : Tree 11 := .close 50 0x726172512130321032a851a8a398519882a5a285619471838243648295a175a184a193818671823142802180321064a981a961a95198429682a5619495a392a143919381a941934142a021a0a21064a995a853a891a851a887a184a140a1a981a381a081
private theorem box17503_14_gram295_checked : box17503_14_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram295_run (by decide +kernel)

private def box17503_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram294_right.bind (run row17503Orientation.signs 5 0x321053a821a095a8a381))).map Grid.toRows)
private def box17503_14_gram296_run0 : Option (Grid 11) := box17503_14_gram296_run0Rows.map Grid.ofRows
private theorem box17503_14_gram296_run0_eq : (box17503_14_gram294_right.bind (run row17503Orientation.signs 5 0x321053a821a095a8a381)) = box17503_14_gram296_run0 := by decide +kernel

private theorem box17503_14_gram296_run : box17503_14_gram294_right.bind (run row17503Orientation.signs 5 0x321053a821a095a8a381) = box17503_14_gram296_run0 :=
  box17503_14_gram296_run0_eq

private def box17503_14_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram296_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram296_left : Option (Grid 11) := box17503_14_gram296_leftRows.map Grid.ofRows
private theorem box17503_14_gram296_left_eq : splitChild? row17503Orientation.signs box17503_14_gram296_run0 0 0 1 8 (164730420639040) false = box17503_14_gram296_left := by decide +kernel

private def box17503_14_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram296_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram296_right : Option (Grid 11) := box17503_14_gram296_rightRows.map Grid.ofRows
private theorem box17503_14_gram296_right_eq : splitChild? row17503Orientation.signs box17503_14_gram296_run0 0 0 1 8 (164730420639040) true = box17503_14_gram296_right := by decide +kernel

private def box17503_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram296_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3718384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram297_run0 : Option (Grid 11) := box17503_14_gram297_run0Rows.map Grid.ofRows
private theorem box17503_14_gram297_run0_eq : (box17503_14_gram296_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3718384a140a1a38193814381a0818031)) = box17503_14_gram297_run0 := by decide +kernel

private def box17503_14_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3))).map Grid.toRows)
private def box17503_14_gram297_run8 : Option (Grid 11) := box17503_14_gram297_run8Rows.map Grid.ofRows
private theorem box17503_14_gram297_run8_eq : (box17503_14_gram297_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3)) = box17503_14_gram297_run8 := by decide +kernel

private def box17503_14_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381))).map Grid.toRows)
private def box17503_14_gram297_run16 : Option (Grid 11) := box17503_14_gram297_run16Rows.map Grid.ofRows
private theorem box17503_14_gram297_run16_eq : (box17503_14_gram297_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381)) = box17503_14_gram297_run16 := by decide +kernel

private def box17503_14_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run16.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a05198))).map Grid.toRows)
private def box17503_14_gram297_run24 : Option (Grid 11) := box17503_14_gram297_run24Rows.map Grid.ofRows
private theorem box17503_14_gram297_run24_eq : (box17503_14_gram297_run16.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a05198)) = box17503_14_gram297_run24 := by decide +kernel

private def box17503_14_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run24.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a032105198729642769543))).map Grid.toRows)
private def box17503_14_gram297_run32 : Option (Grid 11) := box17503_14_gram297_run32Rows.map Grid.ofRows
private theorem box17503_14_gram297_run32_eq : (box17503_14_gram297_run24.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a032105198729642769543)) = box17503_14_gram297_run32 := by decide +kernel

private def box17503_14_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run32.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271))).map Grid.toRows)
private def box17503_14_gram297_run40 : Option (Grid 11) := box17503_14_gram297_run40Rows.map Grid.ofRows
private theorem box17503_14_gram297_run40_eq : (box17503_14_gram297_run32.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271)) = box17503_14_gram297_run40 := by decide +kernel

private def box17503_14_gram297_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run40.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a271428021808240))).map Grid.toRows)
private def box17503_14_gram297_run48 : Option (Grid 11) := box17503_14_gram297_run48Rows.map Grid.ofRows
private theorem box17503_14_gram297_run48_eq : (box17503_14_gram297_run40.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a172a1a271428021808240)) = box17503_14_gram297_run48 := by decide +kernel

private def box17503_14_gram297_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram297_run48.bind (run row17503Orientation.signs 4 0xa29772969276a285))).map Grid.toRows)
private def box17503_14_gram297_run56 : Option (Grid 11) := box17503_14_gram297_run56Rows.map Grid.ofRows
private theorem box17503_14_gram297_run56_eq : (box17503_14_gram297_run48.bind (run row17503Orientation.signs 4 0xa29772969276a285)) = box17503_14_gram297_run56 := by decide +kernel

private theorem box17503_14_gram297_run : box17503_14_gram296_left.bind (run row17503Orientation.signs 60 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3718384a140a1a38193814381a0818031) = box17503_14_gram297_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3718384a140a1a38193814381a0818031 box17503_14_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3 box17503_14_gram297_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381 box17503_14_gram297_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a05198 box17503_14_gram297_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a032105198729642769543 box17503_14_gram297_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271 box17503_14_gram297_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa29772969276a2858243976292a172a1a271428021808240 box17503_14_gram297_run48_eq (box17503_14_gram297_run56_eq)))))))

def box17503_14_gram297 : Tree 11 := .close 60 0xa29772969276a2858243976292a172a1a27142802180824072969276427682a5a285824392a1a271725142a021a03210519872964276954375a154a192a17251a041403121a051987296954397a175a174a154a192a14381a041403121a053a851a8a398519895a3718384a140a1a38193814381a0818031
private theorem box17503_14_gram297_checked : box17503_14_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram297_run (by decide +kernel)

private def box17503_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram296_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a384a140a1a981a3819381a08184318031))).map Grid.toRows)
private def box17503_14_gram298_run0 : Option (Grid 11) := box17503_14_gram298_run0Rows.map Grid.ofRows
private theorem box17503_14_gram298_run0_eq : (box17503_14_gram296_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a384a140a1a981a3819381a08184318031)) = box17503_14_gram298_run0 := by decide +kernel

private def box17503_14_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram298_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a3))).map Grid.toRows)
private def box17503_14_gram298_run8 : Option (Grid 11) := box17503_14_gram298_run8Rows.map Grid.ofRows
private theorem box17503_14_gram298_run8_eq : (box17503_14_gram298_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a3)) = box17503_14_gram298_run8 := by decide +kernel

private def box17503_14_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram298_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a251))).map Grid.toRows)
private def box17503_14_gram298_run16 : Option (Grid 11) := box17503_14_gram298_run16Rows.map Grid.ofRows
private theorem box17503_14_gram298_run16_eq : (box17503_14_gram298_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a14381a251)) = box17503_14_gram298_run16 := by decide +kernel

private def box17503_14_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram298_run16.bind (run row17503Orientation.signs 5 0x321032a821a7729682a5))).map Grid.toRows)
private def box17503_14_gram298_run24 : Option (Grid 11) := box17503_14_gram298_run24Rows.map Grid.ofRows
private theorem box17503_14_gram298_run24_eq : (box17503_14_gram298_run16.bind (run row17503Orientation.signs 5 0x321032a821a7729682a5)) = box17503_14_gram298_run24 := by decide +kernel

private theorem box17503_14_gram298_run : box17503_14_gram296_right.bind (run row17503Orientation.signs 29 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a384a140a1a981a3819381a08184318031) = box17503_14_gram298_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a384a140a1a981a3819381a08184318031 box17503_14_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a3 box17503_14_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a821a7729682a5a285a384824397a192a142a14381a251 box17503_14_gram298_run16_eq (box17503_14_gram298_run24_eq)))

def box17503_14_gram298 : Tree 11 := .close 29 0x321032a821a7729682a5a285a384824397a192a142a14381a25142a021a0a210421091a851a8519895a384a140a1a981a3819381a08184318031
private theorem box17503_14_gram298_checked : box17503_14_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram296_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram298_run (by decide +kernel)

def box17503_14_gram296 : Tree 11 := .split 5 0x321053a821a095a8a381 1 8 (164730420639040) box17503_14_gram297 box17503_14_gram298
private theorem box17503_14_gram296_checked : box17503_14_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram294_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram296_run box17503_14_gram296_left_eq box17503_14_gram296_right_eq box17503_14_gram297_checked box17503_14_gram298_checked

def box17503_14_gram294 : Tree 11 := .split 11 0xa041403164a94381a94191a891a4718387a184a1a081 8 10 (-163680793849423) box17503_14_gram295 box17503_14_gram296
private theorem box17503_14_gram294_checked : box17503_14_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram286_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram294_run box17503_14_gram294_left_eq box17503_14_gram294_right_eq box17503_14_gram295_checked box17503_14_gram296_checked

def box17503_14_gram286 : Tree 11 := .split 4 0x7483438184a18031 1 10 (89710961707705) box17503_14_gram287 box17503_14_gram294
private theorem box17503_14_gram286_checked : box17503_14_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram285_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram286_run box17503_14_gram286_left_eq box17503_14_gram286_right_eq box17503_14_gram287_checked box17503_14_gram294_checked

private def box17503_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram285_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_14_gram299_run0 : Option (Grid 11) := box17503_14_gram299_run0Rows.map Grid.ofRows
private theorem box17503_14_gram299_run0_eq : (box17503_14_gram285_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_14_gram299_run0 := by decide +kernel

private theorem box17503_14_gram299_run : box17503_14_gram285_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_14_gram299_run0 :=
  box17503_14_gram299_run0_eq

def box17503_14_gram299 : Tree 11 := .close 2 0x41a88431
private theorem box17503_14_gram299_checked : box17503_14_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram299_run (by decide +kernel)

def box17503_14_gram285 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram286 box17503_14_gram299
private theorem box17503_14_gram285_checked : box17503_14_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram283_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram285_run box17503_14_gram285_left_eq box17503_14_gram285_right_eq box17503_14_gram286_checked box17503_14_gram299_checked

def box17503_14_gram283 : Tree 11 := .split 2 0x91a887a1 8 10 (-176009099206376) box17503_14_gram284 box17503_14_gram285
private theorem box17503_14_gram283_checked : box17503_14_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram261_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram283_run box17503_14_gram283_left_eq box17503_14_gram283_right_eq box17503_14_gram284_checked box17503_14_gram285_checked

def box17503_14_gram261 : Tree 11 := .split 1 0x8431 1 10 (77382656350752) box17503_14_gram262 box17503_14_gram283
theorem box17503_14_gram261_checked : box17503_14_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram173_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram261_run box17503_14_gram261_left_eq box17503_14_gram261_right_eq box17503_14_gram262_checked box17503_14_gram283_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
