module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

/-! # Gram checks for row 13231 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram21_left.bind (run row13231Orientation.signs 1 0x6497))).map Grid.toRows)
private def box13231_7_gram22_run0 : Option (Grid 12) := box13231_7_gram22_run0Rows.map Grid.ofRows
private theorem box13231_7_gram22_run0_eq : (box13231_7_gram21_left.bind (run row13231Orientation.signs 1 0x6497)) = box13231_7_gram22_run0 := by decide +kernel

private theorem box13231_7_gram22_run : box13231_7_gram21_left.bind (run row13231Orientation.signs 1 0x6497) = box13231_7_gram22_run0 :=
  box13231_7_gram22_run0_eq

private def box13231_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_run0 0 0 3 4 (67167443027604) false).map Grid.toRows)
private def box13231_7_gram22_left : Option (Grid 12) := box13231_7_gram22_leftRows.map Grid.ofRows
private theorem box13231_7_gram22_left_eq : splitChild? row13231Orientation.signs box13231_7_gram22_run0 0 0 3 4 (67167443027604) false = box13231_7_gram22_left := by decide +kernel

private def box13231_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_run0 0 0 3 4 (67167443027604) true).map Grid.toRows)
private def box13231_7_gram22_right : Option (Grid 12) := box13231_7_gram22_rightRows.map Grid.ofRows
private theorem box13231_7_gram22_right_eq : splitChild? row13231Orientation.signs box13231_7_gram22_run0 0 0 3 4 (67167443027604) true = box13231_7_gram22_right := by decide +kernel

private theorem box13231_7_gram23_run : box13231_7_gram22_left.bind (run row13231Orientation.signs 0 0x0) = box13231_7_gram22_left :=
  run_from_zero row13231Orientation.signs 0 box13231_7_gram22_left

private def box13231_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_left 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box13231_7_gram23_left : Option (Grid 12) := box13231_7_gram23_leftRows.map Grid.ofRows
private theorem box13231_7_gram23_left_eq : splitChild? row13231Orientation.signs box13231_7_gram22_left 0 0 4 7 (-90745389818229) false = box13231_7_gram23_left := by decide +kernel

private def box13231_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_left 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box13231_7_gram23_right : Option (Grid 12) := box13231_7_gram23_rightRows.map Grid.ofRows
private theorem box13231_7_gram23_right_eq : splitChild? row13231Orientation.signs box13231_7_gram22_left 0 0 4 7 (-90745389818229) true = box13231_7_gram23_right := by decide +kernel

private def box13231_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram23_left.bind (run row13231Orientation.signs 10 0xb17454b3a9b7b1a7a3b4a1b4b1a76497ba74b174))).map Grid.toRows)
private def box13231_7_gram24_run0 : Option (Grid 12) := box13231_7_gram24_run0Rows.map Grid.ofRows
private theorem box13231_7_gram24_run0_eq : (box13231_7_gram23_left.bind (run row13231Orientation.signs 10 0xb17454b3a9b7b1a7a3b4a1b4b1a76497ba74b174)) = box13231_7_gram24_run0 := by decide +kernel

private theorem box13231_7_gram24_run : box13231_7_gram23_left.bind (run row13231Orientation.signs 10 0xb17454b3a9b7b1a7a3b4a1b4b1a76497ba74b174) = box13231_7_gram24_run0 :=
  box13231_7_gram24_run0_eq

private def box13231_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram24_run0 0 0 3 4 (44157022250192) false).map Grid.toRows)
private def box13231_7_gram24_left : Option (Grid 12) := box13231_7_gram24_leftRows.map Grid.ofRows
private theorem box13231_7_gram24_left_eq : splitChild? row13231Orientation.signs box13231_7_gram24_run0 0 0 3 4 (44157022250192) false = box13231_7_gram24_left := by decide +kernel

private def box13231_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram24_run0 0 0 3 4 (44157022250192) true).map Grid.toRows)
private def box13231_7_gram24_right : Option (Grid 12) := box13231_7_gram24_rightRows.map Grid.ofRows
private theorem box13231_7_gram24_right_eq : splitChild? row13231Orientation.signs box13231_7_gram24_run0 0 0 3 4 (44157022250192) true = box13231_7_gram24_right := by decide +kernel

private def box13231_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram24_left.bind (run row13231Orientation.signs 17 0x54b370435043b3a7a35454b370b3b0435120a5b7b3a7a37475435043b04190414031))).map Grid.toRows)
private def box13231_7_gram25_run0 : Option (Grid 12) := box13231_7_gram25_run0Rows.map Grid.ofRows
private theorem box13231_7_gram25_run0_eq : (box13231_7_gram24_left.bind (run row13231Orientation.signs 17 0x54b370435043b3a7a35454b370b3b0435120a5b7b3a7a37475435043b04190414031)) = box13231_7_gram25_run0 := by decide +kernel

private theorem box13231_7_gram25_run : box13231_7_gram24_left.bind (run row13231Orientation.signs 17 0x54b370435043b3a7a35454b370b3b0435120a5b7b3a7a37475435043b04190414031) = box13231_7_gram25_run0 :=
  box13231_7_gram25_run0_eq

private def box13231_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram25_run0 0 0 4 7 (-102345187875804) false).map Grid.toRows)
private def box13231_7_gram25_left : Option (Grid 12) := box13231_7_gram25_leftRows.map Grid.ofRows
private theorem box13231_7_gram25_left_eq : splitChild? row13231Orientation.signs box13231_7_gram25_run0 0 0 4 7 (-102345187875804) false = box13231_7_gram25_left := by decide +kernel

private def box13231_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram25_run0 0 0 4 7 (-102345187875804) true).map Grid.toRows)
private def box13231_7_gram25_right : Option (Grid 12) := box13231_7_gram25_rightRows.map Grid.ofRows
private theorem box13231_7_gram25_right_eq : splitChild? row13231Orientation.signs box13231_7_gram25_run0 0 0 4 7 (-102345187875804) true = box13231_7_gram25_right := by decide +kernel

private def box13231_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram25_left.bind (run row13231Orientation.signs 32 0x907690846074605276a17690849097806170613090a6a0b4b0435043605276a465a4619454b3907163b9a5b7b3a763a76497a3b4a1b4b9a4b6a4ba74a974b174917484737543))).map Grid.toRows)
private def box13231_7_gram26_run0 : Option (Grid 12) := box13231_7_gram26_run0Rows.map Grid.ofRows
private theorem box13231_7_gram26_run0_eq : (box13231_7_gram25_left.bind (run row13231Orientation.signs 32 0x907690846074605276a17690849097806170613090a6a0b4b0435043605276a465a4619454b3907163b9a5b7b3a763a76497a3b4a1b4b9a4b6a4ba74a974b174917484737543)) = box13231_7_gram26_run0 := by decide +kernel

private def box13231_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram26_run0.bind (run row13231Orientation.signs 3 0x907690846074))).map Grid.toRows)
private def box13231_7_gram26_run32 : Option (Grid 12) := box13231_7_gram26_run32Rows.map Grid.ofRows
private theorem box13231_7_gram26_run32_eq : (box13231_7_gram26_run0.bind (run row13231Orientation.signs 3 0x907690846074)) = box13231_7_gram26_run32 := by decide +kernel

private theorem box13231_7_gram26_run : box13231_7_gram25_left.bind (run row13231Orientation.signs 35 0x907690846074605276a17690849097806170613090a6a0b4b0435043605276a465a4619454b3907163b9a5b7b3a763a76497a3b4a1b4b9a4b6a4ba74a974b174917484737543) = box13231_7_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x907690846074605276a17690849097806170613090a6a0b4b0435043605276a465a4619454b3907163b9a5b7b3a763a76497a3b4a1b4b9a4b6a4ba74a974b174917484737543 box13231_7_gram26_run0_eq (box13231_7_gram26_run32_eq)

def box13231_7_gram26 : Tree 12 := .close 35 0x907690846074605276a17690849097806170613090a6a0b4b0435043605276a465a4619454b3907163b9a5b7b3a763a76497a3b4a1b4b9a4b6a4ba74a974b174917484737543
private theorem box13231_7_gram26_checked : box13231_7_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram26_run (by decide +kernel)

private def box13231_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram25_right.bind (run row13231Orientation.signs 32 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b043704350436052a07190714071b3a7a3b4a1b4a0b465a453849374b17454b3704350434071a5b7b3a7a3b4b9a4b6a476a493845384ba74a97491745174847375437043))).map Grid.toRows)
private def box13231_7_gram27_run0 : Option (Grid 12) := box13231_7_gram27_run0Rows.map Grid.ofRows
private theorem box13231_7_gram27_run0_eq : (box13231_7_gram25_right.bind (run row13231Orientation.signs 32 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b043704350436052a07190714071b3a7a3b4a1b4a0b465a453849374b17454b3704350434071a5b7b3a7a3b4b9a4b6a476a493845384ba74a97491745174847375437043)) = box13231_7_gram27_run0 := by decide +kernel

private def box13231_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram27_run0.bind (run row13231Orientation.signs 23 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b0437043))).map Grid.toRows)
private def box13231_7_gram27_run32 : Option (Grid 12) := box13231_7_gram27_run32Rows.map Grid.ofRows
private theorem box13231_7_gram27_run32_eq : (box13231_7_gram27_run0.bind (run row13231Orientation.signs 23 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b0437043)) = box13231_7_gram27_run32 := by decide +kernel

private theorem box13231_7_gram27_run : box13231_7_gram25_right.bind (run row13231Orientation.signs 55 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b043704350436052a07190714071b3a7a3b4a1b4a0b465a453849374b17454b3704350434071a5b7b3a7a3b4b9a4b6a476a493845384ba74a97491745174847375437043) = box13231_7_gram27_run32 :=
  run_from_eq row13231Orientation.signs 32 23 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b043704350436052a07190714071b3a7a3b4a1b4a0b465a453849374b17454b3704350434071a5b7b3a7a3b4b9a4b6a476a493845384ba74a97491745174847375437043 box13231_7_gram27_run0_eq (box13231_7_gram27_run32_eq)

def box13231_7_gram27 : Tree 12 := .close 55 0x9076908460747043605276a165a17690849097806170612060b94098a5b790a6a0b46194754391435143b043704350436052a07190714071b3a7a3b4a1b4a0b465a453849374b17454b3704350434071a5b7b3a7a3b4b9a4b6a476a493845384ba74a97491745174847375437043
private theorem box13231_7_gram27_checked : box13231_7_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram27_run (by decide +kernel)

def box13231_7_gram25 : Tree 12 := .split 17 0x54b370435043b3a7a35454b370b3b0435120a5b7b3a7a37475435043b04190414031 4 7 (-102345187875804) box13231_7_gram26 box13231_7_gram27
private theorem box13231_7_gram25_checked : box13231_7_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram25_run box13231_7_gram25_left_eq box13231_7_gram25_right_eq box13231_7_gram26_checked box13231_7_gram27_checked

private def box13231_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram24_right.bind (run row13231Orientation.signs 17 0x6052b0435043a0b454b3b3a7a3b45140b3a7a3b470b4a374b0435043b04190414031))).map Grid.toRows)
private def box13231_7_gram28_run0 : Option (Grid 12) := box13231_7_gram28_run0Rows.map Grid.ofRows
private theorem box13231_7_gram28_run0_eq : (box13231_7_gram24_right.bind (run row13231Orientation.signs 17 0x6052b0435043a0b454b3b3a7a3b45140b3a7a3b470b4a374b0435043b04190414031)) = box13231_7_gram28_run0 := by decide +kernel

private theorem box13231_7_gram28_run : box13231_7_gram24_right.bind (run row13231Orientation.signs 17 0x6052b0435043a0b454b3b3a7a3b45140b3a7a3b470b4a374b0435043b04190414031) = box13231_7_gram28_run0 :=
  box13231_7_gram28_run0_eq

private def box13231_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram28_run0 0 0 4 7 (-102345187875804) false).map Grid.toRows)
private def box13231_7_gram28_left : Option (Grid 12) := box13231_7_gram28_leftRows.map Grid.ofRows
private theorem box13231_7_gram28_left_eq : splitChild? row13231Orientation.signs box13231_7_gram28_run0 0 0 4 7 (-102345187875804) false = box13231_7_gram28_left := by decide +kernel

private def box13231_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram28_run0 0 0 4 7 (-102345187875804) true).map Grid.toRows)
private def box13231_7_gram28_right : Option (Grid 12) := box13231_7_gram28_rightRows.map Grid.ofRows
private theorem box13231_7_gram28_right_eq : splitChild? row13231Orientation.signs box13231_7_gram28_run0 0 0 4 7 (-102345187875804) true = box13231_7_gram28_right := by decide +kernel

private def box13231_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram28_left.bind (run row13231Orientation.signs 32 0x40314310409890a6a0b4b043605260b9b3a790a6a3b4a0b4b6a465a4a5b354b3b043804360b9a5b7b3a7649790a6a3b4a0b4b9a4b6a4ba74a974a374b0749074847375437043))).map Grid.toRows)
private def box13231_7_gram29_run0 : Option (Grid 12) := box13231_7_gram29_run0Rows.map Grid.ofRows
private theorem box13231_7_gram29_run0_eq : (box13231_7_gram28_left.bind (run row13231Orientation.signs 32 0x40314310409890a6a0b4b043605260b9b3a790a6a3b4a0b4b6a465a4a5b354b3b043804360b9a5b7b3a7649790a6a3b4a0b4b9a4b6a4ba74a974a374b0749074847375437043)) = box13231_7_gram29_run0 := by decide +kernel

private def box13231_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram29_run0.bind (run row13231Orientation.signs 3 0x403143104098))).map Grid.toRows)
private def box13231_7_gram29_run32 : Option (Grid 12) := box13231_7_gram29_run32Rows.map Grid.ofRows
private theorem box13231_7_gram29_run32_eq : (box13231_7_gram29_run0.bind (run row13231Orientation.signs 3 0x403143104098)) = box13231_7_gram29_run32 := by decide +kernel

private theorem box13231_7_gram29_run : box13231_7_gram28_left.bind (run row13231Orientation.signs 35 0x40314310409890a6a0b4b043605260b9b3a790a6a3b4a0b4b6a465a4a5b354b3b043804360b9a5b7b3a7649790a6a3b4a0b4b9a4b6a4ba74a974a374b0749074847375437043) = box13231_7_gram29_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x40314310409890a6a0b4b043605260b9b3a790a6a3b4a0b4b6a465a4a5b354b3b043804360b9a5b7b3a7649790a6a3b4a0b4b9a4b6a4ba74a974a374b0749074847375437043 box13231_7_gram29_run0_eq (box13231_7_gram29_run32_eq)

def box13231_7_gram29 : Tree 12 := .close 35 0x40314310409890a6a0b4b043605260b9b3a790a6a3b4a0b4b6a465a4a5b354b3b043804360b9a5b7b3a7649790a6a3b4a0b4b9a4b6a4ba74a974a374b0749074847375437043
private theorem box13231_7_gram29_checked : box13231_7_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram29_run (by decide +kernel)

private def box13231_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram28_right.bind (run row13231Orientation.signs 32 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9b3a790a6a3b4a0b454b375435143b04350436052b3a7a3b454b35043b3a7a3b4937454b3b3a7a1b4b9a4b6a49384ba74a974a374b174a0749074847371437043))).map Grid.toRows)
private def box13231_7_gram30_run0 : Option (Grid 12) := box13231_7_gram30_run0Rows.map Grid.ofRows
private theorem box13231_7_gram30_run0_eq : (box13231_7_gram28_right.bind (run row13231Orientation.signs 32 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9b3a790a6a3b4a0b454b375435143b04350436052b3a7a3b454b35043b3a7a3b4937454b3b3a7a1b4b9a4b6a49384ba74a974a374b174a0749074847371437043)) = box13231_7_gram30_run0 := by decide +kernel

private def box13231_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram30_run0.bind (run row13231Orientation.signs 32 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9))).map Grid.toRows)
private def box13231_7_gram30_run32 : Option (Grid 12) := box13231_7_gram30_run32Rows.map Grid.ofRows
private theorem box13231_7_gram30_run32_eq : (box13231_7_gram30_run0.bind (run row13231Orientation.signs 32 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9)) = box13231_7_gram30_run32 := by decide +kernel

private def box13231_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram30_run32.bind (run row13231Orientation.signs 5 0x32bab2a992a6a296a2b3))).map Grid.toRows)
private def box13231_7_gram30_run64 : Option (Grid 12) := box13231_7_gram30_run64Rows.map Grid.ofRows
private theorem box13231_7_gram30_run64_eq : (box13231_7_gram30_run32.bind (run row13231Orientation.signs 5 0x32bab2a992a6a296a2b3)) = box13231_7_gram30_run64 := by decide +kernel

private theorem box13231_7_gram30_run : box13231_7_gram28_right.bind (run row13231Orientation.signs 69 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9b3a790a6a3b4a0b454b375435143b04350436052b3a7a3b454b35043b3a7a3b4937454b3b3a7a1b4b9a4b6a49384ba74a974a374b174a0749074847371437043) = box13231_7_gram30_run64 :=
  run_from_eq row13231Orientation.signs 32 37 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9b3a790a6a3b4a0b454b375435143b04350436052b3a7a3b454b35043b3a7a3b4937454b3b3a7a1b4b9a4b6a49384ba74a974a374b174a0749074847371437043 box13231_7_gram30_run0_eq (run_from_eq row13231Orientation.signs 32 5 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9 box13231_7_gram30_run32_eq (box13231_7_gram30_run64_eq))

def box13231_7_gram30 : Tree 12 := .close 69 0x32bab2a992a6a296a2b392b3b253324042a6a296a251425192b021305143324042a690a6a29654b392b032a0b25060b9a5b7b3a790a6a296a3b4a0b4b04350436052425192b0b25060b9b3a790a6a3b4a0b454b375435143b04350436052b3a7a3b454b35043b3a7a3b4937454b3b3a7a1b4b9a4b6a49384ba74a974a374b174a0749074847371437043
private theorem box13231_7_gram30_checked : box13231_7_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram30_run (by decide +kernel)

def box13231_7_gram28 : Tree 12 := .split 17 0x6052b0435043a0b454b3b3a7a3b45140b3a7a3b470b4a374b0435043b04190414031 4 7 (-102345187875804) box13231_7_gram29 box13231_7_gram30
private theorem box13231_7_gram28_checked : box13231_7_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram28_run box13231_7_gram28_left_eq box13231_7_gram28_right_eq box13231_7_gram29_checked box13231_7_gram30_checked

def box13231_7_gram24 : Tree 12 := .split 10 0xb17454b3a9b7b1a7a3b4a1b4b1a76497ba74b174 3 4 (44157022250192) box13231_7_gram25 box13231_7_gram28
private theorem box13231_7_gram24_checked : box13231_7_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram24_run box13231_7_gram24_left_eq box13231_7_gram24_right_eq box13231_7_gram25_checked box13231_7_gram28_checked

private def box13231_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram23_right.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_7_gram31_run0 : Option (Grid 12) := box13231_7_gram31_run0Rows.map Grid.ofRows
private theorem box13231_7_gram31_run0_eq : (box13231_7_gram23_right.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174)) = box13231_7_gram31_run0 := by decide +kernel

private theorem box13231_7_gram31_run : box13231_7_gram23_right.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174) = box13231_7_gram31_run0 :=
  box13231_7_gram31_run0_eq

private def box13231_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram31_run0 0 0 3 4 (44157022250192) false).map Grid.toRows)
private def box13231_7_gram31_left : Option (Grid 12) := box13231_7_gram31_leftRows.map Grid.ofRows
private theorem box13231_7_gram31_left_eq : splitChild? row13231Orientation.signs box13231_7_gram31_run0 0 0 3 4 (44157022250192) false = box13231_7_gram31_left := by decide +kernel

private def box13231_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram31_run0 0 0 3 4 (44157022250192) true).map Grid.toRows)
private def box13231_7_gram31_right : Option (Grid 12) := box13231_7_gram31_rightRows.map Grid.ofRows
private theorem box13231_7_gram31_right_eq : splitChild? row13231Orientation.signs box13231_7_gram31_run0 0 0 3 4 (44157022250192) true = box13231_7_gram31_right := by decide +kernel

private def box13231_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram31_left.bind (run row13231Orientation.signs 9 0x64a8a0b493748473b0439341b04190414031))).map Grid.toRows)
private def box13231_7_gram32_run0 : Option (Grid 12) := box13231_7_gram32_run0Rows.map Grid.ofRows
private theorem box13231_7_gram32_run0_eq : (box13231_7_gram31_left.bind (run row13231Orientation.signs 9 0x64a8a0b493748473b0439341b04190414031)) = box13231_7_gram32_run0 := by decide +kernel

private theorem box13231_7_gram32_run : box13231_7_gram31_left.bind (run row13231Orientation.signs 9 0x64a8a0b493748473b0439341b04190414031) = box13231_7_gram32_run0 :=
  box13231_7_gram32_run0_eq

private def box13231_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram32_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box13231_7_gram32_left : Option (Grid 12) := box13231_7_gram32_leftRows.map Grid.ofRows
private theorem box13231_7_gram32_left_eq : splitChild? row13231Orientation.signs box13231_7_gram32_run0 0 0 4 7 (-79145591760654) false = box13231_7_gram32_left := by decide +kernel

private def box13231_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram32_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box13231_7_gram32_right : Option (Grid 12) := box13231_7_gram32_rightRows.map Grid.ofRows
private theorem box13231_7_gram32_right_eq : splitChild? row13231Orientation.signs box13231_7_gram32_run0 0 0 4 7 (-79145591760654) true = box13231_7_gram32_right := by decide +kernel

private def box13231_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram32_left.bind (run row13231Orientation.signs 12 0x538454b38453a5b753848453754376a454b392a6a974b374))).map Grid.toRows)
private def box13231_7_gram33_run0 : Option (Grid 12) := box13231_7_gram33_run0Rows.map Grid.ofRows
private theorem box13231_7_gram33_run0_eq : (box13231_7_gram32_left.bind (run row13231Orientation.signs 12 0x538454b38453a5b753848453754376a454b392a6a974b374)) = box13231_7_gram33_run0 := by decide +kernel

private theorem box13231_7_gram33_run : box13231_7_gram32_left.bind (run row13231Orientation.signs 12 0x538454b38453a5b753848453754376a454b392a6a974b374) = box13231_7_gram33_run0 :=
  box13231_7_gram33_run0_eq

private def box13231_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram33_run0 0 0 3 4 (32651811861486) false).map Grid.toRows)
private def box13231_7_gram33_left : Option (Grid 12) := box13231_7_gram33_leftRows.map Grid.ofRows
private theorem box13231_7_gram33_left_eq : splitChild? row13231Orientation.signs box13231_7_gram33_run0 0 0 3 4 (32651811861486) false = box13231_7_gram33_left := by decide +kernel

private def box13231_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram33_run0 0 0 3 4 (32651811861486) true).map Grid.toRows)
private def box13231_7_gram33_right : Option (Grid 12) := box13231_7_gram33_rightRows.map Grid.ofRows
private theorem box13231_7_gram33_right_eq : splitChild? row13231Orientation.signs box13231_7_gram33_run0 0 0 3 4 (32651811861486) true = box13231_7_gram33_right := by decide +kernel

private def box13231_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram33_left.bind (run row13231Orientation.signs 30 0xa0969084a974a0746074748384539743904370436052407164a964a865a493845384a974a5745374a054548384738453974375437143704350434031))).map Grid.toRows)
private def box13231_7_gram34_run0 : Option (Grid 12) := box13231_7_gram34_run0Rows.map Grid.ofRows
private theorem box13231_7_gram34_run0_eq : (box13231_7_gram33_left.bind (run row13231Orientation.signs 30 0xa0969084a974a0746074748384539743904370436052407164a964a865a493845384a974a5745374a054548384738453974375437143704350434031)) = box13231_7_gram34_run0 := by decide +kernel

private theorem box13231_7_gram34_run : box13231_7_gram33_left.bind (run row13231Orientation.signs 30 0xa0969084a974a0746074748384539743904370436052407164a964a865a493845384a974a5745374a054548384738453974375437143704350434031) = box13231_7_gram34_run0 :=
  box13231_7_gram34_run0_eq

def box13231_7_gram34 : Tree 12 := .close 30 0xa0969084a974a0746074748384539743904370436052407164a964a865a493845384a974a5745374a054548384738453974375437143704350434031
private theorem box13231_7_gram34_checked : box13231_7_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram34_run (by decide +kernel)

private def box13231_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram33_right.bind (run row13231Orientation.signs 17 0x809440938043905292b0b2509384b07484738453b9439543b0439043704350434031))).map Grid.toRows)
private def box13231_7_gram35_run0 : Option (Grid 12) := box13231_7_gram35_run0Rows.map Grid.ofRows
private theorem box13231_7_gram35_run0_eq : (box13231_7_gram33_right.bind (run row13231Orientation.signs 17 0x809440938043905292b0b2509384b07484738453b9439543b0439043704350434031)) = box13231_7_gram35_run0 := by decide +kernel

private theorem box13231_7_gram35_run : box13231_7_gram33_right.bind (run row13231Orientation.signs 17 0x809440938043905292b0b2509384b07484738453b9439543b0439043704350434031) = box13231_7_gram35_run0 :=
  box13231_7_gram35_run0_eq

def box13231_7_gram35 : Tree 12 := .close 17 0x809440938043905292b0b2509384b07484738453b9439543b0439043704350434031
private theorem box13231_7_gram35_checked : box13231_7_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram35_run (by decide +kernel)

def box13231_7_gram33 : Tree 12 := .split 12 0x538454b38453a5b753848453754376a454b392a6a974b374 3 4 (32651811861486) box13231_7_gram34 box13231_7_gram35
private theorem box13231_7_gram33_checked : box13231_7_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram33_run box13231_7_gram33_left_eq box13231_7_gram33_right_eq box13231_7_gram34_checked box13231_7_gram35_checked

private def box13231_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram32_right.bind (run row13231Orientation.signs 6 0x837484535384537454838473))).map Grid.toRows)
private def box13231_7_gram36_run0 : Option (Grid 12) := box13231_7_gram36_run0Rows.map Grid.ofRows
private theorem box13231_7_gram36_run0_eq : (box13231_7_gram32_right.bind (run row13231Orientation.signs 6 0x837484535384537454838473)) = box13231_7_gram36_run0 := by decide +kernel

private theorem box13231_7_gram36_run : box13231_7_gram32_right.bind (run row13231Orientation.signs 6 0x837484535384537454838473) = box13231_7_gram36_run0 :=
  box13231_7_gram36_run0_eq

def box13231_7_gram36 : Tree 12 := .close 6 0x837484535384537454838473
private theorem box13231_7_gram36_checked : box13231_7_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram36_run (by decide +kernel)

def box13231_7_gram32 : Tree 12 := .split 9 0x64a8a0b493748473b0439341b04190414031 4 7 (-79145591760654) box13231_7_gram33 box13231_7_gram36
private theorem box13231_7_gram32_checked : box13231_7_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram32_run box13231_7_gram32_left_eq box13231_7_gram32_right_eq box13231_7_gram33_checked box13231_7_gram36_checked

private def box13231_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram31_right.bind (run row13231Orientation.signs 13 0x6052504354b364a8b3a763a79384a3748473b041a04190414031))).map Grid.toRows)
private def box13231_7_gram37_run0 : Option (Grid 12) := box13231_7_gram37_run0Rows.map Grid.ofRows
private theorem box13231_7_gram37_run0_eq : (box13231_7_gram31_right.bind (run row13231Orientation.signs 13 0x6052504354b364a8b3a763a79384a3748473b041a04190414031)) = box13231_7_gram37_run0 := by decide +kernel

private theorem box13231_7_gram37_run : box13231_7_gram31_right.bind (run row13231Orientation.signs 13 0x6052504354b364a8b3a763a79384a3748473b041a04190414031) = box13231_7_gram37_run0 :=
  box13231_7_gram37_run0_eq

private def box13231_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram37_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box13231_7_gram37_left : Option (Grid 12) := box13231_7_gram37_leftRows.map Grid.ofRows
private theorem box13231_7_gram37_left_eq : splitChild? row13231Orientation.signs box13231_7_gram37_run0 0 0 4 7 (-79145591760654) false = box13231_7_gram37_left := by decide +kernel

private def box13231_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram37_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box13231_7_gram37_right : Option (Grid 12) := box13231_7_gram37_rightRows.map Grid.ofRows
private theorem box13231_7_gram37_right_eq : splitChild? row13231Orientation.signs box13231_7_gram37_run0 0 0 4 7 (-79145591760654) true = box13231_7_gram37_right := by decide +kernel

private def box13231_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram37_left.bind (run row13231Orientation.signs 13 0x60525043b6a476a454b364a9b3a792a6b9a4ba74a974a3748473))).map Grid.toRows)
private def box13231_7_gram38_run0 : Option (Grid 12) := box13231_7_gram38_run0Rows.map Grid.ofRows
private theorem box13231_7_gram38_run0_eq : (box13231_7_gram37_left.bind (run row13231Orientation.signs 13 0x60525043b6a476a454b364a9b3a792a6b9a4ba74a974a3748473)) = box13231_7_gram38_run0 := by decide +kernel

private theorem box13231_7_gram38_run : box13231_7_gram37_left.bind (run row13231Orientation.signs 13 0x60525043b6a476a454b364a9b3a792a6b9a4ba74a974a3748473) = box13231_7_gram38_run0 :=
  box13231_7_gram38_run0_eq

private def box13231_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram38_run0 0 0 3 4 (55662232638898) false).map Grid.toRows)
private def box13231_7_gram38_left : Option (Grid 12) := box13231_7_gram38_leftRows.map Grid.ofRows
private theorem box13231_7_gram38_left_eq : splitChild? row13231Orientation.signs box13231_7_gram38_run0 0 0 3 4 (55662232638898) false = box13231_7_gram38_left := by decide +kernel

private def box13231_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram38_run0 0 0 3 4 (55662232638898) true).map Grid.toRows)
private def box13231_7_gram38_right : Option (Grid 12) := box13231_7_gram38_rightRows.map Grid.ofRows
private theorem box13231_7_gram38_right_eq : splitChild? row13231Orientation.signs box13231_7_gram38_run0 0 0 3 4 (55662232638898) true = box13231_7_gram38_right := by decide +kernel

private def box13231_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram38_left.bind (run row13231Orientation.signs 22 0x9084409380439062605292b08490b250934060b990a69384b074a074907460748473b0438043704350434031))).map Grid.toRows)
private def box13231_7_gram39_run0 : Option (Grid 12) := box13231_7_gram39_run0Rows.map Grid.ofRows
private theorem box13231_7_gram39_run0_eq : (box13231_7_gram38_left.bind (run row13231Orientation.signs 22 0x9084409380439062605292b08490b250934060b990a69384b074a074907460748473b0438043704350434031)) = box13231_7_gram39_run0 := by decide +kernel

private theorem box13231_7_gram39_run : box13231_7_gram38_left.bind (run row13231Orientation.signs 22 0x9084409380439062605292b08490b250934060b990a69384b074a074907460748473b0438043704350434031) = box13231_7_gram39_run0 :=
  box13231_7_gram39_run0_eq

def box13231_7_gram39 : Tree 12 := .close 22 0x9084409380439062605292b08490b250934060b990a69384b074a074907460748473b0438043704350434031
private theorem box13231_7_gram39_checked : box13231_7_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram39_run (by decide +kernel)

private def box13231_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram38_right.bind (run row13231Orientation.signs 10 0xb052b29090a6b074a0749074b043704350434031))).map Grid.toRows)
private def box13231_7_gram40_run0 : Option (Grid 12) := box13231_7_gram40_run0Rows.map Grid.ofRows
private theorem box13231_7_gram40_run0_eq : (box13231_7_gram38_right.bind (run row13231Orientation.signs 10 0xb052b29090a6b074a0749074b043704350434031)) = box13231_7_gram40_run0 := by decide +kernel

private theorem box13231_7_gram40_run : box13231_7_gram38_right.bind (run row13231Orientation.signs 10 0xb052b29090a6b074a0749074b043704350434031) = box13231_7_gram40_run0 :=
  box13231_7_gram40_run0_eq

def box13231_7_gram40 : Tree 12 := .close 10 0xb052b29090a6b074a0749074b043704350434031
private theorem box13231_7_gram40_checked : box13231_7_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram40_run (by decide +kernel)

def box13231_7_gram38 : Tree 12 := .split 13 0x60525043b6a476a454b364a9b3a792a6b9a4ba74a974a3748473 3 4 (55662232638898) box13231_7_gram39 box13231_7_gram40
private theorem box13231_7_gram38_checked : box13231_7_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram38_run box13231_7_gram38_left_eq box13231_7_gram38_right_eq box13231_7_gram39_checked box13231_7_gram40_checked

private def box13231_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram37_right.bind (run row13231Orientation.signs 25 0x8374849090a6804360b990a6b6a460a38453b04363b964a964a8b3a7b9a4b6a4a394ba74a974a3749374a074907484737043))).map Grid.toRows)
private def box13231_7_gram41_run0 : Option (Grid 12) := box13231_7_gram41_run0Rows.map Grid.ofRows
private theorem box13231_7_gram41_run0_eq : (box13231_7_gram37_right.bind (run row13231Orientation.signs 25 0x8374849090a6804360b990a6b6a460a38453b04363b964a964a8b3a7b9a4b6a4a394ba74a974a3749374a074907484737043)) = box13231_7_gram41_run0 := by decide +kernel

private theorem box13231_7_gram41_run : box13231_7_gram37_right.bind (run row13231Orientation.signs 25 0x8374849090a6804360b990a6b6a460a38453b04363b964a964a8b3a7b9a4b6a4a394ba74a974a3749374a074907484737043) = box13231_7_gram41_run0 :=
  box13231_7_gram41_run0_eq

def box13231_7_gram41 : Tree 12 := .close 25 0x8374849090a6804360b990a6b6a460a38453b04363b964a964a8b3a7b9a4b6a4a394ba74a974a3749374a074907484737043
private theorem box13231_7_gram41_checked : box13231_7_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram41_run (by decide +kernel)

def box13231_7_gram37 : Tree 12 := .split 13 0x6052504354b364a8b3a763a79384a3748473b041a04190414031 4 7 (-79145591760654) box13231_7_gram38 box13231_7_gram41
private theorem box13231_7_gram37_checked : box13231_7_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram37_run box13231_7_gram37_left_eq box13231_7_gram37_right_eq box13231_7_gram38_checked box13231_7_gram41_checked

def box13231_7_gram31 : Tree 12 := .split 5 0xa9b7b1a7a3b4ba749174 3 4 (44157022250192) box13231_7_gram32 box13231_7_gram37
private theorem box13231_7_gram31_checked : box13231_7_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram31_run box13231_7_gram31_left_eq box13231_7_gram31_right_eq box13231_7_gram32_checked box13231_7_gram37_checked

def box13231_7_gram23 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box13231_7_gram24 box13231_7_gram31
private theorem box13231_7_gram23_checked : box13231_7_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram23_run box13231_7_gram23_left_eq box13231_7_gram23_right_eq box13231_7_gram24_checked box13231_7_gram31_checked

private theorem box13231_7_gram42_run : box13231_7_gram22_right.bind (run row13231Orientation.signs 0 0x0) = box13231_7_gram22_right :=
  run_from_zero row13231Orientation.signs 0 box13231_7_gram22_right

private def box13231_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_right 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box13231_7_gram42_left : Option (Grid 12) := box13231_7_gram42_leftRows.map Grid.ofRows
private theorem box13231_7_gram42_left_eq : splitChild? row13231Orientation.signs box13231_7_gram22_right 0 0 4 7 (-90745389818229) false = box13231_7_gram42_left := by decide +kernel

private def box13231_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram22_right 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box13231_7_gram42_right : Option (Grid 12) := box13231_7_gram42_rightRows.map Grid.ofRows
private theorem box13231_7_gram42_right_eq : splitChild? row13231Orientation.signs box13231_7_gram22_right 0 0 4 7 (-90745389818229) true = box13231_7_gram42_right := by decide +kernel

private def box13231_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram42_left.bind (run row13231Orientation.signs 11 0xb9a4a974b041a9b7b9a4a9b754b7b1a77584ba74a974))).map Grid.toRows)
private def box13231_7_gram43_run0 : Option (Grid 12) := box13231_7_gram43_run0Rows.map Grid.ofRows
private theorem box13231_7_gram43_run0_eq : (box13231_7_gram42_left.bind (run row13231Orientation.signs 11 0xb9a4a974b041a9b7b9a4a9b754b7b1a77584ba74a974)) = box13231_7_gram43_run0 := by decide +kernel

private theorem box13231_7_gram43_run : box13231_7_gram42_left.bind (run row13231Orientation.signs 11 0xb9a4a974b041a9b7b9a4a9b754b7b1a77584ba74a974) = box13231_7_gram43_run0 :=
  box13231_7_gram43_run0_eq

private def box13231_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram43_run0 0 0 3 4 (90177863805016) false).map Grid.toRows)
private def box13231_7_gram43_left : Option (Grid 12) := box13231_7_gram43_leftRows.map Grid.ofRows
private theorem box13231_7_gram43_left_eq : splitChild? row13231Orientation.signs box13231_7_gram43_run0 0 0 3 4 (90177863805016) false = box13231_7_gram43_left := by decide +kernel

private def box13231_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram43_run0 0 0 3 4 (90177863805016) true).map Grid.toRows)
private def box13231_7_gram43_right : Option (Grid 12) := box13231_7_gram43_rightRows.map Grid.ofRows
private theorem box13231_7_gram43_right_eq : splitChild? row13231Orientation.signs box13231_7_gram43_run0 0 0 3 4 (90177863805016) true = box13231_7_gram43_right := by decide +kernel

private def box13231_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram43_left.bind (run row13231Orientation.signs 8 0x70838043723054b38473b04370434031))).map Grid.toRows)
private def box13231_7_gram44_run0 : Option (Grid 12) := box13231_7_gram44_run0Rows.map Grid.ofRows
private theorem box13231_7_gram44_run0_eq : (box13231_7_gram43_left.bind (run row13231Orientation.signs 8 0x70838043723054b38473b04370434031)) = box13231_7_gram44_run0 := by decide +kernel

private theorem box13231_7_gram44_run : box13231_7_gram43_left.bind (run row13231Orientation.signs 8 0x70838043723054b38473b04370434031) = box13231_7_gram44_run0 :=
  box13231_7_gram44_run0_eq

private def box13231_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram44_run0 0 0 4 7 (-102345187875804) false).map Grid.toRows)
private def box13231_7_gram44_left : Option (Grid 12) := box13231_7_gram44_leftRows.map Grid.ofRows
private theorem box13231_7_gram44_left_eq : splitChild? row13231Orientation.signs box13231_7_gram44_run0 0 0 4 7 (-102345187875804) false = box13231_7_gram44_left := by decide +kernel

private def box13231_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram44_run0 0 0 4 7 (-102345187875804) true).map Grid.toRows)
private def box13231_7_gram44_right : Option (Grid 12) := box13231_7_gram44_rightRows.map Grid.ofRows
private theorem box13231_7_gram44_right_eq : splitChild? row13231Orientation.signs box13231_7_gram44_run0 0 0 4 7 (-102345187875804) true = box13231_7_gram44_right := by decide +kernel

private def box13231_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram44_left.bind (run row13231Orientation.signs 32 0x321032b921a792a6a296a2b392b3b253324072b942b992a6a2b3b25342313240213042313240213042533240b285425382a032404210a8b7b840213042b992a6804332a0a230a296a3b4a1b4a0b4b9a4ba74a974b1748473))).map Grid.toRows)
private def box13231_7_gram45_run0 : Option (Grid 12) := box13231_7_gram45_run0Rows.map Grid.ofRows
private theorem box13231_7_gram45_run0_eq : (box13231_7_gram44_left.bind (run row13231Orientation.signs 32 0x321032b921a792a6a296a2b392b3b253324072b942b992a6a2b3b25342313240213042313240213042533240b285425382a032404210a8b7b840213042b992a6804332a0a230a296a3b4a1b4a0b4b9a4ba74a974b1748473)) = box13231_7_gram45_run0 := by decide +kernel

private def box13231_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram45_run0.bind (run row13231Orientation.signs 12 0x321032b921a792a6a296a2b392b3b253324072b942b992a6))).map Grid.toRows)
private def box13231_7_gram45_run32 : Option (Grid 12) := box13231_7_gram45_run32Rows.map Grid.ofRows
private theorem box13231_7_gram45_run32_eq : (box13231_7_gram45_run0.bind (run row13231Orientation.signs 12 0x321032b921a792a6a296a2b392b3b253324072b942b992a6)) = box13231_7_gram45_run32 := by decide +kernel

private theorem box13231_7_gram45_run : box13231_7_gram44_left.bind (run row13231Orientation.signs 44 0x321032b921a792a6a296a2b392b3b253324072b942b992a6a2b3b25342313240213042313240213042533240b285425382a032404210a8b7b840213042b992a6804332a0a230a296a3b4a1b4a0b4b9a4ba74a974b1748473) = box13231_7_gram45_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x321032b921a792a6a296a2b392b3b253324072b942b992a6a2b3b25342313240213042313240213042533240b285425382a032404210a8b7b840213042b992a6804332a0a230a296a3b4a1b4a0b4b9a4ba74a974b1748473 box13231_7_gram45_run0_eq (box13231_7_gram45_run32_eq)

def box13231_7_gram45 : Tree 12 := .close 44 0x321032b921a792a6a296a2b392b3b253324072b942b992a6a2b3b25342313240213042313240213042533240b285425382a032404210a8b7b840213042b992a6804332a0a230a296a3b4a1b4a0b4b9a4ba74a974b1748473
private theorem box13231_7_gram45_checked : box13231_7_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram45_run (by decide +kernel)

private def box13231_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram44_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b342b3b253324042a6a296b2549271425021304253504372a172a032a04210a29654b392712130b3a7a37472a032a0a296a3b4a1b4a0b4ba74a974b374b1749174b07471437043))).map Grid.toRows)
private def box13231_7_gram46_run0 : Option (Grid 12) := box13231_7_gram46_run0Rows.map Grid.ofRows
private theorem box13231_7_gram46_run0_eq : (box13231_7_gram44_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b342b3b253324042a6a296b2549271425021304253504372a172a032a04210a29654b392712130b3a7a37472a032a0a296a3b4a1b4a0b4ba74a974b374b1749174b07471437043)) = box13231_7_gram46_run0 := by decide +kernel

private def box13231_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram46_run0.bind (run row13231Orientation.signs 6 0xa29692a4a2b342b3b2533240))).map Grid.toRows)
private def box13231_7_gram46_run32 : Option (Grid 12) := box13231_7_gram46_run32Rows.map Grid.ofRows
private theorem box13231_7_gram46_run32_eq : (box13231_7_gram46_run0.bind (run row13231Orientation.signs 6 0xa29692a4a2b342b3b2533240)) = box13231_7_gram46_run32 := by decide +kernel

private theorem box13231_7_gram46_run : box13231_7_gram44_right.bind (run row13231Orientation.signs 38 0xa29692a4a2b342b3b253324042a6a296b2549271425021304253504372a172a032a04210a29654b392712130b3a7a37472a032a0a296a3b4a1b4a0b4ba74a974b374b1749174b07471437043) = box13231_7_gram46_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0xa29692a4a2b342b3b253324042a6a296b2549271425021304253504372a172a032a04210a29654b392712130b3a7a37472a032a0a296a3b4a1b4a0b4ba74a974b374b1749174b07471437043 box13231_7_gram46_run0_eq (box13231_7_gram46_run32_eq)

def box13231_7_gram46 : Tree 12 := .close 38 0xa29692a4a2b342b3b253324042a6a296b2549271425021304253504372a172a032a04210a29654b392712130b3a7a37472a032a0a296a3b4a1b4a0b4ba74a974b374b1749174b07471437043
private theorem box13231_7_gram46_checked : box13231_7_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram46_run (by decide +kernel)

def box13231_7_gram44 : Tree 12 := .split 8 0x70838043723054b38473b04370434031 4 7 (-102345187875804) box13231_7_gram45 box13231_7_gram46
private theorem box13231_7_gram44_checked : box13231_7_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram44_run box13231_7_gram44_left_eq box13231_7_gram44_right_eq box13231_7_gram45_checked box13231_7_gram46_checked

private def box13231_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram43_right.bind (run row13231Orientation.signs 32 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240a230723021304310b38792a6a0b4a3749074847342314031b8403240a23043104210a0b4a374b07470838473b04380437043904140314310937442b384734031))).map Grid.toRows)
private def box13231_7_gram47_run0 : Option (Grid 12) := box13231_7_gram47_run0Rows.map Grid.ofRows
private theorem box13231_7_gram47_run0_eq : (box13231_7_gram43_right.bind (run row13231Orientation.signs 32 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240a230723021304310b38792a6a0b4a3749074847342314031b8403240a23043104210a0b4a374b07470838473b04380437043904140314310937442b384734031)) = box13231_7_gram47_run0 := by decide +kernel

private def box13231_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram47_run0.bind (run row13231Orientation.signs 31 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240))).map Grid.toRows)
private def box13231_7_gram47_run32 : Option (Grid 12) := box13231_7_gram47_run32Rows.map Grid.ofRows
private theorem box13231_7_gram47_run32_eq : (box13231_7_gram47_run0.bind (run row13231Orientation.signs 31 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240)) = box13231_7_gram47_run32 := by decide +kernel

private theorem box13231_7_gram47_run : box13231_7_gram43_right.bind (run row13231Orientation.signs 63 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240a230723021304310b38792a6a0b4a3749074847342314031b8403240a23043104210a0b4a374b07470838473b04380437043904140314310937442b384734031) = box13231_7_gram47_run32 :=
  run_from_eq row13231Orientation.signs 32 31 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240a230723021304310b38792a6a0b4a3749074847342314031b8403240a23043104210a0b4a374b07470838473b04380437043904140314310937442b384734031 box13231_7_gram47_run0_eq (box13231_7_gram47_run32_eq)

def box13231_7_gram47 : Tree 12 := .close 63 0x312032b92197b38792a6a29472b3b253914393b2423192b0b290b84032402130431072b9b38792a642968473b253b243b0439043804342314031b8403240a230723021304310b38792a6a0b4a3749074847342314031b8403240a23043104210a0b4a374b07470838473b04380437043904140314310937442b384734031
private theorem box13231_7_gram47_checked : box13231_7_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram47_run (by decide +kernel)

def box13231_7_gram43 : Tree 12 := .split 11 0xb9a4a974b041a9b7b9a4a9b754b7b1a77584ba74a974 3 4 (90177863805016) box13231_7_gram44 box13231_7_gram47
private theorem box13231_7_gram43_checked : box13231_7_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram43_run box13231_7_gram43_left_eq box13231_7_gram43_right_eq box13231_7_gram44_checked box13231_7_gram47_checked

private def box13231_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram42_right.bind (run row13231Orientation.signs 6 0xb041a296a974a9b7b1a7ba74))).map Grid.toRows)
private def box13231_7_gram48_run0 : Option (Grid 12) := box13231_7_gram48_run0Rows.map Grid.ofRows
private theorem box13231_7_gram48_run0_eq : (box13231_7_gram42_right.bind (run row13231Orientation.signs 6 0xb041a296a974a9b7b1a7ba74)) = box13231_7_gram48_run0 := by decide +kernel

private theorem box13231_7_gram48_run : box13231_7_gram42_right.bind (run row13231Orientation.signs 6 0xb041a296a974a9b7b1a7ba74) = box13231_7_gram48_run0 :=
  box13231_7_gram48_run0_eq

private def box13231_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram48_run0 0 0 3 4 (90177863805016) false).map Grid.toRows)
private def box13231_7_gram48_left : Option (Grid 12) := box13231_7_gram48_leftRows.map Grid.ofRows
private theorem box13231_7_gram48_left_eq : splitChild? row13231Orientation.signs box13231_7_gram48_run0 0 0 3 4 (90177863805016) false = box13231_7_gram48_left := by decide +kernel

private def box13231_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram48_run0 0 0 3 4 (90177863805016) true).map Grid.toRows)
private def box13231_7_gram48_right : Option (Grid 12) := box13231_7_gram48_rightRows.map Grid.ofRows
private theorem box13231_7_gram48_right_eq : splitChild? row13231Orientation.signs box13231_7_gram48_run0 0 0 3 4 (90177863805016) true = box13231_7_gram48_right := by decide +kernel

private def box13231_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram48_left.bind (run row13231Orientation.signs 7 0x72304210a3b4b374b04370434031))).map Grid.toRows)
private def box13231_7_gram49_run0 : Option (Grid 12) := box13231_7_gram49_run0Rows.map Grid.ofRows
private theorem box13231_7_gram49_run0_eq : (box13231_7_gram48_left.bind (run row13231Orientation.signs 7 0x72304210a3b4b374b04370434031)) = box13231_7_gram49_run0 := by decide +kernel

private theorem box13231_7_gram49_run : box13231_7_gram48_left.bind (run row13231Orientation.signs 7 0x72304210a3b4b374b04370434031) = box13231_7_gram49_run0 :=
  box13231_7_gram49_run0_eq

private def box13231_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram49_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box13231_7_gram49_left : Option (Grid 12) := box13231_7_gram49_leftRows.map Grid.ofRows
private theorem box13231_7_gram49_left_eq : splitChild? row13231Orientation.signs box13231_7_gram49_run0 0 0 4 7 (-79145591760654) false = box13231_7_gram49_left := by decide +kernel

private def box13231_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram49_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box13231_7_gram49_right : Option (Grid 12) := box13231_7_gram49_rightRows.map Grid.ofRows
private theorem box13231_7_gram49_right_eq : splitChild? row13231Orientation.signs box13231_7_gram49_run0 0 0 4 7 (-79145591760654) true = box13231_7_gram49_right := by decide +kernel

private def box13231_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram49_left.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b2533240421042a6a296b285927182a072a02130a296b8538043927172a032a0723064a9b3a7a296a0b4ba74a974a3749174b074847371437043))).map Grid.toRows)
private def box13231_7_gram50_run0 : Option (Grid 12) := box13231_7_gram50_run0Rows.map Grid.ofRows
private theorem box13231_7_gram50_run0_eq : (box13231_7_gram49_left.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b2533240421042a6a296b285927182a072a02130a296b8538043927172a032a0723064a9b3a7a296a0b4ba74a974a3749174b074847371437043)) = box13231_7_gram50_run0 := by decide +kernel

private def box13231_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram50_run0.bind (run row13231Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box13231_7_gram50_run32 : Option (Grid 12) := box13231_7_gram50_run32Rows.map Grid.ofRows
private theorem box13231_7_gram50_run32_eq : (box13231_7_gram50_run0.bind (run row13231Orientation.signs 1 0x92a6)) = box13231_7_gram50_run32 := by decide +kernel

private theorem box13231_7_gram50_run : box13231_7_gram49_left.bind (run row13231Orientation.signs 33 0x92a692a4a2b342b3b2533240421042a6a296b285927182a072a02130a296b8538043927172a032a0723064a9b3a7a296a0b4ba74a974a3749174b074847371437043) = box13231_7_gram50_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x92a692a4a2b342b3b2533240421042a6a296b285927182a072a02130a296b8538043927172a032a0723064a9b3a7a296a0b4ba74a974a3749174b074847371437043 box13231_7_gram50_run0_eq (box13231_7_gram50_run32_eq)

def box13231_7_gram50 : Tree 12 := .close 33 0x92a692a4a2b342b3b2533240421042a6a296b285927182a072a02130a296b8538043927172a032a0723064a9b3a7a296a0b4ba74a974a3749174b074847371437043
private theorem box13231_7_gram50_checked : box13231_7_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram50_run (by decide +kernel)

private def box13231_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram49_right.bind (run row13231Orientation.signs 26 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a064a9b3a7a296a0b4ba74a974a3749174b07471437043))).map Grid.toRows)
private def box13231_7_gram51_run0 : Option (Grid 12) := box13231_7_gram51_run0Rows.map Grid.ofRows
private theorem box13231_7_gram51_run0_eq : (box13231_7_gram49_right.bind (run row13231Orientation.signs 26 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a064a9b3a7a296a0b4ba74a974a3749174b07471437043)) = box13231_7_gram51_run0 := by decide +kernel

private theorem box13231_7_gram51_run : box13231_7_gram49_right.bind (run row13231Orientation.signs 26 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a064a9b3a7a296a0b4ba74a974a3749174b07471437043) = box13231_7_gram51_run0 :=
  box13231_7_gram51_run0_eq

def box13231_7_gram51 : Tree 12 := .close 26 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a064a9b3a7a296a0b4ba74a974a3749174b07471437043
private theorem box13231_7_gram51_checked : box13231_7_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram51_run (by decide +kernel)

def box13231_7_gram49 : Tree 12 := .split 7 0x72304210a3b4b374b04370434031 4 7 (-79145591760654) box13231_7_gram50 box13231_7_gram51
private theorem box13231_7_gram49_checked : box13231_7_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram49_run box13231_7_gram49_left_eq box13231_7_gram49_right_eq box13231_7_gram50_checked box13231_7_gram51_checked

private def box13231_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram48_right.bind (run row13231Orientation.signs 32 0xa296a2949271423172403240213092a642a6a29691747143927172a03240a230723021304310a0b4a3749174b0747143b0437043423140313240431042104031431042b34031))).map Grid.toRows)
private def box13231_7_gram52_run0 : Option (Grid 12) := box13231_7_gram52_run0Rows.map Grid.ofRows
private theorem box13231_7_gram52_run0_eq : (box13231_7_gram48_right.bind (run row13231Orientation.signs 32 0xa296a2949271423172403240213092a642a6a29691747143927172a03240a230723021304310a0b4a3749174b0747143b0437043423140313240431042104031431042b34031)) = box13231_7_gram52_run0 := by decide +kernel

private def box13231_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram52_run0.bind (run row13231Orientation.signs 3 0xa296a2949271))).map Grid.toRows)
private def box13231_7_gram52_run32 : Option (Grid 12) := box13231_7_gram52_run32Rows.map Grid.ofRows
private theorem box13231_7_gram52_run32_eq : (box13231_7_gram52_run0.bind (run row13231Orientation.signs 3 0xa296a2949271)) = box13231_7_gram52_run32 := by decide +kernel

private theorem box13231_7_gram52_run : box13231_7_gram48_right.bind (run row13231Orientation.signs 35 0xa296a2949271423172403240213092a642a6a29691747143927172a03240a230723021304310a0b4a3749174b0747143b0437043423140313240431042104031431042b34031) = box13231_7_gram52_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0xa296a2949271423172403240213092a642a6a29691747143927172a03240a230723021304310a0b4a3749174b0747143b0437043423140313240431042104031431042b34031 box13231_7_gram52_run0_eq (box13231_7_gram52_run32_eq)

def box13231_7_gram52 : Tree 12 := .close 35 0xa296a2949271423172403240213092a642a6a29691747143927172a03240a230723021304310a0b4a3749174b0747143b0437043423140313240431042104031431042b34031
private theorem box13231_7_gram52_checked : box13231_7_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram52_run (by decide +kernel)

def box13231_7_gram48 : Tree 12 := .split 6 0xb041a296a974a9b7b1a7ba74 3 4 (90177863805016) box13231_7_gram49 box13231_7_gram52
private theorem box13231_7_gram48_checked : box13231_7_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram48_run box13231_7_gram48_left_eq box13231_7_gram48_right_eq box13231_7_gram49_checked box13231_7_gram52_checked

def box13231_7_gram42 : Tree 12 := .split 0 0x0 4 7 (-90745389818229) box13231_7_gram43 box13231_7_gram48
private theorem box13231_7_gram42_checked : box13231_7_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram42_run box13231_7_gram42_left_eq box13231_7_gram42_right_eq box13231_7_gram43_checked box13231_7_gram48_checked

def box13231_7_gram22 : Tree 12 := .split 1 0x6497 3 4 (67167443027604) box13231_7_gram23 box13231_7_gram42
theorem box13231_7_gram22_checked : box13231_7_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram22_run box13231_7_gram22_left_eq box13231_7_gram22_right_eq box13231_7_gram23_checked box13231_7_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
