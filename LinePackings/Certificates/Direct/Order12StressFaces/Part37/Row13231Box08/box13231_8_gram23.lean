module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

/-! # Gram checks for row 13231 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_8_gram23_run0 : Option (Grid 12) := box13231_8_gram23_run0Rows.map Grid.ofRows
private theorem box13231_8_gram23_run0_eq : (box13231_8_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_8_gram23_run0 := by decide +kernel

private theorem box13231_8_gram23_run : box13231_8_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_8_gram23_run0 :=
  box13231_8_gram23_run0_eq

private def box13231_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram23_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box13231_8_gram23_left : Option (Grid 12) := box13231_8_gram23_leftRows.map Grid.ofRows
private theorem box13231_8_gram23_left_eq : splitChild? row13231Orientation.signs box13231_8_gram23_run0 0 0 4 7 (-91561698861648) false = box13231_8_gram23_left := by decide +kernel

private def box13231_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram23_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box13231_8_gram23_right : Option (Grid 12) := box13231_8_gram23_rightRows.map Grid.ofRows
private theorem box13231_8_gram23_right_eq : splitChild? row13231Orientation.signs box13231_8_gram23_run0 0 0 4 7 (-91561698861648) true = box13231_8_gram23_right := by decide +kernel

private def box13231_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram23_left.bind (run row13231Orientation.signs 5 0xa9b76497a3b4ba749174))).map Grid.toRows)
private def box13231_8_gram24_run0 : Option (Grid 12) := box13231_8_gram24_run0Rows.map Grid.ofRows
private theorem box13231_8_gram24_run0_eq : (box13231_8_gram23_left.bind (run row13231Orientation.signs 5 0xa9b76497a3b4ba749174)) = box13231_8_gram24_run0 := by decide +kernel

private theorem box13231_8_gram24_run : box13231_8_gram23_left.bind (run row13231Orientation.signs 5 0xa9b76497a3b4ba749174) = box13231_8_gram24_run0 :=
  box13231_8_gram24_run0_eq

private def box13231_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram24_run0 0 0 3 4 (44999628002056) false).map Grid.toRows)
private def box13231_8_gram24_left : Option (Grid 12) := box13231_8_gram24_leftRows.map Grid.ofRows
private theorem box13231_8_gram24_left_eq : splitChild? row13231Orientation.signs box13231_8_gram24_run0 0 0 3 4 (44999628002056) false = box13231_8_gram24_left := by decide +kernel

private def box13231_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram24_run0 0 0 3 4 (44999628002056) true).map Grid.toRows)
private def box13231_8_gram24_right : Option (Grid 12) := box13231_8_gram24_rightRows.map Grid.ofRows
private theorem box13231_8_gram24_right_eq : splitChild? row13231Orientation.signs box13231_8_gram24_run0 0 0 3 4 (44999628002056) true = box13231_8_gram24_right := by decide +kernel

private def box13231_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram24_left.bind (run row13231Orientation.signs 20 0xb1a754b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031))).map Grid.toRows)
private def box13231_8_gram25_run0 : Option (Grid 12) := box13231_8_gram25_run0Rows.map Grid.ofRows
private theorem box13231_8_gram25_run0_eq : (box13231_8_gram24_left.bind (run row13231Orientation.signs 20 0xb1a754b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031)) = box13231_8_gram25_run0 := by decide +kernel

private theorem box13231_8_gram25_run : box13231_8_gram24_left.bind (run row13231Orientation.signs 20 0xb1a754b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031) = box13231_8_gram25_run0 :=
  box13231_8_gram25_run0_eq

private def box13231_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram25_run0 0 0 4 7 (-103116809605574) false).map Grid.toRows)
private def box13231_8_gram25_left : Option (Grid 12) := box13231_8_gram25_leftRows.map Grid.ofRows
private theorem box13231_8_gram25_left_eq : splitChild? row13231Orientation.signs box13231_8_gram25_run0 0 0 4 7 (-103116809605574) false = box13231_8_gram25_left := by decide +kernel

private def box13231_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram25_run0 0 0 4 7 (-103116809605574) true).map Grid.toRows)
private def box13231_8_gram25_right : Option (Grid 12) := box13231_8_gram25_rightRows.map Grid.ofRows
private theorem box13231_8_gram25_right_eq : splitChild? row13231Orientation.signs box13231_8_gram25_run0 0 0 4 7 (-103116809605574) true = box13231_8_gram25_right := by decide +kernel

private def box13231_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram25_left.bind (run row13231Orientation.signs 32 0x70969084605276a1849061706130409890a6a0b465a454b3b0435043605263b9b3a7b0a7a3b4a0b4b6a476a465a4619454b39071a5b7b3a763a7b0a76497a3b4a1b4a0b4ba74a974b174917484737543))).map Grid.toRows)
private def box13231_8_gram26_run0 : Option (Grid 12) := box13231_8_gram26_run0Rows.map Grid.ofRows
private theorem box13231_8_gram26_run0_eq : (box13231_8_gram25_left.bind (run row13231Orientation.signs 32 0x70969084605276a1849061706130409890a6a0b465a454b3b0435043605263b9b3a7b0a7a3b4a0b4b6a476a465a4619454b39071a5b7b3a763a7b0a76497a3b4a1b4a0b4ba74a974b174917484737543)) = box13231_8_gram26_run0 := by decide +kernel

private def box13231_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram26_run0.bind (run row13231Orientation.signs 8 0x70969084605276a18490617061304098))).map Grid.toRows)
private def box13231_8_gram26_run32 : Option (Grid 12) := box13231_8_gram26_run32Rows.map Grid.ofRows
private theorem box13231_8_gram26_run32_eq : (box13231_8_gram26_run0.bind (run row13231Orientation.signs 8 0x70969084605276a18490617061304098)) = box13231_8_gram26_run32 := by decide +kernel

private theorem box13231_8_gram26_run : box13231_8_gram25_left.bind (run row13231Orientation.signs 40 0x70969084605276a1849061706130409890a6a0b465a454b3b0435043605263b9b3a7b0a7a3b4a0b4b6a476a465a4619454b39071a5b7b3a763a7b0a76497a3b4a1b4a0b4ba74a974b174917484737543) = box13231_8_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x70969084605276a1849061706130409890a6a0b465a454b3b0435043605263b9b3a7b0a7a3b4a0b4b6a476a465a4619454b39071a5b7b3a763a7b0a76497a3b4a1b4a0b4ba74a974b174917484737543 box13231_8_gram26_run0_eq (box13231_8_gram26_run32_eq)

def box13231_8_gram26 : Tree 12 := .close 40 0x70969084605276a1849061706130409890a6a0b465a454b3b0435043605263b9b3a7b0a7a3b4a0b4b6a476a465a4619454b39071a5b7b3a763a7b0a76497a3b4a1b4a0b4ba74a974b174917484737543
private theorem box13231_8_gram26_checked : box13231_8_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram26_run (by decide +kernel)

private def box13231_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram25_right.bind (run row13231Orientation.signs 32 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b043704350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b4b9a4b6a476a461945384ba74a974b17491745174847375437043))).map Grid.toRows)
private def box13231_8_gram27_run0 : Option (Grid 12) := box13231_8_gram27_run0Rows.map Grid.ofRows
private theorem box13231_8_gram27_run0_eq : (box13231_8_gram25_right.bind (run row13231Orientation.signs 32 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b043704350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b4b9a4b6a476a461945384ba74a974b17491745174847375437043)) = box13231_8_gram27_run0 := by decide +kernel

private def box13231_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram27_run0.bind (run row13231Orientation.signs 32 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b04370435043))).map Grid.toRows)
private def box13231_8_gram27_run32 : Option (Grid 12) := box13231_8_gram27_run32Rows.map Grid.ofRows
private theorem box13231_8_gram27_run32_eq : (box13231_8_gram27_run0.bind (run row13231Orientation.signs 32 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b04370435043)) = box13231_8_gram27_run32 := by decide +kernel

private def box13231_8_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram27_run32.bind (run row13231Orientation.signs 7 0x9076609490847043605276a165a1))).map Grid.toRows)
private def box13231_8_gram27_run64 : Option (Grid 12) := box13231_8_gram27_run64Rows.map Grid.ofRows
private theorem box13231_8_gram27_run64_eq : (box13231_8_gram27_run32.bind (run row13231Orientation.signs 7 0x9076609490847043605276a165a1)) = box13231_8_gram27_run64 := by decide +kernel

private theorem box13231_8_gram27_run : box13231_8_gram25_right.bind (run row13231Orientation.signs 71 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b043704350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b4b9a4b6a476a461945384ba74a974b17491745174847375437043) = box13231_8_gram27_run64 :=
  run_from_eq row13231Orientation.signs 32 39 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b043704350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b4b9a4b6a476a461945384ba74a974b17491745174847375437043 box13231_8_gram27_run0_eq (run_from_eq row13231Orientation.signs 32 7 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b04370435043 box13231_8_gram27_run32_eq (box13231_8_gram27_run64_eq))

def box13231_8_gram27 : Tree 12 := .close 71 0x9076609490847043605276a165a1849097806470617060b94098a5b790a6a0b4b6a461949084754351435043605276a1849064709170612060b9b0a7b09790a6a0b465a4538454b3b043704350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b4b9a4b6a476a461945384ba74a974b17491745174847375437043
private theorem box13231_8_gram27_checked : box13231_8_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram27_run (by decide +kernel)

def box13231_8_gram25 : Tree 12 := .split 20 0xb1a754b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031 4 7 (-103116809605574) box13231_8_gram26 box13231_8_gram27
private theorem box13231_8_gram25_checked : box13231_8_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram25_run box13231_8_gram25_left_eq box13231_8_gram25_right_eq box13231_8_gram26_checked box13231_8_gram27_checked

private def box13231_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram24_right.bind (run row13231Orientation.signs 12 0x50439071b140514054b37043b3a770b4a374b04390414031))).map Grid.toRows)
private def box13231_8_gram28_run0 : Option (Grid 12) := box13231_8_gram28_run0Rows.map Grid.ofRows
private theorem box13231_8_gram28_run0_eq : (box13231_8_gram24_right.bind (run row13231Orientation.signs 12 0x50439071b140514054b37043b3a770b4a374b04390414031)) = box13231_8_gram28_run0 := by decide +kernel

private theorem box13231_8_gram28_run : box13231_8_gram24_right.bind (run row13231Orientation.signs 12 0x50439071b140514054b37043b3a770b4a374b04390414031) = box13231_8_gram28_run0 :=
  box13231_8_gram28_run0_eq

private def box13231_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram28_run0 0 0 4 7 (-103116809605574) false).map Grid.toRows)
private def box13231_8_gram28_left : Option (Grid 12) := box13231_8_gram28_leftRows.map Grid.ofRows
private theorem box13231_8_gram28_left_eq : splitChild? row13231Orientation.signs box13231_8_gram28_run0 0 0 4 7 (-103116809605574) false = box13231_8_gram28_left := by decide +kernel

private def box13231_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram28_run0 0 0 4 7 (-103116809605574) true).map Grid.toRows)
private def box13231_8_gram28_right : Option (Grid 12) := box13231_8_gram28_rightRows.map Grid.ofRows
private theorem box13231_8_gram28_right_eq : splitChild? row13231Orientation.signs box13231_8_gram28_run0 0 0 4 7 (-103116809605574) true = box13231_8_gram28_right := by decide +kernel

private def box13231_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram28_left.bind (run row13231Orientation.signs 32 0x609490848043605284906470654060b990a6a0b454b3b04350436052b3a7a3b476a465a4a5b354b38043a5b7b3a76497a3b4b9a4b6a4ba74a974a374907484737543))).map Grid.toRows)
private def box13231_8_gram29_run0 : Option (Grid 12) := box13231_8_gram29_run0Rows.map Grid.ofRows
private theorem box13231_8_gram29_run0_eq : (box13231_8_gram28_left.bind (run row13231Orientation.signs 32 0x609490848043605284906470654060b990a6a0b454b3b04350436052b3a7a3b476a465a4a5b354b38043a5b7b3a76497a3b4b9a4b6a4ba74a974a374907484737543)) = box13231_8_gram29_run0 := by decide +kernel

private def box13231_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram29_run0.bind (run row13231Orientation.signs 1 0x6094))).map Grid.toRows)
private def box13231_8_gram29_run32 : Option (Grid 12) := box13231_8_gram29_run32Rows.map Grid.ofRows
private theorem box13231_8_gram29_run32_eq : (box13231_8_gram29_run0.bind (run row13231Orientation.signs 1 0x6094)) = box13231_8_gram29_run32 := by decide +kernel

private theorem box13231_8_gram29_run : box13231_8_gram28_left.bind (run row13231Orientation.signs 33 0x609490848043605284906470654060b990a6a0b454b3b04350436052b3a7a3b476a465a4a5b354b38043a5b7b3a76497a3b4b9a4b6a4ba74a974a374907484737543) = box13231_8_gram29_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x609490848043605284906470654060b990a6a0b454b3b04350436052b3a7a3b476a465a4a5b354b38043a5b7b3a76497a3b4b9a4b6a4ba74a974a374907484737543 box13231_8_gram29_run0_eq (box13231_8_gram29_run32_eq)

def box13231_8_gram29 : Tree 12 := .close 33 0x609490848043605284906470654060b990a6a0b454b3b04350436052b3a7a3b476a465a4a5b354b38043a5b7b3a76497a3b4b9a4b6a4ba74a974a374907484737543
private theorem box13231_8_gram29_checked : box13231_8_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram29_run (by decide +kernel)

private def box13231_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram28_right.bind (run row13231Orientation.signs 14 0x6052504354b3b3a792a6a1b4b9a4b6a476a4ba74a974a374b1748473))).map Grid.toRows)
private def box13231_8_gram30_run0 : Option (Grid 12) := box13231_8_gram30_run0Rows.map Grid.ofRows
private theorem box13231_8_gram30_run0_eq : (box13231_8_gram28_right.bind (run row13231Orientation.signs 14 0x6052504354b3b3a792a6a1b4b9a4b6a476a4ba74a974a374b1748473)) = box13231_8_gram30_run0 := by decide +kernel

private theorem box13231_8_gram30_run : box13231_8_gram28_right.bind (run row13231Orientation.signs 14 0x6052504354b3b3a792a6a1b4b9a4b6a476a4ba74a974a374b1748473) = box13231_8_gram30_run0 :=
  box13231_8_gram30_run0_eq

private def box13231_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram30_run0 0 0 3 4 (56383924804038) false).map Grid.toRows)
private def box13231_8_gram30_left : Option (Grid 12) := box13231_8_gram30_leftRows.map Grid.ofRows
private theorem box13231_8_gram30_left_eq : splitChild? row13231Orientation.signs box13231_8_gram30_run0 0 0 3 4 (56383924804038) false = box13231_8_gram30_left := by decide +kernel

private def box13231_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram30_run0 0 0 3 4 (56383924804038) true).map Grid.toRows)
private def box13231_8_gram30_right : Option (Grid 12) := box13231_8_gram30_rightRows.map Grid.ofRows
private theorem box13231_8_gram30_right_eq : splitChild? row13231Orientation.signs box13231_8_gram30_run0 0 0 3 4 (56383924804038) true = box13231_8_gram30_right := by decide +kernel

private def box13231_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram30_left.bind (run row13231Orientation.signs 26 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b0438043704350434031))).map Grid.toRows)
private def box13231_8_gram31_run0 : Option (Grid 12) := box13231_8_gram31_run0Rows.map Grid.ofRows
private theorem box13231_8_gram31_run0_eq : (box13231_8_gram30_left.bind (run row13231Orientation.signs 26 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b0438043704350434031)) = box13231_8_gram31_run0 := by decide +kernel

private theorem box13231_8_gram31_run : box13231_8_gram30_left.bind (run row13231Orientation.signs 26 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b0438043704350434031) = box13231_8_gram31_run0 :=
  box13231_8_gram31_run0_eq

def box13231_8_gram31 : Tree 12 := .close 26 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b0438043704350434031
private theorem box13231_8_gram31_checked : box13231_8_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram31_run (by decide +kernel)

private def box13231_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram30_right.bind (run row13231Orientation.signs 25 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b043804370434031))).map Grid.toRows)
private def box13231_8_gram32_run0 : Option (Grid 12) := box13231_8_gram32_run0Rows.map Grid.ofRows
private theorem box13231_8_gram32_run0_eq : (box13231_8_gram30_right.bind (run row13231Orientation.signs 25 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b043804370434031)) = box13231_8_gram32_run0 := by decide +kernel

private theorem box13231_8_gram32_run : box13231_8_gram30_right.bind (run row13231Orientation.signs 25 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b043804370434031) = box13231_8_gram32_run0 :=
  box13231_8_gram32_run0_eq

def box13231_8_gram32 : Tree 12 := .close 25 0x9062605265a192b06170b250613063b960b9a5b790a6a0b4639461949384908491748473754371435143b043804370434031
private theorem box13231_8_gram32_checked : box13231_8_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram32_run (by decide +kernel)

def box13231_8_gram30 : Tree 12 := .split 14 0x6052504354b3b3a792a6a1b4b9a4b6a476a4ba74a974a374b1748473 3 4 (56383924804038) box13231_8_gram31 box13231_8_gram32
private theorem box13231_8_gram30_checked : box13231_8_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram30_run box13231_8_gram30_left_eq box13231_8_gram30_right_eq box13231_8_gram31_checked box13231_8_gram32_checked

def box13231_8_gram28 : Tree 12 := .split 12 0x50439071b140514054b37043b3a770b4a374b04390414031 4 7 (-103116809605574) box13231_8_gram29 box13231_8_gram30
private theorem box13231_8_gram28_checked : box13231_8_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram28_run box13231_8_gram28_left_eq box13231_8_gram28_right_eq box13231_8_gram29_checked box13231_8_gram30_checked

def box13231_8_gram24 : Tree 12 := .split 5 0xa9b76497a3b4ba749174 3 4 (44999628002056) box13231_8_gram25 box13231_8_gram28
private theorem box13231_8_gram24_checked : box13231_8_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram24_run box13231_8_gram24_left_eq box13231_8_gram24_right_eq box13231_8_gram25_checked box13231_8_gram28_checked

private def box13231_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram23_right.bind (run row13231Orientation.signs 7 0x92a6a974a9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_8_gram33_run0 : Option (Grid 12) := box13231_8_gram33_run0Rows.map Grid.ofRows
private theorem box13231_8_gram33_run0_eq : (box13231_8_gram23_right.bind (run row13231Orientation.signs 7 0x92a6a974a9b7b1a7a3b4ba749174)) = box13231_8_gram33_run0 := by decide +kernel

private theorem box13231_8_gram33_run : box13231_8_gram23_right.bind (run row13231Orientation.signs 7 0x92a6a974a9b7b1a7a3b4ba749174) = box13231_8_gram33_run0 :=
  box13231_8_gram33_run0_eq

private def box13231_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram33_run0 0 0 3 4 (44999628002056) false).map Grid.toRows)
private def box13231_8_gram33_left : Option (Grid 12) := box13231_8_gram33_leftRows.map Grid.ofRows
private theorem box13231_8_gram33_left_eq : splitChild? row13231Orientation.signs box13231_8_gram33_run0 0 0 3 4 (44999628002056) false = box13231_8_gram33_left := by decide +kernel

private def box13231_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram33_run0 0 0 3 4 (44999628002056) true).map Grid.toRows)
private def box13231_8_gram33_right : Option (Grid 12) := box13231_8_gram33_rightRows.map Grid.ofRows
private theorem box13231_8_gram33_right_eq : splitChild? row13231Orientation.signs box13231_8_gram33_run0 0 0 3 4 (44999628002056) true = box13231_8_gram33_right := by decide +kernel

private def box13231_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram33_left.bind (run row13231Orientation.signs 32 0x5198a5b7538454b384539543754370434071b3a75384a35454b3a5b77183a0738453754391438143704364a8b3a7a39453849374705454b38473845375435043934190414031))).map Grid.toRows)
private def box13231_8_gram34_run0 : Option (Grid 12) := box13231_8_gram34_run0Rows.map Grid.ofRows
private theorem box13231_8_gram34_run0_eq : (box13231_8_gram33_left.bind (run row13231Orientation.signs 32 0x5198a5b7538454b384539543754370434071b3a75384a35454b3a5b77183a0738453754391438143704364a8b3a7a39453849374705454b38473845375435043934190414031)) = box13231_8_gram34_run0 := by decide +kernel

private def box13231_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram34_run0.bind (run row13231Orientation.signs 3 0x5198a5b75384))).map Grid.toRows)
private def box13231_8_gram34_run32 : Option (Grid 12) := box13231_8_gram34_run32Rows.map Grid.ofRows
private theorem box13231_8_gram34_run32_eq : (box13231_8_gram34_run0.bind (run row13231Orientation.signs 3 0x5198a5b75384)) = box13231_8_gram34_run32 := by decide +kernel

private theorem box13231_8_gram34_run : box13231_8_gram33_left.bind (run row13231Orientation.signs 35 0x5198a5b7538454b384539543754370434071b3a75384a35454b3a5b77183a0738453754391438143704364a8b3a7a39453849374705454b38473845375435043934190414031) = box13231_8_gram34_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x5198a5b7538454b384539543754370434071b3a75384a35454b3a5b77183a0738453754391438143704364a8b3a7a39453849374705454b38473845375435043934190414031 box13231_8_gram34_run0_eq (box13231_8_gram34_run32_eq)

private def box13231_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram34_run32 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box13231_8_gram34_left : Option (Grid 12) := box13231_8_gram34_leftRows.map Grid.ofRows
private theorem box13231_8_gram34_left_eq : splitChild? row13231Orientation.signs box13231_8_gram34_run32 0 0 4 7 (-80006588117722) false = box13231_8_gram34_left := by decide +kernel

private def box13231_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram34_run32 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box13231_8_gram34_right : Option (Grid 12) := box13231_8_gram34_rightRows.map Grid.ofRows
private theorem box13231_8_gram34_right_eq : splitChild? row13231Orientation.signs box13231_8_gram34_run32 0 0 4 7 (-80006588117722) true = box13231_8_gram34_right := by decide +kernel

private def box13231_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram34_left.bind (run row13231Orientation.signs 13 0xb6a495a4538454b364a9a5b7b3a792a6ba74a974a374b1745174))).map Grid.toRows)
private def box13231_8_gram35_run0 : Option (Grid 12) := box13231_8_gram35_run0Rows.map Grid.ofRows
private theorem box13231_8_gram35_run0_eq : (box13231_8_gram34_left.bind (run row13231Orientation.signs 13 0xb6a495a4538454b364a9a5b7b3a792a6ba74a974a374b1745174)) = box13231_8_gram35_run0 := by decide +kernel

private theorem box13231_8_gram35_run : box13231_8_gram34_left.bind (run row13231Orientation.signs 13 0xb6a495a4538454b364a9a5b7b3a792a6ba74a974a374b1745174) = box13231_8_gram35_run0 :=
  box13231_8_gram35_run0_eq

private def box13231_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram35_run0 0 0 3 4 (33615331200074) false).map Grid.toRows)
private def box13231_8_gram35_left : Option (Grid 12) := box13231_8_gram35_leftRows.map Grid.ofRows
private theorem box13231_8_gram35_left_eq : splitChild? row13231Orientation.signs box13231_8_gram35_run0 0 0 3 4 (33615331200074) false = box13231_8_gram35_left := by decide +kernel

private def box13231_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram35_run0 0 0 3 4 (33615331200074) true).map Grid.toRows)
private def box13231_8_gram35_right : Option (Grid 12) := box13231_8_gram35_rightRows.map Grid.ofRows
private theorem box13231_8_gram35_right_eq : splitChild? row13231Orientation.signs box13231_8_gram35_run0 0 0 3 4 (33615331200074) true = box13231_8_gram35_right := by decide +kernel

private def box13231_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram35_left.bind (run row13231Orientation.signs 32 0xa0969084a97460a384539743605265a1a071407163b961a85198a5b7b3a7a1b495a4a3946394619493845384a3745374548384738453b9437543b1439143814371438043704350434031))).map Grid.toRows)
private def box13231_8_gram36_run0 : Option (Grid 12) := box13231_8_gram36_run0Rows.map Grid.ofRows
private theorem box13231_8_gram36_run0_eq : (box13231_8_gram35_left.bind (run row13231Orientation.signs 32 0xa0969084a97460a384539743605265a1a071407163b961a85198a5b7b3a7a1b495a4a3946394619493845384a3745374548384738453b9437543b1439143814371438043704350434031)) = box13231_8_gram36_run0 := by decide +kernel

private def box13231_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram36_run0.bind (run row13231Orientation.signs 5 0xa0969084a97460a38453))).map Grid.toRows)
private def box13231_8_gram36_run32 : Option (Grid 12) := box13231_8_gram36_run32Rows.map Grid.ofRows
private theorem box13231_8_gram36_run32_eq : (box13231_8_gram36_run0.bind (run row13231Orientation.signs 5 0xa0969084a97460a38453)) = box13231_8_gram36_run32 := by decide +kernel

private theorem box13231_8_gram36_run : box13231_8_gram35_left.bind (run row13231Orientation.signs 37 0xa0969084a97460a384539743605265a1a071407163b961a85198a5b7b3a7a1b495a4a3946394619493845384a3745374548384738453b9437543b1439143814371438043704350434031) = box13231_8_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0xa0969084a97460a384539743605265a1a071407163b961a85198a5b7b3a7a1b495a4a3946394619493845384a3745374548384738453b9437543b1439143814371438043704350434031 box13231_8_gram36_run0_eq (box13231_8_gram36_run32_eq)

def box13231_8_gram36 : Tree 12 := .close 37 0xa0969084a97460a384539743605265a1a071407163b961a85198a5b7b3a7a1b495a4a3946394619493845384a3745374548384738453b9437543b1439143814371438043704350434031
private theorem box13231_8_gram36_checked : box13231_8_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram36_run (by decide +kernel)

private def box13231_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram35_right.bind (run row13231Orientation.signs 20 0xa0966094a074409390439052605292b0b25064a89384b074847384539543b0439043704350434031))).map Grid.toRows)
private def box13231_8_gram37_run0 : Option (Grid 12) := box13231_8_gram37_run0Rows.map Grid.ofRows
private theorem box13231_8_gram37_run0_eq : (box13231_8_gram35_right.bind (run row13231Orientation.signs 20 0xa0966094a074409390439052605292b0b25064a89384b074847384539543b0439043704350434031)) = box13231_8_gram37_run0 := by decide +kernel

private theorem box13231_8_gram37_run : box13231_8_gram35_right.bind (run row13231Orientation.signs 20 0xa0966094a074409390439052605292b0b25064a89384b074847384539543b0439043704350434031) = box13231_8_gram37_run0 :=
  box13231_8_gram37_run0_eq

def box13231_8_gram37 : Tree 12 := .close 20 0xa0966094a074409390439052605292b0b25064a89384b074847384539543b0439043704350434031
private theorem box13231_8_gram37_checked : box13231_8_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram37_run (by decide +kernel)

def box13231_8_gram35 : Tree 12 := .split 13 0xb6a495a4538454b364a9a5b7b3a792a6ba74a974a374b1745174 3 4 (33615331200074) box13231_8_gram36 box13231_8_gram37
private theorem box13231_8_gram35_checked : box13231_8_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram35_run box13231_8_gram35_left_eq box13231_8_gram35_right_eq box13231_8_gram36_checked box13231_8_gram37_checked

private def box13231_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram34_right.bind (run row13231Orientation.signs 32 0x80515120219792a6928572859174825454837183847384538153974395437543814350434071a2514251403121505198a5b782954385a1b495a45384a974a57493745374b17451745483847397437543704350434071))).map Grid.toRows)
private def box13231_8_gram38_run0 : Option (Grid 12) := box13231_8_gram38_run0Rows.map Grid.ofRows
private theorem box13231_8_gram38_run0_eq : (box13231_8_gram34_right.bind (run row13231Orientation.signs 32 0x80515120219792a6928572859174825454837183847384538153974395437543814350434071a2514251403121505198a5b782954385a1b495a45384a974a57493745374b17451745483847397437543704350434071)) = box13231_8_gram38_run0 := by decide +kernel

private def box13231_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram38_run0.bind (run row13231Orientation.signs 11 0x80515120219792a69285728591748254548371838473))).map Grid.toRows)
private def box13231_8_gram38_run32 : Option (Grid 12) := box13231_8_gram38_run32Rows.map Grid.ofRows
private theorem box13231_8_gram38_run32_eq : (box13231_8_gram38_run0.bind (run row13231Orientation.signs 11 0x80515120219792a69285728591748254548371838473)) = box13231_8_gram38_run32 := by decide +kernel

private theorem box13231_8_gram38_run : box13231_8_gram34_right.bind (run row13231Orientation.signs 43 0x80515120219792a6928572859174825454837183847384538153974395437543814350434071a2514251403121505198a5b782954385a1b495a45384a974a57493745374b17451745483847397437543704350434071) = box13231_8_gram38_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0x80515120219792a6928572859174825454837183847384538153974395437543814350434071a2514251403121505198a5b782954385a1b495a45384a974a57493745374b17451745483847397437543704350434071 box13231_8_gram38_run0_eq (box13231_8_gram38_run32_eq)

def box13231_8_gram38 : Tree 12 := .close 43 0x80515120219792a6928572859174825454837183847384538153974395437543814350434071a2514251403121505198a5b782954385a1b495a45384a974a57493745374b17451745483847397437543704350434071
private theorem box13231_8_gram38_checked : box13231_8_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram38_run (by decide +kernel)

def box13231_8_gram34 : Tree 12 := .split 35 0x5198a5b7538454b384539543754370434071b3a75384a35454b3a5b77183a0738453754391438143704364a8b3a7a39453849374705454b38473845375435043934190414031 4 7 (-80006588117722) box13231_8_gram35 box13231_8_gram38
private theorem box13231_8_gram34_checked : box13231_8_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram34_run box13231_8_gram34_left_eq box13231_8_gram34_right_eq box13231_8_gram35_checked box13231_8_gram38_checked

private def box13231_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram33_right.bind (run row13231Orientation.signs 8 0x5043938454b384738453a04190414031))).map Grid.toRows)
private def box13231_8_gram39_run0 : Option (Grid 12) := box13231_8_gram39_run0Rows.map Grid.ofRows
private theorem box13231_8_gram39_run0_eq : (box13231_8_gram33_right.bind (run row13231Orientation.signs 8 0x5043938454b384738453a04190414031)) = box13231_8_gram39_run0 := by decide +kernel

private theorem box13231_8_gram39_run : box13231_8_gram33_right.bind (run row13231Orientation.signs 8 0x5043938454b384738453a04190414031) = box13231_8_gram39_run0 :=
  box13231_8_gram39_run0_eq

private def box13231_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram39_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box13231_8_gram39_left : Option (Grid 12) := box13231_8_gram39_leftRows.map Grid.ofRows
private theorem box13231_8_gram39_left_eq : splitChild? row13231Orientation.signs box13231_8_gram39_run0 0 0 4 7 (-80006588117722) false = box13231_8_gram39_left := by decide +kernel

private def box13231_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram39_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box13231_8_gram39_right : Option (Grid 12) := box13231_8_gram39_rightRows.map Grid.ofRows
private theorem box13231_8_gram39_right_eq : splitChild? row13231Orientation.signs box13231_8_gram39_run0 0 0 4 7 (-80006588117722) true = box13231_8_gram39_right := by decide +kernel

private def box13231_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram39_left.bind (run row13231Orientation.signs 13 0x6052a5b77543504354b364a9b3a792a6b9a4ba74a974a3748473))).map Grid.toRows)
private def box13231_8_gram40_run0 : Option (Grid 12) := box13231_8_gram40_run0Rows.map Grid.ofRows
private theorem box13231_8_gram40_run0_eq : (box13231_8_gram39_left.bind (run row13231Orientation.signs 13 0x6052a5b77543504354b364a9b3a792a6b9a4ba74a974a3748473)) = box13231_8_gram40_run0 := by decide +kernel

private theorem box13231_8_gram40_run : box13231_8_gram39_left.bind (run row13231Orientation.signs 13 0x6052a5b77543504354b364a9b3a792a6b9a4ba74a974a3748473) = box13231_8_gram40_run0 :=
  box13231_8_gram40_run0_eq

private def box13231_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram40_run0 0 0 3 4 (56383924804038) false).map Grid.toRows)
private def box13231_8_gram40_left : Option (Grid 12) := box13231_8_gram40_leftRows.map Grid.ofRows
private theorem box13231_8_gram40_left_eq : splitChild? row13231Orientation.signs box13231_8_gram40_run0 0 0 3 4 (56383924804038) false = box13231_8_gram40_left := by decide +kernel

private def box13231_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram40_run0 0 0 3 4 (56383924804038) true).map Grid.toRows)
private def box13231_8_gram40_right : Option (Grid 12) := box13231_8_gram40_rightRows.map Grid.ofRows
private theorem box13231_8_gram40_right_eq : splitChild? row13231Orientation.signs box13231_8_gram40_run0 0 0 3 4 (56383924804038) true = box13231_8_gram40_right := by decide +kernel

private def box13231_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram40_left.bind (run row13231Orientation.signs 19 0xa096609490439052605292b0b25064a890a695a49384a074907454b38473b043704350434031))).map Grid.toRows)
private def box13231_8_gram41_run0 : Option (Grid 12) := box13231_8_gram41_run0Rows.map Grid.ofRows
private theorem box13231_8_gram41_run0_eq : (box13231_8_gram40_left.bind (run row13231Orientation.signs 19 0xa096609490439052605292b0b25064a890a695a49384a074907454b38473b043704350434031)) = box13231_8_gram41_run0 := by decide +kernel

private theorem box13231_8_gram41_run : box13231_8_gram40_left.bind (run row13231Orientation.signs 19 0xa096609490439052605292b0b25064a890a695a49384a074907454b38473b043704350434031) = box13231_8_gram41_run0 :=
  box13231_8_gram41_run0_eq

def box13231_8_gram41 : Tree 12 := .close 19 0xa096609490439052605292b0b25064a890a695a49384a074907454b38473b043704350434031
private theorem box13231_8_gram41_checked : box13231_8_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram41_run (by decide +kernel)

private def box13231_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram40_right.bind (run row13231Orientation.signs 17 0x80948043905292b08490b25090a695a49084b074a0748473b0438043704350434031))).map Grid.toRows)
private def box13231_8_gram42_run0 : Option (Grid 12) := box13231_8_gram42_run0Rows.map Grid.ofRows
private theorem box13231_8_gram42_run0_eq : (box13231_8_gram40_right.bind (run row13231Orientation.signs 17 0x80948043905292b08490b25090a695a49084b074a0748473b0438043704350434031)) = box13231_8_gram42_run0 := by decide +kernel

private theorem box13231_8_gram42_run : box13231_8_gram40_right.bind (run row13231Orientation.signs 17 0x80948043905292b08490b25090a695a49084b074a0748473b0438043704350434031) = box13231_8_gram42_run0 :=
  box13231_8_gram42_run0_eq

def box13231_8_gram42 : Tree 12 := .close 17 0x80948043905292b08490b25090a695a49084b074a0748473b0438043704350434031
private theorem box13231_8_gram42_checked : box13231_8_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram42_run (by decide +kernel)

def box13231_8_gram40 : Tree 12 := .split 13 0x6052a5b77543504354b364a9b3a792a6b9a4ba74a974a3748473 3 4 (56383924804038) box13231_8_gram41 box13231_8_gram42
private theorem box13231_8_gram40_checked : box13231_8_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram40_run box13231_8_gram40_left_eq box13231_8_gram40_right_eq box13231_8_gram41_checked box13231_8_gram42_checked

private def box13231_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram39_right.bind (run row13231Orientation.signs 32 0x409890a6a0946094a974804360528490974090a680435043605260b9607454b350439052b6a476a495a4538454b3b04364a964a8a5b7b3a792a6b9a4a394ba74a974a3749374a0749074847375437043))).map Grid.toRows)
private def box13231_8_gram43_run0 : Option (Grid 12) := box13231_8_gram43_run0Rows.map Grid.ofRows
private theorem box13231_8_gram43_run0_eq : (box13231_8_gram39_right.bind (run row13231Orientation.signs 32 0x409890a6a0946094a974804360528490974090a680435043605260b9607454b350439052b6a476a495a4538454b3b04364a964a8a5b7b3a792a6b9a4a394ba74a974a3749374a0749074847375437043)) = box13231_8_gram43_run0 := by decide +kernel

private def box13231_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram43_run0.bind (run row13231Orientation.signs 8 0x409890a6a0946094a974804360528490))).map Grid.toRows)
private def box13231_8_gram43_run32 : Option (Grid 12) := box13231_8_gram43_run32Rows.map Grid.ofRows
private theorem box13231_8_gram43_run32_eq : (box13231_8_gram43_run0.bind (run row13231Orientation.signs 8 0x409890a6a0946094a974804360528490)) = box13231_8_gram43_run32 := by decide +kernel

private theorem box13231_8_gram43_run : box13231_8_gram39_right.bind (run row13231Orientation.signs 40 0x409890a6a0946094a974804360528490974090a680435043605260b9607454b350439052b6a476a495a4538454b3b04364a964a8a5b7b3a792a6b9a4a394ba74a974a3749374a0749074847375437043) = box13231_8_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x409890a6a0946094a974804360528490974090a680435043605260b9607454b350439052b6a476a495a4538454b3b04364a964a8a5b7b3a792a6b9a4a394ba74a974a3749374a0749074847375437043 box13231_8_gram43_run0_eq (box13231_8_gram43_run32_eq)

def box13231_8_gram43 : Tree 12 := .close 40 0x409890a6a0946094a974804360528490974090a680435043605260b9607454b350439052b6a476a495a4538454b3b04364a964a8a5b7b3a792a6b9a4a394ba74a974a3749374a0749074847375437043
private theorem box13231_8_gram43_checked : box13231_8_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram43_run (by decide +kernel)

def box13231_8_gram39 : Tree 12 := .split 8 0x5043938454b384738453a04190414031 4 7 (-80006588117722) box13231_8_gram40 box13231_8_gram43
private theorem box13231_8_gram39_checked : box13231_8_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram39_run box13231_8_gram39_left_eq box13231_8_gram39_right_eq box13231_8_gram40_checked box13231_8_gram43_checked

def box13231_8_gram33 : Tree 12 := .split 7 0x92a6a974a9b7b1a7a3b4ba749174 3 4 (44999628002056) box13231_8_gram34 box13231_8_gram39
private theorem box13231_8_gram33_checked : box13231_8_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram33_run box13231_8_gram33_left_eq box13231_8_gram33_right_eq box13231_8_gram34_checked box13231_8_gram39_checked

def box13231_8_gram23 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-91561698861648) box13231_8_gram24 box13231_8_gram33
theorem box13231_8_gram23_checked : box13231_8_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram23_run box13231_8_gram23_left_eq box13231_8_gram23_right_eq box13231_8_gram24_checked box13231_8_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
