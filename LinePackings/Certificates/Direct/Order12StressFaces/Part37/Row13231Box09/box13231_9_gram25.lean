module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

/-! # Gram checks for row 13231 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram24_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_9_gram25_run0 : Option (Grid 12) := box13231_9_gram25_run0Rows.map Grid.ofRows
private theorem box13231_9_gram25_run0_eq : (box13231_9_gram24_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_9_gram25_run0 := by decide +kernel

private theorem box13231_9_gram25_run : box13231_9_gram24_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_9_gram25_run0 :=
  box13231_9_gram25_run0_eq

private def box13231_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram25_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box13231_9_gram25_left : Option (Grid 12) := box13231_9_gram25_leftRows.map Grid.ofRows
private theorem box13231_9_gram25_left_eq : splitChild? row13231Orientation.signs box13231_9_gram25_run0 0 0 4 7 (-92379220116637) false = box13231_9_gram25_left := by decide +kernel

private def box13231_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram25_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box13231_9_gram25_right : Option (Grid 12) := box13231_9_gram25_rightRows.map Grid.ofRows
private theorem box13231_9_gram25_right_eq : splitChild? row13231Orientation.signs box13231_9_gram25_run0 0 0 4 7 (-92379220116637) true = box13231_9_gram25_right := by decide +kernel

private def box13231_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram25_left.bind (run row13231Orientation.signs 6 0xa9b7b1a76497a3b4ba749174))).map Grid.toRows)
private def box13231_9_gram26_run0 : Option (Grid 12) := box13231_9_gram26_run0Rows.map Grid.ofRows
private theorem box13231_9_gram26_run0_eq : (box13231_9_gram25_left.bind (run row13231Orientation.signs 6 0xa9b7b1a76497a3b4ba749174)) = box13231_9_gram26_run0 := by decide +kernel

private theorem box13231_9_gram26_run : box13231_9_gram25_left.bind (run row13231Orientation.signs 6 0xa9b7b1a76497a3b4ba749174) = box13231_9_gram26_run0 :=
  box13231_9_gram26_run0_eq

private def box13231_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram26_run0 0 0 3 4 (45842348950986) false).map Grid.toRows)
private def box13231_9_gram26_left : Option (Grid 12) := box13231_9_gram26_leftRows.map Grid.ofRows
private theorem box13231_9_gram26_left_eq : splitChild? row13231Orientation.signs box13231_9_gram26_run0 0 0 3 4 (45842348950986) false = box13231_9_gram26_left := by decide +kernel

private def box13231_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram26_run0 0 0 3 4 (45842348950986) true).map Grid.toRows)
private def box13231_9_gram26_right : Option (Grid 12) := box13231_9_gram26_rightRows.map Grid.ofRows
private theorem box13231_9_gram26_right_eq : splitChild? row13231Orientation.signs box13231_9_gram26_run0 0 0 3 4 (45842348950986) true = box13231_9_gram26_right := by decide +kernel

private def box13231_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram26_left.bind (run row13231Orientation.signs 20 0x54b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374a374b05454b37543504390414031))).map Grid.toRows)
private def box13231_9_gram27_run0 : Option (Grid 12) := box13231_9_gram27_run0Rows.map Grid.ofRows
private theorem box13231_9_gram27_run0_eq : (box13231_9_gram26_left.bind (run row13231Orientation.signs 20 0x54b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374a374b05454b37543504390414031)) = box13231_9_gram27_run0 := by decide +kernel

private theorem box13231_9_gram27_run : box13231_9_gram26_left.bind (run row13231Orientation.signs 20 0x54b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374a374b05454b37543504390414031) = box13231_9_gram27_run0 :=
  box13231_9_gram27_run0_eq

private def box13231_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram27_run0 0 0 4 7 (-103889522325758) false).map Grid.toRows)
private def box13231_9_gram27_left : Option (Grid 12) := box13231_9_gram27_leftRows.map Grid.ofRows
private theorem box13231_9_gram27_left_eq : splitChild? row13231Orientation.signs box13231_9_gram27_run0 0 0 4 7 (-103889522325758) false = box13231_9_gram27_left := by decide +kernel

private def box13231_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram27_run0 0 0 4 7 (-103889522325758) true).map Grid.toRows)
private def box13231_9_gram27_right : Option (Grid 12) := box13231_9_gram27_rightRows.map Grid.ofRows
private theorem box13231_9_gram27_right_eq : splitChild? row13231Orientation.signs box13231_9_gram27_run0 0 0 4 7 (-103889522325758) true = box13231_9_gram27_right := by decide +kernel

private def box13231_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram27_left.bind (run row13231Orientation.signs 32 0x70a6a0967096605276a176906170613060b9b0a790a6a09650436052a071a1b4a0b4b9a4b6a476a465a46194a974b17454b3b0439071a9b7a5b7b3a763a7b1a76497a3b4ba7491747543))).map Grid.toRows)
private def box13231_9_gram28_run0 : Option (Grid 12) := box13231_9_gram28_run0Rows.map Grid.ofRows
private theorem box13231_9_gram28_run0_eq : (box13231_9_gram27_left.bind (run row13231Orientation.signs 32 0x70a6a0967096605276a176906170613060b9b0a790a6a09650436052a071a1b4a0b4b9a4b6a476a465a46194a974b17454b3b0439071a9b7a5b7b3a763a7b1a76497a3b4ba7491747543)) = box13231_9_gram28_run0 := by decide +kernel

private def box13231_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram28_run0.bind (run row13231Orientation.signs 5 0x70a6a0967096605276a1))).map Grid.toRows)
private def box13231_9_gram28_run32 : Option (Grid 12) := box13231_9_gram28_run32Rows.map Grid.ofRows
private theorem box13231_9_gram28_run32_eq : (box13231_9_gram28_run0.bind (run row13231Orientation.signs 5 0x70a6a0967096605276a1)) = box13231_9_gram28_run32 := by decide +kernel

private theorem box13231_9_gram28_run : box13231_9_gram27_left.bind (run row13231Orientation.signs 37 0x70a6a0967096605276a176906170613060b9b0a790a6a09650436052a071a1b4a0b4b9a4b6a476a465a46194a974b17454b3b0439071a9b7a5b7b3a763a7b1a76497a3b4ba7491747543) = box13231_9_gram28_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x70a6a0967096605276a176906170613060b9b0a790a6a09650436052a071a1b4a0b4b9a4b6a476a465a46194a974b17454b3b0439071a9b7a5b7b3a763a7b1a76497a3b4ba7491747543 box13231_9_gram28_run0_eq (box13231_9_gram28_run32_eq)

def box13231_9_gram28 : Tree 12 := .close 37 0x70a6a0967096605276a176906170613060b9b0a790a6a09650436052a071a1b4a0b4b9a4b6a476a465a46194a974b17454b3b0439071a9b7a5b7b3a763a7b1a76497a3b4ba7491747543
private theorem box13231_9_gram28_checked : box13231_9_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram28_run (by decide +kernel)

private def box13231_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram27_right.bind (run row13231Orientation.signs 32 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3754350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b476a461945384ba74a974b17491745174847375437043))).map Grid.toRows)
private def box13231_9_gram29_run0 : Option (Grid 12) := box13231_9_gram29_run0Rows.map Grid.ofRows
private theorem box13231_9_gram29_run0_eq : (box13231_9_gram27_right.bind (run row13231Orientation.signs 32 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3754350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b476a461945384ba74a974b17491745174847375437043)) = box13231_9_gram29_run0 := by decide +kernel

private def box13231_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram29_run0.bind (run row13231Orientation.signs 32 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3))).map Grid.toRows)
private def box13231_9_gram29_run32 : Option (Grid 12) := box13231_9_gram29_run32Rows.map Grid.ofRows
private theorem box13231_9_gram29_run32_eq : (box13231_9_gram29_run0.bind (run row13231Orientation.signs 32 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3)) = box13231_9_gram29_run32 := by decide +kernel

private def box13231_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram29_run32.bind (run row13231Orientation.signs 18 0x60949084405350435062605265a16471849061704098a5b764976197609791a690766194))).map Grid.toRows)
private def box13231_9_gram29_run64 : Option (Grid 12) := box13231_9_gram29_run64Rows.map Grid.ofRows
private theorem box13231_9_gram29_run64_eq : (box13231_9_gram29_run32.bind (run row13231Orientation.signs 18 0x60949084405350435062605265a16471849061704098a5b764976197609791a690766194)) = box13231_9_gram29_run64 := by decide +kernel

private theorem box13231_9_gram29_run : box13231_9_gram27_right.bind (run row13231Orientation.signs 82 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3754350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b476a461945384ba74a974b17491745174847375437043) = box13231_9_gram29_run64 :=
  run_from_eq row13231Orientation.signs 32 50 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3754350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b476a461945384ba74a974b17491745174847375437043 box13231_9_gram29_run0_eq (run_from_eq row13231Orientation.signs 32 18 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3 box13231_9_gram29_run32_eq (box13231_9_gram29_run64_eq))

def box13231_9_gram29 : Tree 12 := .close 82 0x60949084405350435062605265a16471849061704098a5b764976197609791a69076619460747543514370435043605276a19071407164709170617090a6a0b465a46194538454b3b04370435043605276a191706120a5b7b3a790a6a3b465a4538454b3754350436052a07190714071a5b7b3a7a3b4a0b465a4538454b37543704350434071a5b7b3a7a3b4a1b476a461945384ba74a974b17491745174847375437043
private theorem box13231_9_gram29_checked : box13231_9_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram29_run (by decide +kernel)

def box13231_9_gram27 : Tree 12 := .split 20 0x54b3704350435120b3a7a35454b370b3b043a5b7b3a7a3b4b374a374b05454b37543504390414031 4 7 (-103889522325758) box13231_9_gram28 box13231_9_gram29
private theorem box13231_9_gram27_checked : box13231_9_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram27_run box13231_9_gram27_left_eq box13231_9_gram27_right_eq box13231_9_gram28_checked box13231_9_gram29_checked

private def box13231_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram26_right.bind (run row13231Orientation.signs 14 0x907170435043b140514070b454b3b0435043b3a7a374a04190414031))).map Grid.toRows)
private def box13231_9_gram30_run0 : Option (Grid 12) := box13231_9_gram30_run0Rows.map Grid.ofRows
private theorem box13231_9_gram30_run0_eq : (box13231_9_gram26_right.bind (run row13231Orientation.signs 14 0x907170435043b140514070b454b3b0435043b3a7a374a04190414031)) = box13231_9_gram30_run0 := by decide +kernel

private theorem box13231_9_gram30_run : box13231_9_gram26_right.bind (run row13231Orientation.signs 14 0x907170435043b140514070b454b3b0435043b3a7a374a04190414031) = box13231_9_gram30_run0 :=
  box13231_9_gram30_run0_eq

private def box13231_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram30_run0 0 0 4 7 (-103889522325758) false).map Grid.toRows)
private def box13231_9_gram30_left : Option (Grid 12) := box13231_9_gram30_leftRows.map Grid.ofRows
private theorem box13231_9_gram30_left_eq : splitChild? row13231Orientation.signs box13231_9_gram30_run0 0 0 4 7 (-103889522325758) false = box13231_9_gram30_left := by decide +kernel

private def box13231_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram30_run0 0 0 4 7 (-103889522325758) true).map Grid.toRows)
private def box13231_9_gram30_right : Option (Grid 12) := box13231_9_gram30_rightRows.map Grid.ofRows
private theorem box13231_9_gram30_right_eq : splitChild? row13231Orientation.signs box13231_9_gram30_run0 0 0 4 7 (-103889522325758) true = box13231_9_gram30_right := by decide +kernel

private def box13231_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram30_left.bind (run row13231Orientation.signs 32 0x40989076708460748043605276a184906170612060b990b690a6a0b465a4a5b354b350436052b3a7a3b4a1b4b9a4b6a476a465a46194a974a5b354b3b1438043a9b7a5b7b3a76497a3b4ba74a374b1749174907484737543))).map Grid.toRows)
private def box13231_9_gram31_run0 : Option (Grid 12) := box13231_9_gram31_run0Rows.map Grid.ofRows
private theorem box13231_9_gram31_run0_eq : (box13231_9_gram30_left.bind (run row13231Orientation.signs 32 0x40989076708460748043605276a184906170612060b990b690a6a0b465a4a5b354b350436052b3a7a3b4a1b4b9a4b6a476a465a46194a974a5b354b3b1438043a9b7a5b7b3a76497a3b4ba74a374b1749174907484737543)) = box13231_9_gram31_run0 := by decide +kernel

private def box13231_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram31_run0.bind (run row13231Orientation.signs 12 0x40989076708460748043605276a184906170612060b990b6))).map Grid.toRows)
private def box13231_9_gram31_run32 : Option (Grid 12) := box13231_9_gram31_run32Rows.map Grid.ofRows
private theorem box13231_9_gram31_run32_eq : (box13231_9_gram31_run0.bind (run row13231Orientation.signs 12 0x40989076708460748043605276a184906170612060b990b6)) = box13231_9_gram31_run32 := by decide +kernel

private theorem box13231_9_gram31_run : box13231_9_gram30_left.bind (run row13231Orientation.signs 44 0x40989076708460748043605276a184906170612060b990b690a6a0b465a4a5b354b350436052b3a7a3b4a1b4b9a4b6a476a465a46194a974a5b354b3b1438043a9b7a5b7b3a76497a3b4ba74a374b1749174907484737543) = box13231_9_gram31_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x40989076708460748043605276a184906170612060b990b690a6a0b465a4a5b354b350436052b3a7a3b4a1b4b9a4b6a476a465a46194a974a5b354b3b1438043a9b7a5b7b3a76497a3b4ba74a374b1749174907484737543 box13231_9_gram31_run0_eq (box13231_9_gram31_run32_eq)

def box13231_9_gram31 : Tree 12 := .close 44 0x40989076708460748043605276a184906170612060b990b690a6a0b465a4a5b354b350436052b3a7a3b4a1b4b9a4b6a476a465a46194a974a5b354b3b1438043a9b7a5b7b3a76497a3b4ba74a374b1749174907484737543
private theorem box13231_9_gram31_checked : box13231_9_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram31_run (by decide +kernel)

private def box13231_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram30_right.bind (run row13231Orientation.signs 23 0x60b990a660525043a0b454b3b043b3a7a3b46074b3a792a6b9a4b6a476a4ba74a974a374b174a074907484737043))).map Grid.toRows)
private def box13231_9_gram32_run0 : Option (Grid 12) := box13231_9_gram32_run0Rows.map Grid.ofRows
private theorem box13231_9_gram32_run0_eq : (box13231_9_gram30_right.bind (run row13231Orientation.signs 23 0x60b990a660525043a0b454b3b043b3a7a3b46074b3a792a6b9a4b6a476a4ba74a974a374b174a074907484737043)) = box13231_9_gram32_run0 := by decide +kernel

private theorem box13231_9_gram32_run : box13231_9_gram30_right.bind (run row13231Orientation.signs 23 0x60b990a660525043a0b454b3b043b3a7a3b46074b3a792a6b9a4b6a476a4ba74a974a374b174a074907484737043) = box13231_9_gram32_run0 :=
  box13231_9_gram32_run0_eq

private def box13231_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram32_run0 0 0 3 4 (57104819995522) false).map Grid.toRows)
private def box13231_9_gram32_left : Option (Grid 12) := box13231_9_gram32_leftRows.map Grid.ofRows
private theorem box13231_9_gram32_left_eq : splitChild? row13231Orientation.signs box13231_9_gram32_run0 0 0 3 4 (57104819995522) false = box13231_9_gram32_left := by decide +kernel

private def box13231_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram32_run0 0 0 3 4 (57104819995522) true).map Grid.toRows)
private def box13231_9_gram32_right : Option (Grid 12) := box13231_9_gram32_rightRows.map Grid.ofRows
private theorem box13231_9_gram32_right_eq : splitChild? row13231Orientation.signs box13231_9_gram32_run0 0 0 3 4 (57104819995522) true = box13231_9_gram32_right := by decide +kernel

private def box13231_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram32_left.bind (run row13231Orientation.signs 29 0x9062605265a192b06170b250613063b960b9a5b7b3a790a6a3b4a1b4a0b4639461949384908491748473754371435143b0438043704350434031))).map Grid.toRows)
private def box13231_9_gram33_run0 : Option (Grid 12) := box13231_9_gram33_run0Rows.map Grid.ofRows
private theorem box13231_9_gram33_run0_eq : (box13231_9_gram32_left.bind (run row13231Orientation.signs 29 0x9062605265a192b06170b250613063b960b9a5b7b3a790a6a3b4a1b4a0b4639461949384908491748473754371435143b0438043704350434031)) = box13231_9_gram33_run0 := by decide +kernel

private theorem box13231_9_gram33_run : box13231_9_gram32_left.bind (run row13231Orientation.signs 29 0x9062605265a192b06170b250613063b960b9a5b7b3a790a6a3b4a1b4a0b4639461949384908491748473754371435143b0438043704350434031) = box13231_9_gram33_run0 :=
  box13231_9_gram33_run0_eq

def box13231_9_gram33 : Tree 12 := .close 29 0x9062605265a192b06170b250613063b960b9a5b7b3a790a6a3b4a1b4a0b4639461949384908491748473754371435143b0438043704350434031
private theorem box13231_9_gram33_checked : box13231_9_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram33_run (by decide +kernel)

private def box13231_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram32_right.bind (run row13231Orientation.signs 13 0xa296a2b392b3b25332b0b250b3a7a3b493848473b04350434031))).map Grid.toRows)
private def box13231_9_gram34_run0 : Option (Grid 12) := box13231_9_gram34_run0Rows.map Grid.ofRows
private theorem box13231_9_gram34_run0_eq : (box13231_9_gram32_right.bind (run row13231Orientation.signs 13 0xa296a2b392b3b25332b0b250b3a7a3b493848473b04350434031)) = box13231_9_gram34_run0 := by decide +kernel

private theorem box13231_9_gram34_run : box13231_9_gram32_right.bind (run row13231Orientation.signs 13 0xa296a2b392b3b25332b0b250b3a7a3b493848473b04350434031) = box13231_9_gram34_run0 :=
  box13231_9_gram34_run0_eq

def box13231_9_gram34 : Tree 12 := .close 13 0xa296a2b392b3b25332b0b250b3a7a3b493848473b04350434031
private theorem box13231_9_gram34_checked : box13231_9_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram34_run (by decide +kernel)

def box13231_9_gram32 : Tree 12 := .split 23 0x60b990a660525043a0b454b3b043b3a7a3b46074b3a792a6b9a4b6a476a4ba74a974a374b174a074907484737043 3 4 (57104819995522) box13231_9_gram33 box13231_9_gram34
private theorem box13231_9_gram32_checked : box13231_9_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram32_run box13231_9_gram32_left_eq box13231_9_gram32_right_eq box13231_9_gram33_checked box13231_9_gram34_checked

def box13231_9_gram30 : Tree 12 := .split 14 0x907170435043b140514070b454b3b0435043b3a7a374a04190414031 4 7 (-103889522325758) box13231_9_gram31 box13231_9_gram32
private theorem box13231_9_gram30_checked : box13231_9_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram30_run box13231_9_gram30_left_eq box13231_9_gram30_right_eq box13231_9_gram31_checked box13231_9_gram32_checked

def box13231_9_gram26 : Tree 12 := .split 6 0xa9b7b1a76497a3b4ba749174 3 4 (45842348950986) box13231_9_gram27 box13231_9_gram30
private theorem box13231_9_gram26_checked : box13231_9_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram26_run box13231_9_gram26_left_eq box13231_9_gram26_right_eq box13231_9_gram27_checked box13231_9_gram30_checked

private def box13231_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram25_right.bind (run row13231Orientation.signs 7 0x51b4b174a9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_9_gram35_run0 : Option (Grid 12) := box13231_9_gram35_run0Rows.map Grid.ofRows
private theorem box13231_9_gram35_run0_eq : (box13231_9_gram25_right.bind (run row13231Orientation.signs 7 0x51b4b174a9b7b1a7a3b4ba749174)) = box13231_9_gram35_run0 := by decide +kernel

private theorem box13231_9_gram35_run : box13231_9_gram25_right.bind (run row13231Orientation.signs 7 0x51b4b174a9b7b1a7a3b4ba749174) = box13231_9_gram35_run0 :=
  box13231_9_gram35_run0_eq

private def box13231_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram35_run0 0 0 3 4 (45842348950986) false).map Grid.toRows)
private def box13231_9_gram35_left : Option (Grid 12) := box13231_9_gram35_leftRows.map Grid.ofRows
private theorem box13231_9_gram35_left_eq : splitChild? row13231Orientation.signs box13231_9_gram35_run0 0 0 3 4 (45842348950986) false = box13231_9_gram35_left := by decide +kernel

private def box13231_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram35_run0 0 0 3 4 (45842348950986) true).map Grid.toRows)
private def box13231_9_gram35_right : Option (Grid 12) := box13231_9_gram35_rightRows.map Grid.ofRows
private theorem box13231_9_gram35_right_eq : splitChild? row13231Orientation.signs box13231_9_gram35_run0 0 0 3 4 (45842348950986) true = box13231_9_gram35_right := by decide +kernel

private def box13231_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram35_left.bind (run row13231Orientation.signs 20 0x4071538454b38453b3a79374a354a0737043a5b793845384705454b3847384537543504390414031))).map Grid.toRows)
private def box13231_9_gram36_run0 : Option (Grid 12) := box13231_9_gram36_run0Rows.map Grid.ofRows
private theorem box13231_9_gram36_run0_eq : (box13231_9_gram35_left.bind (run row13231Orientation.signs 20 0x4071538454b38453b3a79374a354a0737043a5b793845384705454b3847384537543504390414031)) = box13231_9_gram36_run0 := by decide +kernel

private theorem box13231_9_gram36_run : box13231_9_gram35_left.bind (run row13231Orientation.signs 20 0x4071538454b38453b3a79374a354a0737043a5b793845384705454b3847384537543504390414031) = box13231_9_gram36_run0 :=
  box13231_9_gram36_run0_eq

private def box13231_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram36_run0 0 0 4 7 (-80868917907517) false).map Grid.toRows)
private def box13231_9_gram36_left : Option (Grid 12) := box13231_9_gram36_leftRows.map Grid.ofRows
private theorem box13231_9_gram36_left_eq : splitChild? row13231Orientation.signs box13231_9_gram36_run0 0 0 4 7 (-80868917907517) false = box13231_9_gram36_left := by decide +kernel

private def box13231_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram36_run0 0 0 4 7 (-80868917907517) true).map Grid.toRows)
private def box13231_9_gram36_right : Option (Grid 12) := box13231_9_gram36_rightRows.map Grid.ofRows
private theorem box13231_9_gram36_right_eq : splitChild? row13231Orientation.signs box13231_9_gram36_run0 0 0 4 7 (-80868917907517) true = box13231_9_gram36_right := by decide +kernel

private def box13231_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram36_left.bind (run row13231Orientation.signs 14 0x538454b3a5b7b3a7b0a792a6b9a4ba74a974a374b1745174a0747543))).map Grid.toRows)
private def box13231_9_gram37_run0 : Option (Grid 12) := box13231_9_gram37_run0Rows.map Grid.ofRows
private theorem box13231_9_gram37_run0_eq : (box13231_9_gram36_left.bind (run row13231Orientation.signs 14 0x538454b3a5b7b3a7b0a792a6b9a4ba74a974a374b1745174a0747543)) = box13231_9_gram37_run0 := by decide +kernel

private theorem box13231_9_gram37_run : box13231_9_gram36_left.bind (run row13231Orientation.signs 14 0x538454b3a5b7b3a7b0a792a6b9a4ba74a974a374b1745174a0747543) = box13231_9_gram37_run0 :=
  box13231_9_gram37_run0_eq

private def box13231_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram37_run0 0 0 3 4 (34579877906450) false).map Grid.toRows)
private def box13231_9_gram37_left : Option (Grid 12) := box13231_9_gram37_leftRows.map Grid.ofRows
private theorem box13231_9_gram37_left_eq : splitChild? row13231Orientation.signs box13231_9_gram37_run0 0 0 3 4 (34579877906450) false = box13231_9_gram37_left := by decide +kernel

private def box13231_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram37_run0 0 0 3 4 (34579877906450) true).map Grid.toRows)
private def box13231_9_gram37_right : Option (Grid 12) := box13231_9_gram37_rightRows.map Grid.ofRows
private theorem box13231_9_gram37_right_eq : splitChild? row13231Orientation.signs box13231_9_gram37_run0 0 0 3 4 (34579877906450) true = box13231_9_gram37_right := by decide +kernel

private def box13231_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram37_left.bind (run row13231Orientation.signs 32 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543a2514251b25021505198a5b7b3a7b0a750878295a1b495a4a39493845384a974a574a07454838473845397437543b143914381437143b0438043704350434031))).map Grid.toRows)
private def box13231_9_gram38_run0 : Option (Grid 12) := box13231_9_gram38_run0Rows.map Grid.ofRows
private theorem box13231_9_gram38_run0_eq : (box13231_9_gram37_left.bind (run row13231Orientation.signs 32 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543a2514251b25021505198a5b7b3a7b0a750878295a1b495a4a39493845384a974a574a07454838473845397437543b143914381437143b0438043704350434031)) = box13231_9_gram38_run0 := by decide +kernel

private def box13231_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram38_run0.bind (run row13231Orientation.signs 14 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543))).map Grid.toRows)
private def box13231_9_gram38_run32 : Option (Grid 12) := box13231_9_gram38_run32Rows.map Grid.ofRows
private theorem box13231_9_gram38_run32_eq : (box13231_9_gram38_run0.bind (run row13231Orientation.signs 14 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543)) = box13231_9_gram38_run32 := by decide +kernel

private theorem box13231_9_gram38_run : box13231_9_gram37_left.bind (run row13231Orientation.signs 46 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543a2514251b25021505198a5b7b3a7b0a750878295a1b495a4a39493845384a974a574a07454838473845397437543b143914381437143b0438043704350434031) = box13231_9_gram38_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543a2514251b25021505198a5b7b3a7b0a750878295a1b495a4a39493845384a974a574a07454838473845397437543b143914381437143b0438043704350434031 box13231_9_gram38_run0_eq (box13231_9_gram38_run32_eq)

def box13231_9_gram38 : Tree 12 := .close 46 0x312032b9b3a7219792a67285a3949384825454b38453b94397437543a2514251b25021505198a5b7b3a7b0a750878295a1b495a4a39493845384a974a574a07454838473845397437543b143914381437143b0438043704350434031
private theorem box13231_9_gram38_checked : box13231_9_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram38_run (by decide +kernel)

private def box13231_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram37_right.bind (run row13231Orientation.signs 32 0x20b9b29892a690a6829595a460948254b853b943b8439543b043904390526052a071a251425192b0b250215064a85198a5b7b3a7a1b493845384a374b174b07471838473845395437543b1439143814371435143b0439043704350434031))).map Grid.toRows)
private def box13231_9_gram39_run0 : Option (Grid 12) := box13231_9_gram39_run0Rows.map Grid.ofRows
private theorem box13231_9_gram39_run0_eq : (box13231_9_gram37_right.bind (run row13231Orientation.signs 32 0x20b9b29892a690a6829595a460948254b853b943b8439543b043904390526052a071a251425192b0b250215064a85198a5b7b3a7a1b493845384a374b174b07471838473845395437543b1439143814371435143b0439043704350434031)) = box13231_9_gram39_run0 := by decide +kernel

private def box13231_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram39_run0.bind (run row13231Orientation.signs 15 0x20b9b29892a690a6829595a460948254b853b943b8439543b04390439052))).map Grid.toRows)
private def box13231_9_gram39_run32 : Option (Grid 12) := box13231_9_gram39_run32Rows.map Grid.ofRows
private theorem box13231_9_gram39_run32_eq : (box13231_9_gram39_run0.bind (run row13231Orientation.signs 15 0x20b9b29892a690a6829595a460948254b853b943b8439543b04390439052)) = box13231_9_gram39_run32 := by decide +kernel

private theorem box13231_9_gram39_run : box13231_9_gram37_right.bind (run row13231Orientation.signs 47 0x20b9b29892a690a6829595a460948254b853b943b8439543b043904390526052a071a251425192b0b250215064a85198a5b7b3a7a1b493845384a374b174b07471838473845395437543b1439143814371435143b0439043704350434031) = box13231_9_gram39_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0x20b9b29892a690a6829595a460948254b853b943b8439543b043904390526052a071a251425192b0b250215064a85198a5b7b3a7a1b493845384a374b174b07471838473845395437543b1439143814371435143b0439043704350434031 box13231_9_gram39_run0_eq (box13231_9_gram39_run32_eq)

def box13231_9_gram39 : Tree 12 := .close 47 0x20b9b29892a690a6829595a460948254b853b943b8439543b043904390526052a071a251425192b0b250215064a85198a5b7b3a7a1b493845384a374b174b07471838473845395437543b1439143814371435143b0439043704350434031
private theorem box13231_9_gram39_checked : box13231_9_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram39_run (by decide +kernel)

def box13231_9_gram37 : Tree 12 := .split 14 0x538454b3a5b7b3a7b0a792a6b9a4ba74a974a374b1745174a0747543 3 4 (34579877906450) box13231_9_gram38 box13231_9_gram39
private theorem box13231_9_gram37_checked : box13231_9_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram37_run box13231_9_gram37_left_eq box13231_9_gram37_right_eq box13231_9_gram38_checked box13231_9_gram39_checked

private def box13231_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram36_right.bind (run row13231Orientation.signs 32 0xa096a0946094a0744093905260529271907140717251215065a4a974a574917451745483718351838153974395437543914381437043504372a1407164a964a8a5b792a6a1b45384a97493745374b1745174548384738453974375437043))).map Grid.toRows)
private def box13231_9_gram40_run0 : Option (Grid 12) := box13231_9_gram40_run0Rows.map Grid.ofRows
private theorem box13231_9_gram40_run0_eq : (box13231_9_gram36_right.bind (run row13231Orientation.signs 32 0xa096a0946094a0744093905260529271907140717251215065a4a974a574917451745483718351838153974395437543914381437043504372a1407164a964a8a5b792a6a1b45384a97493745374b1745174548384738453974375437043)) = box13231_9_gram40_run0 := by decide +kernel

private def box13231_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram40_run0.bind (run row13231Orientation.signs 15 0xa096a0946094a0744093905260529271907140717251215065a4a974a574))).map Grid.toRows)
private def box13231_9_gram40_run32 : Option (Grid 12) := box13231_9_gram40_run32Rows.map Grid.ofRows
private theorem box13231_9_gram40_run32_eq : (box13231_9_gram40_run0.bind (run row13231Orientation.signs 15 0xa096a0946094a0744093905260529271907140717251215065a4a974a574)) = box13231_9_gram40_run32 := by decide +kernel

private theorem box13231_9_gram40_run : box13231_9_gram36_right.bind (run row13231Orientation.signs 47 0xa096a0946094a0744093905260529271907140717251215065a4a974a574917451745483718351838153974395437543914381437043504372a1407164a964a8a5b792a6a1b45384a97493745374b1745174548384738453974375437043) = box13231_9_gram40_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0xa096a0946094a0744093905260529271907140717251215065a4a974a574917451745483718351838153974395437543914381437043504372a1407164a964a8a5b792a6a1b45384a97493745374b1745174548384738453974375437043 box13231_9_gram40_run0_eq (box13231_9_gram40_run32_eq)

def box13231_9_gram40 : Tree 12 := .close 47 0xa096a0946094a0744093905260529271907140717251215065a4a974a574917451745483718351838153974395437543914381437043504372a1407164a964a8a5b792a6a1b45384a97493745374b1745174548384738453974375437043
private theorem box13231_9_gram40_checked : box13231_9_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram40_run (by decide +kernel)

def box13231_9_gram36 : Tree 12 := .split 20 0x4071538454b38453b3a79374a354a0737043a5b793845384705454b3847384537543504390414031 4 7 (-80868917907517) box13231_9_gram37 box13231_9_gram40
private theorem box13231_9_gram36_checked : box13231_9_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram36_run box13231_9_gram36_left_eq box13231_9_gram36_right_eq box13231_9_gram37_checked box13231_9_gram40_checked

private def box13231_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram35_right.bind (run row13231Orientation.signs 10 0x504354b38043b3a7a0b4a374b074845390414031))).map Grid.toRows)
private def box13231_9_gram41_run0 : Option (Grid 12) := box13231_9_gram41_run0Rows.map Grid.ofRows
private theorem box13231_9_gram41_run0_eq : (box13231_9_gram35_right.bind (run row13231Orientation.signs 10 0x504354b38043b3a7a0b4a374b074845390414031)) = box13231_9_gram41_run0 := by decide +kernel

private theorem box13231_9_gram41_run : box13231_9_gram35_right.bind (run row13231Orientation.signs 10 0x504354b38043b3a7a0b4a374b074845390414031) = box13231_9_gram41_run0 :=
  box13231_9_gram41_run0_eq

private def box13231_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram41_run0 0 0 4 7 (-80868917907517) false).map Grid.toRows)
private def box13231_9_gram41_left : Option (Grid 12) := box13231_9_gram41_leftRows.map Grid.ofRows
private theorem box13231_9_gram41_left_eq : splitChild? row13231Orientation.signs box13231_9_gram41_run0 0 0 4 7 (-80868917907517) false = box13231_9_gram41_left := by decide +kernel

private def box13231_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram41_run0 0 0 4 7 (-80868917907517) true).map Grid.toRows)
private def box13231_9_gram41_right : Option (Grid 12) := box13231_9_gram41_rightRows.map Grid.ofRows
private theorem box13231_9_gram41_right_eq : splitChild? row13231Orientation.signs box13231_9_gram41_run0 0 0 4 7 (-80868917907517) true = box13231_9_gram41_right := by decide +kernel

private def box13231_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram41_left.bind (run row13231Orientation.signs 11 0x6052a5b77543504354b392a6b9a4b6a4ba74a974b374))).map Grid.toRows)
private def box13231_9_gram42_run0 : Option (Grid 12) := box13231_9_gram42_run0Rows.map Grid.ofRows
private theorem box13231_9_gram42_run0_eq : (box13231_9_gram41_left.bind (run row13231Orientation.signs 11 0x6052a5b77543504354b392a6b9a4b6a4ba74a974b374)) = box13231_9_gram42_run0 := by decide +kernel

private theorem box13231_9_gram42_run : box13231_9_gram41_left.bind (run row13231Orientation.signs 11 0x6052a5b77543504354b392a6b9a4b6a4ba74a974b374) = box13231_9_gram42_run0 :=
  box13231_9_gram42_run0_eq

private def box13231_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram42_run0 0 0 3 4 (57104819995522) false).map Grid.toRows)
private def box13231_9_gram42_left : Option (Grid 12) := box13231_9_gram42_leftRows.map Grid.ofRows
private theorem box13231_9_gram42_left_eq : splitChild? row13231Orientation.signs box13231_9_gram42_run0 0 0 3 4 (57104819995522) false = box13231_9_gram42_left := by decide +kernel

private def box13231_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram42_run0 0 0 3 4 (57104819995522) true).map Grid.toRows)
private def box13231_9_gram42_right : Option (Grid 12) := box13231_9_gram42_rightRows.map Grid.ofRows
private theorem box13231_9_gram42_right_eq : splitChild? row13231Orientation.signs box13231_9_gram42_run0 0 0 3 4 (57104819995522) true = box13231_9_gram42_right := by decide +kernel

private def box13231_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram42_left.bind (run row13231Orientation.signs 22 0x90a6a096609490439052605292b0b25060b964a890a695a4a58493849084b074a0748473b043704350434031))).map Grid.toRows)
private def box13231_9_gram43_run0 : Option (Grid 12) := box13231_9_gram43_run0Rows.map Grid.ofRows
private theorem box13231_9_gram43_run0_eq : (box13231_9_gram42_left.bind (run row13231Orientation.signs 22 0x90a6a096609490439052605292b0b25060b964a890a695a4a58493849084b074a0748473b043704350434031)) = box13231_9_gram43_run0 := by decide +kernel

private theorem box13231_9_gram43_run : box13231_9_gram42_left.bind (run row13231Orientation.signs 22 0x90a6a096609490439052605292b0b25060b964a890a695a4a58493849084b074a0748473b043704350434031) = box13231_9_gram43_run0 :=
  box13231_9_gram43_run0_eq

def box13231_9_gram43 : Tree 12 := .close 22 0x90a6a096609490439052605292b0b25060b964a890a695a4a58493849084b074a0748473b043704350434031
private theorem box13231_9_gram43_checked : box13231_9_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram43_run (by decide +kernel)

private def box13231_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram42_right.bind (run row13231Orientation.signs 22 0x409890a6a0966094904380439052605292b0b25060b964a890a6a0b495a4938490748473b043704350434031))).map Grid.toRows)
private def box13231_9_gram44_run0 : Option (Grid 12) := box13231_9_gram44_run0Rows.map Grid.ofRows
private theorem box13231_9_gram44_run0_eq : (box13231_9_gram42_right.bind (run row13231Orientation.signs 22 0x409890a6a0966094904380439052605292b0b25060b964a890a6a0b495a4938490748473b043704350434031)) = box13231_9_gram44_run0 := by decide +kernel

private theorem box13231_9_gram44_run : box13231_9_gram42_right.bind (run row13231Orientation.signs 22 0x409890a6a0966094904380439052605292b0b25060b964a890a6a0b495a4938490748473b043704350434031) = box13231_9_gram44_run0 :=
  box13231_9_gram44_run0_eq

def box13231_9_gram44 : Tree 12 := .close 22 0x409890a6a0966094904380439052605292b0b25060b964a890a6a0b495a4938490748473b043704350434031
private theorem box13231_9_gram44_checked : box13231_9_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram44_run (by decide +kernel)

def box13231_9_gram42 : Tree 12 := .split 11 0x6052a5b77543504354b392a6b9a4b6a4ba74a974b374 3 4 (57104819995522) box13231_9_gram43 box13231_9_gram44
private theorem box13231_9_gram42_checked : box13231_9_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram42_run box13231_9_gram42_left_eq box13231_9_gram42_right_eq box13231_9_gram43_checked box13231_9_gram44_checked

private def box13231_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram41_right.bind (run row13231Orientation.signs 32 0x874384904310409890a6a09460949084a97480438490974090a660948043849090a6605260b9607450439052b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4a974a374a0749074847375437043))).map Grid.toRows)
private def box13231_9_gram45_run0 : Option (Grid 12) := box13231_9_gram45_run0Rows.map Grid.ofRows
private theorem box13231_9_gram45_run0_eq : (box13231_9_gram41_right.bind (run row13231Orientation.signs 32 0x874384904310409890a6a09460949084a97480438490974090a660948043849090a6605260b9607450439052b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4a974a374a0749074847375437043)) = box13231_9_gram45_run0 := by decide +kernel

private def box13231_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram45_run0.bind (run row13231Orientation.signs 8 0x874384904310409890a6a09460949084))).map Grid.toRows)
private def box13231_9_gram45_run32 : Option (Grid 12) := box13231_9_gram45_run32Rows.map Grid.ofRows
private theorem box13231_9_gram45_run32_eq : (box13231_9_gram45_run0.bind (run row13231Orientation.signs 8 0x874384904310409890a6a09460949084)) = box13231_9_gram45_run32 := by decide +kernel

private theorem box13231_9_gram45_run : box13231_9_gram41_right.bind (run row13231Orientation.signs 40 0x874384904310409890a6a09460949084a97480438490974090a660948043849090a6605260b9607450439052b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4a974a374a0749074847375437043) = box13231_9_gram45_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x874384904310409890a6a09460949084a97480438490974090a660948043849090a6605260b9607450439052b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4a974a374a0749074847375437043 box13231_9_gram45_run0_eq (box13231_9_gram45_run32_eq)

def box13231_9_gram45 : Tree 12 := .close 40 0x874384904310409890a6a09460949084a97480438490974090a660948043849090a6605260b9607450439052b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4a974a374a0749074847375437043
private theorem box13231_9_gram45_checked : box13231_9_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram45_run (by decide +kernel)

def box13231_9_gram41 : Tree 12 := .split 10 0x504354b38043b3a7a0b4a374b074845390414031 4 7 (-80868917907517) box13231_9_gram42 box13231_9_gram45
private theorem box13231_9_gram41_checked : box13231_9_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram41_run box13231_9_gram41_left_eq box13231_9_gram41_right_eq box13231_9_gram42_checked box13231_9_gram45_checked

def box13231_9_gram35 : Tree 12 := .split 7 0x51b4b174a9b7b1a7a3b4ba749174 3 4 (45842348950986) box13231_9_gram36 box13231_9_gram41
private theorem box13231_9_gram35_checked : box13231_9_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram35_run box13231_9_gram35_left_eq box13231_9_gram35_right_eq box13231_9_gram36_checked box13231_9_gram41_checked

def box13231_9_gram25 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-92379220116637) box13231_9_gram26 box13231_9_gram35
theorem box13231_9_gram25_checked : box13231_9_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram25_run box13231_9_gram25_left_eq box13231_9_gram25_right_eq box13231_9_gram26_checked box13231_9_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
