module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram366_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_10_gram436_run0 : Option (Grid 12) := box27034_10_gram436_run0Rows.map Grid.ofRows
private theorem box27034_10_gram436_run0_eq : (box27034_10_gram366_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_10_gram436_run0 := by decide +kernel

private theorem box27034_10_gram436_run : box27034_10_gram366_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_10_gram436_run0 :=
  box27034_10_gram436_run0_eq

private def box27034_10_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram436_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box27034_10_gram436_left : Option (Grid 12) := box27034_10_gram436_leftRows.map Grid.ofRows
private theorem box27034_10_gram436_left_eq : splitChild? row27034Orientation.signs box27034_10_gram436_run0 0 0 4 6 (-116128698489512) false = box27034_10_gram436_left := by decide +kernel

private def box27034_10_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram436_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box27034_10_gram436_right : Option (Grid 12) := box27034_10_gram436_rightRows.map Grid.ofRows
private theorem box27034_10_gram436_right_eq : splitChild? row27034Orientation.signs box27034_10_gram436_run0 0 0 4 6 (-116128698489512) true = box27034_10_gram436_right := by decide +kernel

private def box27034_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram436_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_10_gram437_run0 : Option (Grid 12) := box27034_10_gram437_run0Rows.map Grid.ofRows
private theorem box27034_10_gram437_run0_eq : (box27034_10_gram436_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_10_gram437_run0 := by decide +kernel

private theorem box27034_10_gram437_run : box27034_10_gram436_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_10_gram437_run0 :=
  box27034_10_gram437_run0_eq

private def box27034_10_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram437_run0 0 0 0 11 (160961508263774) false).map Grid.toRows)
private def box27034_10_gram437_left : Option (Grid 12) := box27034_10_gram437_leftRows.map Grid.ofRows
private theorem box27034_10_gram437_left_eq : splitChild? row27034Orientation.signs box27034_10_gram437_run0 0 0 0 11 (160961508263774) false = box27034_10_gram437_left := by decide +kernel

private def box27034_10_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram437_run0 0 0 0 11 (160961508263774) true).map Grid.toRows)
private def box27034_10_gram437_right : Option (Grid 12) := box27034_10_gram437_rightRows.map Grid.ofRows
private theorem box27034_10_gram437_right_eq : splitChild? row27034Orientation.signs box27034_10_gram437_run0 0 0 0 11 (160961508263774) true = box27034_10_gram437_right := by decide +kernel

private theorem box27034_10_gram438_run : box27034_10_gram437_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram437_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram437_left

private def box27034_10_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram437_left 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram438_left : Option (Grid 12) := box27034_10_gram438_leftRows.map Grid.ofRows
private theorem box27034_10_gram438_left_eq : splitChild? row27034Orientation.signs box27034_10_gram437_left 0 0 0 6 (161990188302143) false = box27034_10_gram438_left := by decide +kernel

private def box27034_10_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram437_left 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram438_right : Option (Grid 12) := box27034_10_gram438_rightRows.map Grid.ofRows
private theorem box27034_10_gram438_right_eq : splitChild? row27034Orientation.signs box27034_10_gram437_left 0 0 0 6 (161990188302143) true = box27034_10_gram438_right := by decide +kernel

private theorem box27034_10_gram439_run : box27034_10_gram438_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram438_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram438_left

private def box27034_10_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram438_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram439_left : Option (Grid 12) := box27034_10_gram439_leftRows.map Grid.ofRows
private theorem box27034_10_gram439_left_eq : splitChild? row27034Orientation.signs box27034_10_gram438_left 0 0 4 6 (-161990188302143) false = box27034_10_gram439_left := by decide +kernel

private def box27034_10_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram438_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram439_right : Option (Grid 12) := box27034_10_gram439_rightRows.map Grid.ofRows
private theorem box27034_10_gram439_right_eq : splitChild? row27034Orientation.signs box27034_10_gram438_left 0 0 4 6 (-161990188302143) true = box27034_10_gram439_right := by decide +kernel

private def box27034_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram439_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_10_gram440_run0 : Option (Grid 12) := box27034_10_gram440_run0Rows.map Grid.ofRows
private theorem box27034_10_gram440_run0_eq : (box27034_10_gram439_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_10_gram440_run0 := by decide +kernel

private theorem box27034_10_gram440_run : box27034_10_gram439_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_10_gram440_run0 :=
  box27034_10_gram440_run0_eq

private def box27034_10_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram440_run0 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram440_left : Option (Grid 12) := box27034_10_gram440_leftRows.map Grid.ofRows
private theorem box27034_10_gram440_left_eq : splitChild? row27034Orientation.signs box27034_10_gram440_run0 0 0 0 11 (137516423338274) false = box27034_10_gram440_left := by decide +kernel

private def box27034_10_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram440_run0 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram440_right : Option (Grid 12) := box27034_10_gram440_rightRows.map Grid.ofRows
private theorem box27034_10_gram440_right_eq : splitChild? row27034Orientation.signs box27034_10_gram440_run0 0 0 0 11 (137516423338274) true = box27034_10_gram440_right := by decide +kernel

private def box27034_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram440_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_10_gram441_run0 : Option (Grid 12) := box27034_10_gram441_run0Rows.map Grid.ofRows
private theorem box27034_10_gram441_run0_eq : (box27034_10_gram440_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_10_gram441_run0 := by decide +kernel

private theorem box27034_10_gram441_run : box27034_10_gram440_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_10_gram441_run0 :=
  box27034_10_gram441_run0_eq

private def box27034_10_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram441_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram441_left : Option (Grid 12) := box27034_10_gram441_leftRows.map Grid.ofRows
private theorem box27034_10_gram441_left_eq : splitChild? row27034Orientation.signs box27034_10_gram441_run0 0 0 0 6 (139059443395827) false = box27034_10_gram441_left := by decide +kernel

private def box27034_10_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram441_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram441_right : Option (Grid 12) := box27034_10_gram441_rightRows.map Grid.ofRows
private theorem box27034_10_gram441_right_eq : splitChild? row27034Orientation.signs box27034_10_gram441_run0 0 0 0 6 (139059443395827) true = box27034_10_gram441_right := by decide +kernel

private def box27034_10_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram441_left.bind (run row27034Orientation.signs 32 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b342312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_10_gram442_run0 : Option (Grid 12) := box27034_10_gram442_run0Rows.map Grid.ofRows
private theorem box27034_10_gram442_run0_eq : (box27034_10_gram441_left.bind (run row27034Orientation.signs 32 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b342312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340)) = box27034_10_gram442_run0 := by decide +kernel

private def box27034_10_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram442_run0.bind (run row27034Orientation.signs 20 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210))).map Grid.toRows)
private def box27034_10_gram442_run32 : Option (Grid 12) := box27034_10_gram442_run32Rows.map Grid.ofRows
private theorem box27034_10_gram442_run32_eq : (box27034_10_gram442_run0.bind (run row27034Orientation.signs 20 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210)) = box27034_10_gram442_run32 := by decide +kernel

private theorem box27034_10_gram442_run : box27034_10_gram441_left.bind (run row27034Orientation.signs 52 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b342312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340) = box27034_10_gram442_run32 :=
  run_from_eq row27034Orientation.signs 32 20 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b342312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340 box27034_10_gram442_run0_eq (box27034_10_gram442_run32_eq)

private def box27034_10_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram442_run32 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram442_left : Option (Grid 12) := box27034_10_gram442_leftRows.map Grid.ofRows
private theorem box27034_10_gram442_left_eq : splitChild? row27034Orientation.signs box27034_10_gram442_run32 0 0 4 6 (-184920933208459) false = box27034_10_gram442_left := by decide +kernel

private def box27034_10_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram442_run32 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram442_right : Option (Grid 12) := box27034_10_gram442_rightRows.map Grid.ofRows
private theorem box27034_10_gram442_right_eq : splitChild? row27034Orientation.signs box27034_10_gram442_run32 0 0 4 6 (-184920933208459) true = box27034_10_gram442_right := by decide +kernel

private def box27034_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram442_left.bind (run row27034Orientation.signs 10 0x32403210429692b4b96332414231634021403210))).map Grid.toRows)
private def box27034_10_gram443_run0 : Option (Grid 12) := box27034_10_gram443_run0Rows.map Grid.ofRows
private theorem box27034_10_gram443_run0_eq : (box27034_10_gram442_left.bind (run row27034Orientation.signs 10 0x32403210429692b4b96332414231634021403210)) = box27034_10_gram443_run0 := by decide +kernel

private theorem box27034_10_gram443_run : box27034_10_gram442_left.bind (run row27034Orientation.signs 10 0x32403210429692b4b96332414231634021403210) = box27034_10_gram443_run0 :=
  box27034_10_gram443_run0_eq

def box27034_10_gram443 : Tree 12 := .close 10 0x32403210429692b4b96332414231634021403210
private theorem box27034_10_gram443_checked : box27034_10_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram442_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram443_run (by decide +kernel)

private def box27034_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram442_right.bind (run row27034Orientation.signs 5 0x429692b4b96342606340))).map Grid.toRows)
private def box27034_10_gram444_run0 : Option (Grid 12) := box27034_10_gram444_run0Rows.map Grid.ofRows
private theorem box27034_10_gram444_run0_eq : (box27034_10_gram442_right.bind (run row27034Orientation.signs 5 0x429692b4b96342606340)) = box27034_10_gram444_run0 := by decide +kernel

private theorem box27034_10_gram444_run : box27034_10_gram442_right.bind (run row27034Orientation.signs 5 0x429692b4b96342606340) = box27034_10_gram444_run0 :=
  box27034_10_gram444_run0_eq

def box27034_10_gram444 : Tree 12 := .close 5 0x429692b4b96342606340
private theorem box27034_10_gram444_checked : box27034_10_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram442_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram444_run (by decide +kernel)

def box27034_10_gram442 : Tree 12 := .split 52 0x429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b3423121403210429692b342312140321042312140429692b342312140321042312140429692b3b9634231b410b3103210429621b0b1209364b2606340 4 6 (-184920933208459) box27034_10_gram443 box27034_10_gram444
private theorem box27034_10_gram442_checked : box27034_10_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram441_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram442_run box27034_10_gram442_left_eq box27034_10_gram442_right_eq box27034_10_gram443_checked box27034_10_gram444_checked

private def box27034_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram441_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b31032104296936421b0b260b16063406120))).map Grid.toRows)
private def box27034_10_gram445_run0 : Option (Grid 12) := box27034_10_gram445_run0Rows.map Grid.ofRows
private theorem box27034_10_gram445_run0_eq : (box27034_10_gram441_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b31032104296936421b0b260b16063406120)) = box27034_10_gram445_run0 := by decide +kernel

private theorem box27034_10_gram445_run : box27034_10_gram441_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b31032104296936421b0b260b16063406120) = box27034_10_gram445_run0 :=
  box27034_10_gram445_run0_eq

def box27034_10_gram445 : Tree 12 := .close 21 0x32403210429692b4324142312140b410429692b3b9634231b31032104296936421b0b260b16063406120
private theorem box27034_10_gram445_checked : box27034_10_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram441_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram445_run (by decide +kernel)

def box27034_10_gram441 : Tree 12 := .split 1 0xb140 0 6 (139059443395827) box27034_10_gram442 box27034_10_gram445
private theorem box27034_10_gram441_checked : box27034_10_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram440_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram441_run box27034_10_gram441_left_eq box27034_10_gram441_right_eq box27034_10_gram442_checked box27034_10_gram445_checked

private def box27034_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram440_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130))).map Grid.toRows)
private def box27034_10_gram446_run0 : Option (Grid 12) := box27034_10_gram446_run0Rows.map Grid.ofRows
private theorem box27034_10_gram446_run0_eq : (box27034_10_gram440_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130)) = box27034_10_gram446_run0 := by decide +kernel

private theorem box27034_10_gram446_run : box27034_10_gram440_right.bind (run row27034Orientation.signs 8 0x4296b310321021b0b120b210b260b130) = box27034_10_gram446_run0 :=
  box27034_10_gram446_run0_eq

private def box27034_10_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram446_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram446_left : Option (Grid 12) := box27034_10_gram446_leftRows.map Grid.ofRows
private theorem box27034_10_gram446_left_eq : splitChild? row27034Orientation.signs box27034_10_gram446_run0 0 0 0 6 (139059443395827) false = box27034_10_gram446_left := by decide +kernel

private def box27034_10_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram446_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram446_right : Option (Grid 12) := box27034_10_gram446_rightRows.map Grid.ofRows
private theorem box27034_10_gram446_right_eq : splitChild? row27034Orientation.signs box27034_10_gram446_run0 0 0 0 6 (139059443395827) true = box27034_10_gram446_right := by decide +kernel

private def box27034_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram446_left.bind (run row27034Orientation.signs 29 0x32403210429692b4b9633241423121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160))).map Grid.toRows)
private def box27034_10_gram447_run0 : Option (Grid 12) := box27034_10_gram447_run0Rows.map Grid.ofRows
private theorem box27034_10_gram447_run0_eq : (box27034_10_gram446_left.bind (run row27034Orientation.signs 29 0x32403210429692b4b9633241423121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160)) = box27034_10_gram447_run0 := by decide +kernel

private theorem box27034_10_gram447_run : box27034_10_gram446_left.bind (run row27034Orientation.signs 29 0x32403210429692b4b9633241423121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160) = box27034_10_gram447_run0 :=
  box27034_10_gram447_run0_eq

def box27034_10_gram447 : Tree 12 := .close 29 0x32403210429692b4b9633241423121403210429693b492b4b96342312140b410b3103210429692b3b963423121b0b120b310321021b0b260b160
private theorem box27034_10_gram447_checked : box27034_10_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram446_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram447_run (by decide +kernel)

private def box27034_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram446_right.bind (run row27034Orientation.signs 24 0x3194916261323240214042303210429692b4324121404230b4103210429692b3b963423132b021b0b260b16063406120))).map Grid.toRows)
private def box27034_10_gram448_run0 : Option (Grid 12) := box27034_10_gram448_run0Rows.map Grid.ofRows
private theorem box27034_10_gram448_run0_eq : (box27034_10_gram446_right.bind (run row27034Orientation.signs 24 0x3194916261323240214042303210429692b4324121404230b4103210429692b3b963423132b021b0b260b16063406120)) = box27034_10_gram448_run0 := by decide +kernel

private theorem box27034_10_gram448_run : box27034_10_gram446_right.bind (run row27034Orientation.signs 24 0x3194916261323240214042303210429692b4324121404230b4103210429692b3b963423132b021b0b260b16063406120) = box27034_10_gram448_run0 :=
  box27034_10_gram448_run0_eq

def box27034_10_gram448 : Tree 12 := .close 24 0x3194916261323240214042303210429692b4324121404230b4103210429692b3b963423132b021b0b260b16063406120
private theorem box27034_10_gram448_checked : box27034_10_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram446_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram448_run (by decide +kernel)

def box27034_10_gram446 : Tree 12 := .split 8 0x4296b310321021b0b120b210b260b130 0 6 (139059443395827) box27034_10_gram447 box27034_10_gram448
private theorem box27034_10_gram446_checked : box27034_10_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram440_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram446_run box27034_10_gram446_left_eq box27034_10_gram446_right_eq box27034_10_gram447_checked box27034_10_gram448_checked

def box27034_10_gram440 : Tree 12 := .split 4 0x9364b49663946340 0 11 (137516423338274) box27034_10_gram441 box27034_10_gram446
private theorem box27034_10_gram440_checked : box27034_10_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram439_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram440_run box27034_10_gram440_left_eq box27034_10_gram440_right_eq box27034_10_gram441_checked box27034_10_gram446_checked

private theorem box27034_10_gram449_run : box27034_10_gram439_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram439_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram439_right

private def box27034_10_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram439_right 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram449_left : Option (Grid 12) := box27034_10_gram449_leftRows.map Grid.ofRows
private theorem box27034_10_gram449_left_eq : splitChild? row27034Orientation.signs box27034_10_gram439_right 0 0 0 11 (137516423338274) false = box27034_10_gram449_left := by decide +kernel

private def box27034_10_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram439_right 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram449_right : Option (Grid 12) := box27034_10_gram449_rightRows.map Grid.ofRows
private theorem box27034_10_gram449_right_eq : splitChild? row27034Orientation.signs box27034_10_gram439_right 0 0 0 11 (137516423338274) true = box27034_10_gram449_right := by decide +kernel

private def box27034_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram449_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_10_gram450_run0 : Option (Grid 12) := box27034_10_gram450_run0Rows.map Grid.ofRows
private theorem box27034_10_gram450_run0_eq : (box27034_10_gram449_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_10_gram450_run0 := by decide +kernel

private theorem box27034_10_gram450_run : box27034_10_gram449_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_10_gram450_run0 :=
  box27034_10_gram450_run0_eq

private def box27034_10_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram450_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram450_left : Option (Grid 12) := box27034_10_gram450_leftRows.map Grid.ofRows
private theorem box27034_10_gram450_left_eq : splitChild? row27034Orientation.signs box27034_10_gram450_run0 0 0 0 6 (139059443395827) false = box27034_10_gram450_left := by decide +kernel

private def box27034_10_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram450_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram450_right : Option (Grid 12) := box27034_10_gram450_rightRows.map Grid.ofRows
private theorem box27034_10_gram450_right_eq : splitChild? row27034Orientation.signs box27034_10_gram450_run0 0 0 0 6 (139059443395827) true = box27034_10_gram450_right := by decide +kernel

private def box27034_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram450_left.bind (run row27034Orientation.signs 3 0x631061b0b260))).map Grid.toRows)
private def box27034_10_gram451_run0 : Option (Grid 12) := box27034_10_gram451_run0Rows.map Grid.ofRows
private theorem box27034_10_gram451_run0_eq : (box27034_10_gram450_left.bind (run row27034Orientation.signs 3 0x631061b0b260)) = box27034_10_gram451_run0 := by decide +kernel

private theorem box27034_10_gram451_run : box27034_10_gram450_left.bind (run row27034Orientation.signs 3 0x631061b0b260) = box27034_10_gram451_run0 :=
  box27034_10_gram451_run0_eq

private def box27034_10_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram451_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram451_left : Option (Grid 12) := box27034_10_gram451_leftRows.map Grid.ofRows
private theorem box27034_10_gram451_left_eq : splitChild? row27034Orientation.signs box27034_10_gram451_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram451_left := by decide +kernel

private def box27034_10_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram451_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram451_right : Option (Grid 12) := box27034_10_gram451_rightRows.map Grid.ofRows
private theorem box27034_10_gram451_right_eq : splitChild? row27034Orientation.signs box27034_10_gram451_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram451_right := by decide +kernel

private def box27034_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram451_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140))).map Grid.toRows)
private def box27034_10_gram452_run0 : Option (Grid 12) := box27034_10_gram452_run0Rows.map Grid.ofRows
private theorem box27034_10_gram452_run0_eq : (box27034_10_gram451_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140)) = box27034_10_gram452_run0 := by decide +kernel

private theorem box27034_10_gram452_run : box27034_10_gram451_left.bind (run row27034Orientation.signs 12 0xb29492b3b96342b0b460b410b31063109364b16063406140) = box27034_10_gram452_run0 :=
  box27034_10_gram452_run0_eq

def box27034_10_gram452 : Tree 12 := .close 12 0xb29492b3b96342b0b460b410b31063109364b16063406140
private theorem box27034_10_gram452_checked : box27034_10_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram451_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram452_run (by decide +kernel)

private def box27034_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram451_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_10_gram453_run0 : Option (Grid 12) := box27034_10_gram453_run0Rows.map Grid.ofRows
private theorem box27034_10_gram453_run0_eq : (box27034_10_gram451_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_10_gram453_run0 := by decide +kernel

private theorem box27034_10_gram453_run : box27034_10_gram451_right.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_10_gram453_run0 :=
  box27034_10_gram453_run0_eq

def box27034_10_gram453 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_10_gram453_checked : box27034_10_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram451_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram453_run (by decide +kernel)

def box27034_10_gram451 : Tree 12 := .split 3 0x631061b0b260 4 6 (-139059443395828) box27034_10_gram452 box27034_10_gram453
private theorem box27034_10_gram451_checked : box27034_10_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram451_run box27034_10_gram451_left_eq box27034_10_gram451_right_eq box27034_10_gram452_checked box27034_10_gram453_checked

private def box27034_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram450_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120))).map Grid.toRows)
private def box27034_10_gram454_run0 : Option (Grid 12) := box27034_10_gram454_run0Rows.map Grid.ofRows
private theorem box27034_10_gram454_run0_eq : (box27034_10_gram450_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120)) = box27034_10_gram454_run0 := by decide +kernel

private theorem box27034_10_gram454_run : box27034_10_gram450_right.bind (run row27034Orientation.signs 4 0xb410b120b2606120) = box27034_10_gram454_run0 :=
  box27034_10_gram454_run0_eq

private def box27034_10_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram454_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram454_left : Option (Grid 12) := box27034_10_gram454_leftRows.map Grid.ofRows
private theorem box27034_10_gram454_left_eq : splitChild? row27034Orientation.signs box27034_10_gram454_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram454_left := by decide +kernel

private def box27034_10_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram454_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram454_right : Option (Grid 12) := box27034_10_gram454_rightRows.map Grid.ofRows
private theorem box27034_10_gram454_right_eq : splitChild? row27034Orientation.signs box27034_10_gram454_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram454_right := by decide +kernel

private def box27034_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram454_left.bind (run row27034Orientation.signs 16 0x429692b4b96492b3b963b4606340b410b310b496639493644260b16063406140))).map Grid.toRows)
private def box27034_10_gram455_run0 : Option (Grid 12) := box27034_10_gram455_run0Rows.map Grid.ofRows
private theorem box27034_10_gram455_run0_eq : (box27034_10_gram454_left.bind (run row27034Orientation.signs 16 0x429692b4b96492b3b963b4606340b410b310b496639493644260b16063406140)) = box27034_10_gram455_run0 := by decide +kernel

private theorem box27034_10_gram455_run : box27034_10_gram454_left.bind (run row27034Orientation.signs 16 0x429692b4b96492b3b963b4606340b410b310b496639493644260b16063406140) = box27034_10_gram455_run0 :=
  box27034_10_gram455_run0_eq

def box27034_10_gram455 : Tree 12 := .close 16 0x429692b4b96492b3b963b4606340b410b310b496639493644260b16063406140
private theorem box27034_10_gram455_checked : box27034_10_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram454_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram455_run (by decide +kernel)

private def box27034_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram454_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_10_gram456_run0 : Option (Grid 12) := box27034_10_gram456_run0Rows.map Grid.ofRows
private theorem box27034_10_gram456_run0_eq : (box27034_10_gram454_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340)) = box27034_10_gram456_run0 := by decide +kernel

private theorem box27034_10_gram456_run : box27034_10_gram454_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340) = box27034_10_gram456_run0 :=
  box27034_10_gram456_run0_eq

def box27034_10_gram456 : Tree 12 := .close 8 0x209692b490b4b964906342b0b4606340
private theorem box27034_10_gram456_checked : box27034_10_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram454_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram456_run (by decide +kernel)

def box27034_10_gram454 : Tree 12 := .split 4 0xb410b120b2606120 4 6 (-139059443395828) box27034_10_gram455 box27034_10_gram456
private theorem box27034_10_gram454_checked : box27034_10_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram450_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram454_run box27034_10_gram454_left_eq box27034_10_gram454_right_eq box27034_10_gram455_checked box27034_10_gram456_checked

def box27034_10_gram450 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (139059443395827) box27034_10_gram451 box27034_10_gram454
private theorem box27034_10_gram450_checked : box27034_10_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram449_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram450_run box27034_10_gram450_left_eq box27034_10_gram450_right_eq box27034_10_gram451_checked box27034_10_gram454_checked

private def box27034_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram449_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130))).map Grid.toRows)
private def box27034_10_gram457_run0 : Option (Grid 12) := box27034_10_gram457_run0Rows.map Grid.ofRows
private theorem box27034_10_gram457_run0_eq : (box27034_10_gram449_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130)) = box27034_10_gram457_run0 := by decide +kernel

private theorem box27034_10_gram457_run : box27034_10_gram449_right.bind (run row27034Orientation.signs 10 0x423121b0b120b2104210321021b0b260b430b130) = box27034_10_gram457_run0 :=
  box27034_10_gram457_run0_eq

private def box27034_10_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram457_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram457_left : Option (Grid 12) := box27034_10_gram457_leftRows.map Grid.ofRows
private theorem box27034_10_gram457_left_eq : splitChild? row27034Orientation.signs box27034_10_gram457_run0 0 0 0 6 (139059443395827) false = box27034_10_gram457_left := by decide +kernel

private def box27034_10_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram457_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram457_right : Option (Grid 12) := box27034_10_gram457_rightRows.map Grid.ofRows
private theorem box27034_10_gram457_right_eq : splitChild? row27034Orientation.signs box27034_10_gram457_run0 0 0 0 6 (139059443395827) true = box27034_10_gram457_right := by decide +kernel

private def box27034_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram457_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260))).map Grid.toRows)
private def box27034_10_gram458_run0 : Option (Grid 12) := box27034_10_gram458_run0Rows.map Grid.ofRows
private theorem box27034_10_gram458_run0_eq : (box27034_10_gram457_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260)) = box27034_10_gram458_run0 := by decide +kernel

private theorem box27034_10_gram458_run : box27034_10_gram457_left.bind (run row27034Orientation.signs 4 0x42b6b460b2604260) = box27034_10_gram458_run0 :=
  box27034_10_gram458_run0_eq

def box27034_10_gram458 : Tree 12 := .close 4 0x42b6b460b2604260
private theorem box27034_10_gram458_checked : box27034_10_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram457_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram458_run (by decide +kernel)

private def box27034_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram457_right.bind (run row27034Orientation.signs 13 0x6420429692b3b9639364b3106310321061b0b2604260b1606120))).map Grid.toRows)
private def box27034_10_gram459_run0 : Option (Grid 12) := box27034_10_gram459_run0Rows.map Grid.ofRows
private theorem box27034_10_gram459_run0_eq : (box27034_10_gram457_right.bind (run row27034Orientation.signs 13 0x6420429692b3b9639364b3106310321061b0b2604260b1606120)) = box27034_10_gram459_run0 := by decide +kernel

private theorem box27034_10_gram459_run : box27034_10_gram457_right.bind (run row27034Orientation.signs 13 0x6420429692b3b9639364b3106310321061b0b2604260b1606120) = box27034_10_gram459_run0 :=
  box27034_10_gram459_run0_eq

def box27034_10_gram459 : Tree 12 := .close 13 0x6420429692b3b9639364b3106310321061b0b2604260b1606120
private theorem box27034_10_gram459_checked : box27034_10_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram457_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram459_run (by decide +kernel)

def box27034_10_gram457 : Tree 12 := .split 10 0x423121b0b120b2104210321021b0b260b430b130 0 6 (139059443395827) box27034_10_gram458 box27034_10_gram459
private theorem box27034_10_gram457_checked : box27034_10_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram449_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram457_run box27034_10_gram457_left_eq box27034_10_gram457_right_eq box27034_10_gram458_checked box27034_10_gram459_checked

def box27034_10_gram449 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram450 box27034_10_gram457
private theorem box27034_10_gram449_checked : box27034_10_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram439_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram449_run box27034_10_gram449_left_eq box27034_10_gram449_right_eq box27034_10_gram450_checked box27034_10_gram457_checked

def box27034_10_gram439 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram440 box27034_10_gram449
private theorem box27034_10_gram439_checked : box27034_10_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram439_run box27034_10_gram439_left_eq box27034_10_gram439_right_eq box27034_10_gram440_checked box27034_10_gram449_checked

private def box27034_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram438_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_10_gram460_run0 : Option (Grid 12) := box27034_10_gram460_run0Rows.map Grid.ofRows
private theorem box27034_10_gram460_run0_eq : (box27034_10_gram438_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_10_gram460_run0 := by decide +kernel

private theorem box27034_10_gram460_run : box27034_10_gram438_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_10_gram460_run0 :=
  box27034_10_gram460_run0_eq

private def box27034_10_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram460_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram460_left : Option (Grid 12) := box27034_10_gram460_leftRows.map Grid.ofRows
private theorem box27034_10_gram460_left_eq : splitChild? row27034Orientation.signs box27034_10_gram460_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram460_left := by decide +kernel

private def box27034_10_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram460_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram460_right : Option (Grid 12) := box27034_10_gram460_rightRows.map Grid.ofRows
private theorem box27034_10_gram460_right_eq : splitChild? row27034Orientation.signs box27034_10_gram460_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram460_right := by decide +kernel

private def box27034_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram460_left.bind (run row27034Orientation.signs 24 0x6321324021404230321042963296936492b3b96342616431b2603260216063406140b310936464316031631063946140))).map Grid.toRows)
private def box27034_10_gram461_run0 : Option (Grid 12) := box27034_10_gram461_run0Rows.map Grid.ofRows
private theorem box27034_10_gram461_run0_eq : (box27034_10_gram460_left.bind (run row27034Orientation.signs 24 0x6321324021404230321042963296936492b3b96342616431b2603260216063406140b310936464316031631063946140)) = box27034_10_gram461_run0 := by decide +kernel

private theorem box27034_10_gram461_run : box27034_10_gram460_left.bind (run row27034Orientation.signs 24 0x6321324021404230321042963296936492b3b96342616431b2603260216063406140b310936464316031631063946140) = box27034_10_gram461_run0 :=
  box27034_10_gram461_run0_eq

def box27034_10_gram461 : Tree 12 := .close 24 0x6321324021404230321042963296936492b3b96342616431b2603260216063406140b310936464316031631063946140
private theorem box27034_10_gram461_checked : box27034_10_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram460_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram461_run (by decide +kernel)

private theorem box27034_10_gram462_run : box27034_10_gram460_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram460_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram460_right

private def box27034_10_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram460_right 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram462_left : Option (Grid 12) := box27034_10_gram462_leftRows.map Grid.ofRows
private theorem box27034_10_gram462_left_eq : splitChild? row27034Orientation.signs box27034_10_gram460_right 0 0 0 11 (137516423338274) false = box27034_10_gram462_left := by decide +kernel

private def box27034_10_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram460_right 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram462_right : Option (Grid 12) := box27034_10_gram462_rightRows.map Grid.ofRows
private theorem box27034_10_gram462_right_eq : splitChild? row27034Orientation.signs box27034_10_gram460_right 0 0 0 11 (137516423338274) true = box27034_10_gram462_right := by decide +kernel

private def box27034_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram462_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_10_gram463_run0 : Option (Grid 12) := box27034_10_gram463_run0Rows.map Grid.ofRows
private theorem box27034_10_gram463_run0_eq : (box27034_10_gram462_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_10_gram463_run0 := by decide +kernel

private theorem box27034_10_gram463_run : box27034_10_gram462_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_10_gram463_run0 :=
  box27034_10_gram463_run0_eq

private def box27034_10_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram463_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram463_left : Option (Grid 12) := box27034_10_gram463_leftRows.map Grid.ofRows
private theorem box27034_10_gram463_left_eq : splitChild? row27034Orientation.signs box27034_10_gram463_run0 0 0 0 6 (184920933208458) false = box27034_10_gram463_left := by decide +kernel

private def box27034_10_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram463_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram463_right : Option (Grid 12) := box27034_10_gram463_rightRows.map Grid.ofRows
private theorem box27034_10_gram463_right_eq : splitChild? row27034Orientation.signs box27034_10_gram463_run0 0 0 0 6 (184920933208458) true = box27034_10_gram463_right := by decide +kernel

private def box27034_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram463_left.bind (run row27034Orientation.signs 14 0x429692b3b9644231b410b310321021b0b120936432b021b0b2606340))).map Grid.toRows)
private def box27034_10_gram464_run0 : Option (Grid 12) := box27034_10_gram464_run0Rows.map Grid.ofRows
private theorem box27034_10_gram464_run0_eq : (box27034_10_gram463_left.bind (run row27034Orientation.signs 14 0x429692b3b9644231b410b310321021b0b120936432b021b0b2606340)) = box27034_10_gram464_run0 := by decide +kernel

private theorem box27034_10_gram464_run : box27034_10_gram463_left.bind (run row27034Orientation.signs 14 0x429692b3b9644231b410b310321021b0b120936432b021b0b2606340) = box27034_10_gram464_run0 :=
  box27034_10_gram464_run0_eq

private def box27034_10_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram464_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram464_left : Option (Grid 12) := box27034_10_gram464_leftRows.map Grid.ofRows
private theorem box27034_10_gram464_left_eq : splitChild? row27034Orientation.signs box27034_10_gram464_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram464_left := by decide +kernel

private def box27034_10_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram464_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram464_right : Option (Grid 12) := box27034_10_gram464_rightRows.map Grid.ofRows
private theorem box27034_10_gram464_right_eq : splitChild? row27034Orientation.signs box27034_10_gram464_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram464_right := by decide +kernel

private def box27034_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram464_left.bind (run row27034Orientation.signs 13 0x42304296329692b4936492b3b96342312140b496429663946340))).map Grid.toRows)
private def box27034_10_gram465_run0 : Option (Grid 12) := box27034_10_gram465_run0Rows.map Grid.ofRows
private theorem box27034_10_gram465_run0_eq : (box27034_10_gram464_left.bind (run row27034Orientation.signs 13 0x42304296329692b4936492b3b96342312140b496429663946340)) = box27034_10_gram465_run0 := by decide +kernel

private theorem box27034_10_gram465_run : box27034_10_gram464_left.bind (run row27034Orientation.signs 13 0x42304296329692b4936492b3b96342312140b496429663946340) = box27034_10_gram465_run0 :=
  box27034_10_gram465_run0_eq

def box27034_10_gram465 : Tree 12 := .close 13 0x42304296329692b4936492b3b96342312140b496429663946340
private theorem box27034_10_gram465_checked : box27034_10_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram464_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram465_run (by decide +kernel)

private def box27034_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram464_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340))).map Grid.toRows)
private def box27034_10_gram466_run0 : Option (Grid 12) := box27034_10_gram466_run0Rows.map Grid.ofRows
private theorem box27034_10_gram466_run0_eq : (box27034_10_gram464_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340)) = box27034_10_gram466_run0 := by decide +kernel

private theorem box27034_10_gram466_run : box27034_10_gram464_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340) = box27034_10_gram466_run0 :=
  box27034_10_gram466_run0_eq

def box27034_10_gram466 : Tree 12 := .close 8 0x429692b4b96492b3b963b46342606340
private theorem box27034_10_gram466_checked : box27034_10_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram464_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram466_run (by decide +kernel)

def box27034_10_gram464 : Tree 12 := .split 14 0x429692b3b9644231b410b310321021b0b120936432b021b0b2606340 4 6 (-139059443395828) box27034_10_gram465 box27034_10_gram466
private theorem box27034_10_gram464_checked : box27034_10_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram463_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram464_run box27034_10_gram464_left_eq box27034_10_gram464_right_eq box27034_10_gram465_checked box27034_10_gram466_checked

private def box27034_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram463_right.bind (run row27034Orientation.signs 30 0x43203210429692b4b963324142312140b420b410b31032104296936492b3b963423121b0b320b12063103210936432b021b0b260b160634061406120))).map Grid.toRows)
private def box27034_10_gram467_run0 : Option (Grid 12) := box27034_10_gram467_run0Rows.map Grid.ofRows
private theorem box27034_10_gram467_run0_eq : (box27034_10_gram463_right.bind (run row27034Orientation.signs 30 0x43203210429692b4b963324142312140b420b410b31032104296936492b3b963423121b0b320b12063103210936432b021b0b260b160634061406120)) = box27034_10_gram467_run0 := by decide +kernel

private theorem box27034_10_gram467_run : box27034_10_gram463_right.bind (run row27034Orientation.signs 30 0x43203210429692b4b963324142312140b420b410b31032104296936492b3b963423121b0b320b12063103210936432b021b0b260b160634061406120) = box27034_10_gram467_run0 :=
  box27034_10_gram467_run0_eq

def box27034_10_gram467 : Tree 12 := .close 30 0x43203210429692b4b963324142312140b420b410b31032104296936492b3b963423121b0b320b12063103210936432b021b0b260b160634061406120
private theorem box27034_10_gram467_checked : box27034_10_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram463_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram467_run (by decide +kernel)

def box27034_10_gram463 : Tree 12 := .split 2 0xb430b130 0 6 (184920933208458) box27034_10_gram464 box27034_10_gram467
private theorem box27034_10_gram463_checked : box27034_10_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram462_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram463_run box27034_10_gram463_left_eq box27034_10_gram463_right_eq box27034_10_gram464_checked box27034_10_gram467_checked

private def box27034_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram462_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b26342316321324021404230321032412140429692b3423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120))).map Grid.toRows)
private def box27034_10_gram468_run0 : Option (Grid 12) := box27034_10_gram468_run0Rows.map Grid.ofRows
private theorem box27034_10_gram468_run0_eq : (box27034_10_gram462_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b26342316321324021404230321032412140429692b3423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120)) = box27034_10_gram468_run0 := by decide +kernel

private theorem box27034_10_gram468_run : box27034_10_gram462_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b26342316321324021404230321032412140429692b3423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120) = box27034_10_gram468_run0 :=
  box27034_10_gram468_run0_eq

def box27034_10_gram468 : Tree 12 := .close 30 0x429692b492b3b963b26342316321324021404230321032412140429692b3423193b4b964b410b310321042b621b0b120b410b210b260b430b130b120
private theorem box27034_10_gram468_checked : box27034_10_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram462_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram468_run (by decide +kernel)

def box27034_10_gram462 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram463 box27034_10_gram468
private theorem box27034_10_gram462_checked : box27034_10_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram460_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram462_run box27034_10_gram462_left_eq box27034_10_gram462_right_eq box27034_10_gram463_checked box27034_10_gram468_checked

def box27034_10_gram460 : Tree 12 := .split 3 0xb120b2606120 4 6 (-161990188302143) box27034_10_gram461 box27034_10_gram462
private theorem box27034_10_gram460_checked : box27034_10_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram438_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram460_run box27034_10_gram460_left_eq box27034_10_gram460_right_eq box27034_10_gram461_checked box27034_10_gram462_checked

def box27034_10_gram438 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27034_10_gram439 box27034_10_gram460
private theorem box27034_10_gram438_checked : box27034_10_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram437_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram438_run box27034_10_gram438_left_eq box27034_10_gram438_right_eq box27034_10_gram439_checked box27034_10_gram460_checked

private def box27034_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram437_right.bind (run row27034Orientation.signs 7 0xb210b143541054b350b3b430b310))).map Grid.toRows)
private def box27034_10_gram469_run0 : Option (Grid 12) := box27034_10_gram469_run0Rows.map Grid.ofRows
private theorem box27034_10_gram469_run0_eq : (box27034_10_gram437_right.bind (run row27034Orientation.signs 7 0xb210b143541054b350b3b430b310)) = box27034_10_gram469_run0 := by decide +kernel

private theorem box27034_10_gram469_run : box27034_10_gram437_right.bind (run row27034Orientation.signs 7 0xb210b143541054b350b3b430b310) = box27034_10_gram469_run0 :=
  box27034_10_gram469_run0_eq

private def box27034_10_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram469_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram469_left : Option (Grid 12) := box27034_10_gram469_leftRows.map Grid.ofRows
private theorem box27034_10_gram469_left_eq : splitChild? row27034Orientation.signs box27034_10_gram469_run0 0 0 0 6 (161990188302143) false = box27034_10_gram469_left := by decide +kernel

private def box27034_10_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram469_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram469_right : Option (Grid 12) := box27034_10_gram469_rightRows.map Grid.ofRows
private theorem box27034_10_gram469_right_eq : splitChild? row27034Orientation.signs box27034_10_gram469_run0 0 0 0 6 (161990188302143) true = box27034_10_gram469_right := by decide +kernel

private def box27034_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram469_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_10_gram470_run0 : Option (Grid 12) := box27034_10_gram470_run0Rows.map Grid.ofRows
private theorem box27034_10_gram470_run0_eq : (box27034_10_gram469_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_10_gram470_run0 := by decide +kernel

private theorem box27034_10_gram470_run : box27034_10_gram469_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_10_gram470_run0 :=
  box27034_10_gram470_run0_eq

private def box27034_10_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram470_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram470_left : Option (Grid 12) := box27034_10_gram470_leftRows.map Grid.ofRows
private theorem box27034_10_gram470_left_eq : splitChild? row27034Orientation.signs box27034_10_gram470_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram470_left := by decide +kernel

private def box27034_10_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram470_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram470_right : Option (Grid 12) := box27034_10_gram470_rightRows.map Grid.ofRows
private theorem box27034_10_gram470_right_eq : splitChild? row27034Orientation.signs box27034_10_gram470_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram470_right := by decide +kernel

private def box27034_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram470_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_10_gram471_run0 : Option (Grid 12) := box27034_10_gram471_run0Rows.map Grid.ofRows
private theorem box27034_10_gram471_run0_eq : (box27034_10_gram470_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_10_gram471_run0 := by decide +kernel

private theorem box27034_10_gram471_run : box27034_10_gram470_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_10_gram471_run0 :=
  box27034_10_gram471_run0_eq

private def box27034_10_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram471_run0 0 0 0 11 (184406593189274) false).map Grid.toRows)
private def box27034_10_gram471_left : Option (Grid 12) := box27034_10_gram471_leftRows.map Grid.ofRows
private theorem box27034_10_gram471_left_eq : splitChild? row27034Orientation.signs box27034_10_gram471_run0 0 0 0 11 (184406593189274) false = box27034_10_gram471_left := by decide +kernel

private def box27034_10_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram471_run0 0 0 0 11 (184406593189274) true).map Grid.toRows)
private def box27034_10_gram471_right : Option (Grid 12) := box27034_10_gram471_rightRows.map Grid.ofRows
private theorem box27034_10_gram471_right_eq : splitChild? row27034Orientation.signs box27034_10_gram471_run0 0 0 0 11 (184406593189274) true = box27034_10_gram471_right := by decide +kernel

private def box27034_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram471_left.bind (run row27034Orientation.signs 28 0x32403210429692b4b431423132b02140b120b310321092b642b6b261423161b021b0b120b210321042b6b963b94321b0b260b430b130b310))).map Grid.toRows)
private def box27034_10_gram472_run0 : Option (Grid 12) := box27034_10_gram472_run0Rows.map Grid.ofRows
private theorem box27034_10_gram472_run0_eq : (box27034_10_gram471_left.bind (run row27034Orientation.signs 28 0x32403210429692b4b431423132b02140b120b310321092b642b6b261423161b021b0b120b210321042b6b963b94321b0b260b430b130b310)) = box27034_10_gram472_run0 := by decide +kernel

private theorem box27034_10_gram472_run : box27034_10_gram471_left.bind (run row27034Orientation.signs 28 0x32403210429692b4b431423132b02140b120b310321092b642b6b261423161b021b0b120b210321042b6b963b94321b0b260b430b130b310) = box27034_10_gram472_run0 :=
  box27034_10_gram472_run0_eq

def box27034_10_gram472 : Tree 12 := .close 28 0x32403210429692b4b431423132b02140b120b310321092b642b6b261423161b021b0b120b210321042b6b963b94321b0b260b430b130b310
private theorem box27034_10_gram472_checked : box27034_10_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram471_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram472_run (by decide +kernel)

private def box27034_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram471_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram473_run0 : Option (Grid 12) := box27034_10_gram473_run0Rows.map Grid.ofRows
private theorem box27034_10_gram473_run0_eq : (box27034_10_gram471_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram473_run0 := by decide +kernel

private theorem box27034_10_gram473_run : box27034_10_gram471_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram473_run0 :=
  box27034_10_gram473_run0_eq

def box27034_10_gram473 : Tree 12 := .close 1 0xb130
private theorem box27034_10_gram473_checked : box27034_10_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram471_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram473_run (by decide +kernel)

def box27034_10_gram471 : Tree 12 := .split 3 0x936463946340 0 11 (184406593189274) box27034_10_gram472 box27034_10_gram473
private theorem box27034_10_gram471_checked : box27034_10_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram470_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram471_run box27034_10_gram471_left_eq box27034_10_gram471_right_eq box27034_10_gram472_checked box27034_10_gram473_checked

private def box27034_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram470_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_10_gram474_run0 : Option (Grid 12) := box27034_10_gram474_run0Rows.map Grid.ofRows
private theorem box27034_10_gram474_run0_eq : (box27034_10_gram470_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_10_gram474_run0 := by decide +kernel

private theorem box27034_10_gram474_run : box27034_10_gram470_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_10_gram474_run0 :=
  box27034_10_gram474_run0_eq

private def box27034_10_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram474_run0 0 0 0 11 (184406593189274) false).map Grid.toRows)
private def box27034_10_gram474_left : Option (Grid 12) := box27034_10_gram474_leftRows.map Grid.ofRows
private theorem box27034_10_gram474_left_eq : splitChild? row27034Orientation.signs box27034_10_gram474_run0 0 0 0 11 (184406593189274) false = box27034_10_gram474_left := by decide +kernel

private def box27034_10_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram474_run0 0 0 0 11 (184406593189274) true).map Grid.toRows)
private def box27034_10_gram474_right : Option (Grid 12) := box27034_10_gram474_rightRows.map Grid.ofRows
private theorem box27034_10_gram474_right_eq : splitChild? row27034Orientation.signs box27034_10_gram474_run0 0 0 0 11 (184406593189274) true = box27034_10_gram474_right := by decide +kernel

private def box27034_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram474_left.bind (run row27034Orientation.signs 15 0x4321324021304210321042b632b6635465b365b021b0b260b430b410b310))).map Grid.toRows)
private def box27034_10_gram475_run0 : Option (Grid 12) := box27034_10_gram475_run0Rows.map Grid.ofRows
private theorem box27034_10_gram475_run0_eq : (box27034_10_gram474_left.bind (run row27034Orientation.signs 15 0x4321324021304210321042b632b6635465b365b021b0b260b430b410b310)) = box27034_10_gram475_run0 := by decide +kernel

private theorem box27034_10_gram475_run : box27034_10_gram474_left.bind (run row27034Orientation.signs 15 0x4321324021304210321042b632b6635465b365b021b0b260b430b410b310) = box27034_10_gram475_run0 :=
  box27034_10_gram475_run0_eq

def box27034_10_gram475 : Tree 12 := .close 15 0x4321324021304210321042b632b6635465b365b021b0b260b430b410b310
private theorem box27034_10_gram475_checked : box27034_10_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram474_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram475_run (by decide +kernel)

private def box27034_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram474_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_10_gram476_run0 : Option (Grid 12) := box27034_10_gram476_run0Rows.map Grid.ofRows
private theorem box27034_10_gram476_run0_eq : (box27034_10_gram474_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_10_gram476_run0 := by decide +kernel

private theorem box27034_10_gram476_run : box27034_10_gram474_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_10_gram476_run0 :=
  box27034_10_gram476_run0_eq

def box27034_10_gram476 : Tree 12 := .close 1 0xb130
private theorem box27034_10_gram476_checked : box27034_10_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram474_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram476_run (by decide +kernel)

def box27034_10_gram474 : Tree 12 := .split 1 0x6340 0 11 (184406593189274) box27034_10_gram475 box27034_10_gram476
private theorem box27034_10_gram474_checked : box27034_10_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram470_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram474_run box27034_10_gram474_left_eq box27034_10_gram474_right_eq box27034_10_gram475_checked box27034_10_gram476_checked

def box27034_10_gram470 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-161990188302143) box27034_10_gram471 box27034_10_gram474
private theorem box27034_10_gram470_checked : box27034_10_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram469_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram470_run box27034_10_gram470_left_eq box27034_10_gram470_right_eq box27034_10_gram471_checked box27034_10_gram474_checked

private def box27034_10_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram469_right.bind (run row27034Orientation.signs 2 0x10b3b062))).map Grid.toRows)
private def box27034_10_gram477_run0 : Option (Grid 12) := box27034_10_gram477_run0Rows.map Grid.ofRows
private theorem box27034_10_gram477_run0_eq : (box27034_10_gram469_right.bind (run row27034Orientation.signs 2 0x10b3b062)) = box27034_10_gram477_run0 := by decide +kernel

private theorem box27034_10_gram477_run : box27034_10_gram469_right.bind (run row27034Orientation.signs 2 0x10b3b062) = box27034_10_gram477_run0 :=
  box27034_10_gram477_run0_eq

def box27034_10_gram477 : Tree 12 := .close 2 0x10b3b062
private theorem box27034_10_gram477_checked : box27034_10_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram469_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram477_run (by decide +kernel)

def box27034_10_gram469 : Tree 12 := .split 7 0xb210b143541054b350b3b430b310 0 6 (161990188302143) box27034_10_gram470 box27034_10_gram477
private theorem box27034_10_gram469_checked : box27034_10_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram437_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram469_run box27034_10_gram469_left_eq box27034_10_gram469_right_eq box27034_10_gram470_checked box27034_10_gram477_checked

def box27034_10_gram437 : Tree 12 := .split 1 0x6394 0 11 (160961508263774) box27034_10_gram438 box27034_10_gram469
private theorem box27034_10_gram437_checked : box27034_10_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram437_run box27034_10_gram437_left_eq box27034_10_gram437_right_eq box27034_10_gram438_checked box27034_10_gram469_checked

private theorem box27034_10_gram478_run : box27034_10_gram436_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram436_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram436_right

private def box27034_10_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram436_right 0 0 0 11 (160961508263774) false).map Grid.toRows)
private def box27034_10_gram478_left : Option (Grid 12) := box27034_10_gram478_leftRows.map Grid.ofRows
private theorem box27034_10_gram478_left_eq : splitChild? row27034Orientation.signs box27034_10_gram436_right 0 0 0 11 (160961508263774) false = box27034_10_gram478_left := by decide +kernel

private def box27034_10_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram436_right 0 0 0 11 (160961508263774) true).map Grid.toRows)
private def box27034_10_gram478_right : Option (Grid 12) := box27034_10_gram478_rightRows.map Grid.ofRows
private theorem box27034_10_gram478_right_eq : splitChild? row27034Orientation.signs box27034_10_gram436_right 0 0 0 11 (160961508263774) true = box27034_10_gram478_right := by decide +kernel

private def box27034_10_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_10_gram479_run0 : Option (Grid 12) := box27034_10_gram479_run0Rows.map Grid.ofRows
private theorem box27034_10_gram479_run0_eq : (box27034_10_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_10_gram479_run0 := by decide +kernel

private theorem box27034_10_gram479_run : box27034_10_gram478_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_10_gram479_run0 :=
  box27034_10_gram479_run0_eq

private def box27034_10_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram479_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram479_left : Option (Grid 12) := box27034_10_gram479_leftRows.map Grid.ofRows
private theorem box27034_10_gram479_left_eq : splitChild? row27034Orientation.signs box27034_10_gram479_run0 0 0 0 6 (161990188302143) false = box27034_10_gram479_left := by decide +kernel

private def box27034_10_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram479_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram479_right : Option (Grid 12) := box27034_10_gram479_rightRows.map Grid.ofRows
private theorem box27034_10_gram479_right_eq : splitChild? row27034Orientation.signs box27034_10_gram479_run0 0 0 0 6 (161990188302143) true = box27034_10_gram479_right := by decide +kernel

private def box27034_10_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram479_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_10_gram480_run0 : Option (Grid 12) := box27034_10_gram480_run0Rows.map Grid.ofRows
private theorem box27034_10_gram480_run0_eq : (box27034_10_gram479_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_10_gram480_run0 := by decide +kernel

private theorem box27034_10_gram480_run : box27034_10_gram479_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_10_gram480_run0 :=
  box27034_10_gram480_run0_eq

private def box27034_10_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram480_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram480_left : Option (Grid 12) := box27034_10_gram480_leftRows.map Grid.ofRows
private theorem box27034_10_gram480_left_eq : splitChild? row27034Orientation.signs box27034_10_gram480_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram480_left := by decide +kernel

private def box27034_10_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram480_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram480_right : Option (Grid 12) := box27034_10_gram480_rightRows.map Grid.ofRows
private theorem box27034_10_gram480_right_eq : splitChild? row27034Orientation.signs box27034_10_gram480_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram480_right := by decide +kernel

private theorem box27034_10_gram481_run : box27034_10_gram480_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram480_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram480_left

private def box27034_10_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram480_left 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram481_left : Option (Grid 12) := box27034_10_gram481_leftRows.map Grid.ofRows
private theorem box27034_10_gram481_left_eq : splitChild? row27034Orientation.signs box27034_10_gram480_left 0 0 0 11 (137516423338274) false = box27034_10_gram481_left := by decide +kernel

private def box27034_10_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram480_left 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram481_right : Option (Grid 12) := box27034_10_gram481_rightRows.map Grid.ofRows
private theorem box27034_10_gram481_right_eq : splitChild? row27034Orientation.signs box27034_10_gram480_left 0 0 0 11 (137516423338274) true = box27034_10_gram481_right := by decide +kernel

private def box27034_10_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram481_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b663b4b14321b0b460b260b130b410))).map Grid.toRows)
private def box27034_10_gram482_run0 : Option (Grid 12) := box27034_10_gram482_run0Rows.map Grid.ofRows
private theorem box27034_10_gram482_run0_eq : (box27034_10_gram481_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b663b4b14321b0b460b260b130b410)) = box27034_10_gram482_run0 := by decide +kernel

private theorem box27034_10_gram482_run : box27034_10_gram481_left.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b210321042b663b4b14321b0b460b260b130b410) = box27034_10_gram482_run0 :=
  box27034_10_gram482_run0_eq

def box27034_10_gram482 : Tree 12 := .close 19 0x603232616341324161b021b0b1406320b120b210321042b663b4b14321b0b460b260b130b410
private theorem box27034_10_gram482_checked : box27034_10_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram481_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram482_run (by decide +kernel)

private def box27034_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram481_right.bind (run row27034Orientation.signs 10 0x6042423121b0b120b210321042b6b14321b0b460))).map Grid.toRows)
private def box27034_10_gram483_run0 : Option (Grid 12) := box27034_10_gram483_run0Rows.map Grid.ofRows
private theorem box27034_10_gram483_run0_eq : (box27034_10_gram481_right.bind (run row27034Orientation.signs 10 0x6042423121b0b120b210321042b6b14321b0b460)) = box27034_10_gram483_run0 := by decide +kernel

private theorem box27034_10_gram483_run : box27034_10_gram481_right.bind (run row27034Orientation.signs 10 0x6042423121b0b120b210321042b6b14321b0b460) = box27034_10_gram483_run0 :=
  box27034_10_gram483_run0_eq

def box27034_10_gram483 : Tree 12 := .close 10 0x6042423121b0b120b210321042b6b14321b0b460
private theorem box27034_10_gram483_checked : box27034_10_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram481_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram483_run (by decide +kernel)

def box27034_10_gram481 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram482 box27034_10_gram483
private theorem box27034_10_gram481_checked : box27034_10_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram480_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram481_run box27034_10_gram481_left_eq box27034_10_gram481_right_eq box27034_10_gram482_checked box27034_10_gram483_checked

private def box27034_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram480_right.bind (run row27034Orientation.signs 16 0x423121b0426032406420b2104210321042b621b0b1406420b21042b6b143b460))).map Grid.toRows)
private def box27034_10_gram484_run0 : Option (Grid 12) := box27034_10_gram484_run0Rows.map Grid.ofRows
private theorem box27034_10_gram484_run0_eq : (box27034_10_gram480_right.bind (run row27034Orientation.signs 16 0x423121b0426032406420b2104210321042b621b0b1406420b21042b6b143b460)) = box27034_10_gram484_run0 := by decide +kernel

private theorem box27034_10_gram484_run : box27034_10_gram480_right.bind (run row27034Orientation.signs 16 0x423121b0426032406420b2104210321042b621b0b1406420b21042b6b143b460) = box27034_10_gram484_run0 :=
  box27034_10_gram484_run0_eq

def box27034_10_gram484 : Tree 12 := .close 16 0x423121b0426032406420b2104210321042b621b0b1406420b21042b6b143b460
private theorem box27034_10_gram484_checked : box27034_10_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram480_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram484_run (by decide +kernel)

def box27034_10_gram480 : Tree 12 := .split 3 0x421021b0b260 4 6 (-70267208676881) box27034_10_gram481 box27034_10_gram484
private theorem box27034_10_gram480_checked : box27034_10_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram479_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram480_run box27034_10_gram480_left_eq box27034_10_gram480_right_eq box27034_10_gram481_checked box27034_10_gram484_checked

private def box27034_10_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram479_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120))).map Grid.toRows)
private def box27034_10_gram485_run0 : Option (Grid 12) := box27034_10_gram485_run0Rows.map Grid.ofRows
private theorem box27034_10_gram485_run0_eq : (box27034_10_gram479_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120)) = box27034_10_gram485_run0 := by decide +kernel

private theorem box27034_10_gram485_run : box27034_10_gram479_right.bind (run row27034Orientation.signs 5 0xb120421021b0b2606120) = box27034_10_gram485_run0 :=
  box27034_10_gram485_run0_eq

private def box27034_10_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram485_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram485_left : Option (Grid 12) := box27034_10_gram485_leftRows.map Grid.ofRows
private theorem box27034_10_gram485_left_eq : splitChild? row27034Orientation.signs box27034_10_gram485_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram485_left := by decide +kernel

private def box27034_10_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram485_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram485_right : Option (Grid 12) := box27034_10_gram485_rightRows.map Grid.ofRows
private theorem box27034_10_gram485_right_eq : splitChild? row27034Orientation.signs box27034_10_gram485_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram485_right := by decide +kernel

private theorem box27034_10_gram486_run : box27034_10_gram485_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram485_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram485_left

private def box27034_10_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram485_left 0 0 0 11 (137516423338274) false).map Grid.toRows)
private def box27034_10_gram486_left : Option (Grid 12) := box27034_10_gram486_leftRows.map Grid.ofRows
private theorem box27034_10_gram486_left_eq : splitChild? row27034Orientation.signs box27034_10_gram485_left 0 0 0 11 (137516423338274) false = box27034_10_gram486_left := by decide +kernel

private def box27034_10_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram485_left 0 0 0 11 (137516423338274) true).map Grid.toRows)
private def box27034_10_gram486_right : Option (Grid 12) := box27034_10_gram486_rightRows.map Grid.ofRows
private theorem box27034_10_gram486_right_eq : splitChild? row27034Orientation.signs box27034_10_gram485_left 0 0 0 11 (137516423338274) true = box27034_10_gram486_right := by decide +kernel

private def box27034_10_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram486_left.bind (run row27034Orientation.signs 2 0x61b0b130))).map Grid.toRows)
private def box27034_10_gram487_run0 : Option (Grid 12) := box27034_10_gram487_run0Rows.map Grid.ofRows
private theorem box27034_10_gram487_run0_eq : (box27034_10_gram486_left.bind (run row27034Orientation.signs 2 0x61b0b130)) = box27034_10_gram487_run0 := by decide +kernel

private theorem box27034_10_gram487_run : box27034_10_gram486_left.bind (run row27034Orientation.signs 2 0x61b0b130) = box27034_10_gram487_run0 :=
  box27034_10_gram487_run0_eq

private def box27034_10_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram487_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram487_left : Option (Grid 12) := box27034_10_gram487_leftRows.map Grid.ofRows
private theorem box27034_10_gram487_left_eq : splitChild? row27034Orientation.signs box27034_10_gram487_run0 0 0 0 6 (184920933208458) false = box27034_10_gram487_left := by decide +kernel

private def box27034_10_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram487_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram487_right : Option (Grid 12) := box27034_10_gram487_rightRows.map Grid.ofRows
private theorem box27034_10_gram487_right_eq : splitChild? row27034Orientation.signs box27034_10_gram487_run0 0 0 0 6 (184920933208458) true = box27034_10_gram487_right := by decide +kernel

private def box27034_10_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram487_left.bind (run row27034Orientation.signs 18 0x926492b3b963b94264b042b0b460b260b31032109364b064b43121b0b160634061406310))).map Grid.toRows)
private def box27034_10_gram488_run0 : Option (Grid 12) := box27034_10_gram488_run0Rows.map Grid.ofRows
private theorem box27034_10_gram488_run0_eq : (box27034_10_gram487_left.bind (run row27034Orientation.signs 18 0x926492b3b963b94264b042b0b460b260b31032109364b064b43121b0b160634061406310)) = box27034_10_gram488_run0 := by decide +kernel

private theorem box27034_10_gram488_run : box27034_10_gram487_left.bind (run row27034Orientation.signs 18 0x926492b3b963b94264b042b0b460b260b31032109364b064b43121b0b160634061406310) = box27034_10_gram488_run0 :=
  box27034_10_gram488_run0_eq

def box27034_10_gram488 : Tree 12 := .close 18 0x926492b3b963b94264b042b0b460b260b31032109364b064b43121b0b160634061406310
private theorem box27034_10_gram488_checked : box27034_10_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram487_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram488_run (by decide +kernel)

private def box27034_10_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram487_right.bind (run row27034Orientation.signs 23 0x429692b4b96442312140b4206420b410429692b34231b3103210b964936421b0b120b4106310b260b16063406120))).map Grid.toRows)
private def box27034_10_gram489_run0 : Option (Grid 12) := box27034_10_gram489_run0Rows.map Grid.ofRows
private theorem box27034_10_gram489_run0_eq : (box27034_10_gram487_right.bind (run row27034Orientation.signs 23 0x429692b4b96442312140b4206420b410429692b34231b3103210b964936421b0b120b4106310b260b16063406120)) = box27034_10_gram489_run0 := by decide +kernel

private theorem box27034_10_gram489_run : box27034_10_gram487_right.bind (run row27034Orientation.signs 23 0x429692b4b96442312140b4206420b410429692b34231b3103210b964936421b0b120b4106310b260b16063406120) = box27034_10_gram489_run0 :=
  box27034_10_gram489_run0_eq

def box27034_10_gram489 : Tree 12 := .close 23 0x429692b4b96442312140b4206420b410429692b34231b3103210b964936421b0b120b4106310b260b16063406120
private theorem box27034_10_gram489_checked : box27034_10_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram487_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram489_run (by decide +kernel)

def box27034_10_gram487 : Tree 12 := .split 2 0x61b0b130 0 6 (184920933208458) box27034_10_gram488 box27034_10_gram489
private theorem box27034_10_gram487_checked : box27034_10_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram486_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram487_run box27034_10_gram487_left_eq box27034_10_gram487_right_eq box27034_10_gram488_checked box27034_10_gram489_checked

private def box27034_10_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram486_right.bind (run row27034Orientation.signs 20 0x429692b4b964b264423121406420b41042b6423121b0b120b410b210321021b0b260b430b130b120))).map Grid.toRows)
private def box27034_10_gram490_run0 : Option (Grid 12) := box27034_10_gram490_run0Rows.map Grid.ofRows
private theorem box27034_10_gram490_run0_eq : (box27034_10_gram486_right.bind (run row27034Orientation.signs 20 0x429692b4b964b264423121406420b41042b6423121b0b120b410b210321021b0b260b430b130b120)) = box27034_10_gram490_run0 := by decide +kernel

private theorem box27034_10_gram490_run : box27034_10_gram486_right.bind (run row27034Orientation.signs 20 0x429692b4b964b264423121406420b41042b6423121b0b120b410b210321021b0b260b430b130b120) = box27034_10_gram490_run0 :=
  box27034_10_gram490_run0_eq

def box27034_10_gram490 : Tree 12 := .close 20 0x429692b4b964b264423121406420b41042b6423121b0b120b410b210321021b0b260b430b130b120
private theorem box27034_10_gram490_checked : box27034_10_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram486_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram490_run (by decide +kernel)

def box27034_10_gram486 : Tree 12 := .split 0 0x0 0 11 (137516423338274) box27034_10_gram487 box27034_10_gram490
private theorem box27034_10_gram486_checked : box27034_10_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram485_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram486_run box27034_10_gram486_left_eq box27034_10_gram486_right_eq box27034_10_gram487_checked box27034_10_gram490_checked

private def box27034_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram485_right.bind (run row27034Orientation.signs 8 0x604242314210321042b621b0b143b460))).map Grid.toRows)
private def box27034_10_gram491_run0 : Option (Grid 12) := box27034_10_gram491_run0Rows.map Grid.ofRows
private theorem box27034_10_gram491_run0_eq : (box27034_10_gram485_right.bind (run row27034Orientation.signs 8 0x604242314210321042b621b0b143b460)) = box27034_10_gram491_run0 := by decide +kernel

private theorem box27034_10_gram491_run : box27034_10_gram485_right.bind (run row27034Orientation.signs 8 0x604242314210321042b621b0b143b460) = box27034_10_gram491_run0 :=
  box27034_10_gram491_run0_eq

def box27034_10_gram491 : Tree 12 := .close 8 0x604242314210321042b621b0b143b460
private theorem box27034_10_gram491_checked : box27034_10_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram485_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram491_run (by decide +kernel)

def box27034_10_gram485 : Tree 12 := .split 5 0xb120421021b0b2606120 4 6 (-70267208676881) box27034_10_gram486 box27034_10_gram491
private theorem box27034_10_gram485_checked : box27034_10_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram479_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram485_run box27034_10_gram485_left_eq box27034_10_gram485_right_eq box27034_10_gram486_checked box27034_10_gram491_checked

def box27034_10_gram479 : Tree 12 := .split 3 0xb430b130b310 0 6 (161990188302143) box27034_10_gram480 box27034_10_gram485
private theorem box27034_10_gram479_checked : box27034_10_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram478_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram479_run box27034_10_gram479_left_eq box27034_10_gram479_right_eq box27034_10_gram480_checked box27034_10_gram485_checked

private def box27034_10_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram478_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310))).map Grid.toRows)
private def box27034_10_gram492_run0 : Option (Grid 12) := box27034_10_gram492_run0Rows.map Grid.ofRows
private theorem box27034_10_gram492_run0_eq : (box27034_10_gram478_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310)) = box27034_10_gram492_run0 := by decide +kernel

private theorem box27034_10_gram492_run : box27034_10_gram478_right.bind (run row27034Orientation.signs 7 0x5410b21054b350b3b143b430b310) = box27034_10_gram492_run0 :=
  box27034_10_gram492_run0_eq

private def box27034_10_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram492_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram492_left : Option (Grid 12) := box27034_10_gram492_leftRows.map Grid.ofRows
private theorem box27034_10_gram492_left_eq : splitChild? row27034Orientation.signs box27034_10_gram492_run0 0 0 0 6 (161990188302143) false = box27034_10_gram492_left := by decide +kernel

private def box27034_10_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram492_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram492_right : Option (Grid 12) := box27034_10_gram492_rightRows.map Grid.ofRows
private theorem box27034_10_gram492_right_eq : splitChild? row27034Orientation.signs box27034_10_gram492_run0 0 0 0 6 (161990188302143) true = box27034_10_gram492_right := by decide +kernel

private def box27034_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram492_left.bind (run row27034Orientation.signs 8 0x63b861b08640843080b3b310b120b260))).map Grid.toRows)
private def box27034_10_gram493_run0 : Option (Grid 12) := box27034_10_gram493_run0Rows.map Grid.ofRows
private theorem box27034_10_gram493_run0_eq : (box27034_10_gram492_left.bind (run row27034Orientation.signs 8 0x63b861b08640843080b3b310b120b260)) = box27034_10_gram493_run0 := by decide +kernel

private theorem box27034_10_gram493_run : box27034_10_gram492_left.bind (run row27034Orientation.signs 8 0x63b861b08640843080b3b310b120b260) = box27034_10_gram493_run0 :=
  box27034_10_gram493_run0_eq

private def box27034_10_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram493_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram493_left : Option (Grid 12) := box27034_10_gram493_leftRows.map Grid.ofRows
private theorem box27034_10_gram493_left_eq : splitChild? row27034Orientation.signs box27034_10_gram493_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram493_left := by decide +kernel

private def box27034_10_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram493_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram493_right : Option (Grid 12) := box27034_10_gram493_rightRows.map Grid.ofRows
private theorem box27034_10_gram493_right_eq : splitChild? row27034Orientation.signs box27034_10_gram493_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram493_right := by decide +kernel

private def box27034_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram493_left.bind (run row27034Orientation.signs 12 0x4321426032402140421042b6b463218063b882b686406340))).map Grid.toRows)
private def box27034_10_gram494_run0 : Option (Grid 12) := box27034_10_gram494_run0Rows.map Grid.ofRows
private theorem box27034_10_gram494_run0_eq : (box27034_10_gram493_left.bind (run row27034Orientation.signs 12 0x4321426032402140421042b6b463218063b882b686406340)) = box27034_10_gram494_run0 := by decide +kernel

private theorem box27034_10_gram494_run : box27034_10_gram493_left.bind (run row27034Orientation.signs 12 0x4321426032402140421042b6b463218063b882b686406340) = box27034_10_gram494_run0 :=
  box27034_10_gram494_run0_eq

def box27034_10_gram494 : Tree 12 := .close 12 0x4321426032402140421042b6b463218063b882b686406340
private theorem box27034_10_gram494_checked : box27034_10_gram494.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram493_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram494_run (by decide +kernel)

private def box27034_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram493_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540))).map Grid.toRows)
private def box27034_10_gram495_run0 : Option (Grid 12) := box27034_10_gram495_run0Rows.map Grid.ofRows
private theorem box27034_10_gram495_run0_eq : (box27034_10_gram493_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540)) = box27034_10_gram495_run0 := by decide +kernel

private theorem box27034_10_gram495_run : box27034_10_gram493_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540) = box27034_10_gram495_run0 :=
  box27034_10_gram495_run0_eq

def box27034_10_gram495 : Tree 12 := .close 7 0x321032b621b663b561b563b46540
private theorem box27034_10_gram495_checked : box27034_10_gram495.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram493_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram495_run (by decide +kernel)

def box27034_10_gram493 : Tree 12 := .split 8 0x63b861b08640843080b3b310b120b260 4 6 (-70267208676881) box27034_10_gram494 box27034_10_gram495
private theorem box27034_10_gram493_checked : box27034_10_gram493.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram492_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram493_run box27034_10_gram493_left_eq box27034_10_gram493_right_eq box27034_10_gram494_checked box27034_10_gram495_checked

private def box27034_10_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram492_right.bind (run row27034Orientation.signs 2 0x10b3b062))).map Grid.toRows)
private def box27034_10_gram496_run0 : Option (Grid 12) := box27034_10_gram496_run0Rows.map Grid.ofRows
private theorem box27034_10_gram496_run0_eq : (box27034_10_gram492_right.bind (run row27034Orientation.signs 2 0x10b3b062)) = box27034_10_gram496_run0 := by decide +kernel

private theorem box27034_10_gram496_run : box27034_10_gram492_right.bind (run row27034Orientation.signs 2 0x10b3b062) = box27034_10_gram496_run0 :=
  box27034_10_gram496_run0_eq

def box27034_10_gram496 : Tree 12 := .close 2 0x10b3b062
private theorem box27034_10_gram496_checked : box27034_10_gram496.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram492_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram496_run (by decide +kernel)

def box27034_10_gram492 : Tree 12 := .split 7 0x5410b21054b350b3b143b430b310 0 6 (161990188302143) box27034_10_gram493 box27034_10_gram496
private theorem box27034_10_gram492_checked : box27034_10_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram478_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram492_run box27034_10_gram492_left_eq box27034_10_gram492_right_eq box27034_10_gram493_checked box27034_10_gram496_checked

def box27034_10_gram478 : Tree 12 := .split 0 0x0 0 11 (160961508263774) box27034_10_gram479 box27034_10_gram492
private theorem box27034_10_gram478_checked : box27034_10_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram436_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram478_run box27034_10_gram478_left_eq box27034_10_gram478_right_eq box27034_10_gram479_checked box27034_10_gram492_checked

def box27034_10_gram436 : Tree 12 := .split 1 0x6120 4 6 (-116128698489512) box27034_10_gram437 box27034_10_gram478
theorem box27034_10_gram436_checked : box27034_10_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram366_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram436_run box27034_10_gram436_left_eq box27034_10_gram436_right_eq box27034_10_gram437_checked box27034_10_gram478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
