module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram454_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_8_gram455_run0 : Option (Grid 11) := box36647_8_gram455_run0Rows.map Grid.ofRows
private theorem box36647_8_gram455_run0_eq : (box36647_8_gram454_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265)) = box36647_8_gram455_run0 := by decide +kernel

private theorem box36647_8_gram455_run : box36647_8_gram454_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a261a5a265) = box36647_8_gram455_run0 :=
  box36647_8_gram455_run0_eq

private def box36647_8_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram455_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram455_left : Option (Grid 11) := box36647_8_gram455_leftRows.map Grid.ofRows
private theorem box36647_8_gram455_left_eq : splitChild? row36647Orientation.signs box36647_8_gram455_run0 0 0 4 5 (122349429750258) false = box36647_8_gram455_left := by decide +kernel

private def box36647_8_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram455_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram455_right : Option (Grid 11) := box36647_8_gram455_rightRows.map Grid.ofRows
private theorem box36647_8_gram455_right_eq : splitChild? row36647Orientation.signs box36647_8_gram455_run0 0 0 4 5 (122349429750258) true = box36647_8_gram455_right := by decide +kernel

private theorem box36647_8_gram456_run : box36647_8_gram455_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram455_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram455_left

private def box36647_8_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram455_left 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram456_left : Option (Grid 11) := box36647_8_gram456_leftRows.map Grid.ofRows
private theorem box36647_8_gram456_left_eq : splitChild? row36647Orientation.signs box36647_8_gram455_left 0 0 4 6 (-172840822932960) false = box36647_8_gram456_left := by decide +kernel

private def box36647_8_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram455_left 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram456_right : Option (Grid 11) := box36647_8_gram456_rightRows.map Grid.ofRows
private theorem box36647_8_gram456_right_eq : splitChild? row36647Orientation.signs box36647_8_gram455_left 0 0 4 6 (-172840822932960) true = box36647_8_gram456_right := by decide +kernel

private def box36647_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram456_left.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a6426561949864915482a642a6a49686949564))).map Grid.toRows)
private def box36647_8_gram457_run0 : Option (Grid 11) := box36647_8_gram457_run0Rows.map Grid.ofRows
private theorem box36647_8_gram457_run0_eq : (box36647_8_gram456_left.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a6426561949864915482a642a6a49686949564)) = box36647_8_gram457_run0 := by decide +kernel

private def box36647_8_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram457_run0.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a64265))).map Grid.toRows)
private def box36647_8_gram457_run8 : Option (Grid 11) := box36647_8_gram457_run8Rows.map Grid.ofRows
private theorem box36647_8_gram457_run8_eq : (box36647_8_gram457_run0.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a64265)) = box36647_8_gram457_run8 := by decide +kernel

private def box36647_8_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram457_run8.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a9619051))).map Grid.toRows)
private def box36647_8_gram457_run16 : Option (Grid 11) := box36647_8_gram457_run16Rows.map Grid.ofRows
private theorem box36647_8_gram457_run16_eq : (box36647_8_gram457_run8.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a9619051)) = box36647_8_gram457_run16 := by decide +kernel

private def box36647_8_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram457_run16.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a1))).map Grid.toRows)
private def box36647_8_gram457_run24 : Option (Grid 11) := box36647_8_gram457_run24Rows.map Grid.ofRows
private theorem box36647_8_gram457_run24_eq : (box36647_8_gram457_run16.bind (run row36647Orientation.signs 8 0x40a8a098a465807387427042405182a980a97492a062984290a1)) = box36647_8_gram457_run24 := by decide +kernel

private def box36647_8_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram457_run24.bind (run row36647Orientation.signs 5 0x40a8a098a46580738742))).map Grid.toRows)
private def box36647_8_gram457_run32 : Option (Grid 11) := box36647_8_gram457_run32Rows.map Grid.ofRows
private theorem box36647_8_gram457_run32_eq : (box36647_8_gram457_run24.bind (run row36647Orientation.signs 5 0x40a8a098a46580738742)) = box36647_8_gram457_run32 := by decide +kernel

private theorem box36647_8_gram457_run : box36647_8_gram456_left.bind (run row36647Orientation.signs 37 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a6426561949864915482a642a6a49686949564) = box36647_8_gram457_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a6426561949864915482a642a6a49686949564 box36647_8_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a64265 box36647_8_gram457_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a9619051 box36647_8_gram457_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a098a465807387427042405182a980a97492a062984290a1 box36647_8_gram457_run24_eq (box36647_8_gram457_run32_eq))))

def box36647_8_gram457 : Tree 11 := .close 37 0x40a8a098a465807387427042405182a980a97492a062984290a160a150a182a992a6a0626052a96190515021a1652165a9646154425121a6426561949864915482a642a6a49686949564
private theorem box36647_8_gram457_checked : box36647_8_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram456_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram457_run (by decide +kernel)

private def box36647_8_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram456_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_8_gram458_run0 : Option (Grid 11) := box36647_8_gram458_run0Rows.map Grid.ofRows
private theorem box36647_8_gram458_run0_eq : (box36647_8_gram456_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_8_gram458_run0 := by decide +kernel

private theorem box36647_8_gram458_run : box36647_8_gram456_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_8_gram458_run0 :=
  box36647_8_gram458_run0_eq

def box36647_8_gram458 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_8_gram458_checked : box36647_8_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram456_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram458_run (by decide +kernel)

def box36647_8_gram456 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram457 box36647_8_gram458
private theorem box36647_8_gram456_checked : box36647_8_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram455_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram456_run box36647_8_gram456_left_eq box36647_8_gram456_right_eq box36647_8_gram457_checked box36647_8_gram458_checked

private def box36647_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram455_right.bind (run row36647Orientation.signs 3 0x6194915465a2))).map Grid.toRows)
private def box36647_8_gram459_run0 : Option (Grid 11) := box36647_8_gram459_run0Rows.map Grid.ofRows
private theorem box36647_8_gram459_run0_eq : (box36647_8_gram455_right.bind (run row36647Orientation.signs 3 0x6194915465a2)) = box36647_8_gram459_run0 := by decide +kernel

private theorem box36647_8_gram459_run : box36647_8_gram455_right.bind (run row36647Orientation.signs 3 0x6194915465a2) = box36647_8_gram459_run0 :=
  box36647_8_gram459_run0_eq

private def box36647_8_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram459_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram459_left : Option (Grid 11) := box36647_8_gram459_leftRows.map Grid.ofRows
private theorem box36647_8_gram459_left_eq : splitChild? row36647Orientation.signs box36647_8_gram459_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram459_left := by decide +kernel

private def box36647_8_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram459_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram459_right : Option (Grid 11) := box36647_8_gram459_rightRows.map Grid.ofRows
private theorem box36647_8_gram459_right_eq : splitChild? row36647Orientation.signs box36647_8_gram459_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram459_right := by decide +kernel

private def box36647_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram459_left.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a986a491a4a964986442a6a496a4658694))).map Grid.toRows)
private def box36647_8_gram460_run0 : Option (Grid 11) := box36647_8_gram460_run0Rows.map Grid.ofRows
private theorem box36647_8_gram460_run0_eq : (box36647_8_gram459_left.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a986a491a4a964986442a6a496a4658694)) = box36647_8_gram460_run0 := by decide +kernel

private def box36647_8_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram460_run0.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a9))).map Grid.toRows)
private def box36647_8_gram460_run8 : Option (Grid 11) := box36647_8_gram460_run8Rows.map Grid.ofRows
private theorem box36647_8_gram460_run8_eq : (box36647_8_gram460_run0.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a9)) = box36647_8_gram460_run8 := by decide +kernel

private def box36647_8_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram460_run8.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a961))).map Grid.toRows)
private def box36647_8_gram460_run16 : Option (Grid 11) := box36647_8_gram460_run16Rows.map Grid.ofRows
private theorem box36647_8_gram460_run16_eq : (box36647_8_gram460_run8.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a961)) = box36647_8_gram460_run16 := by decide +kernel

private def box36647_8_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram460_run16.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842))).map Grid.toRows)
private def box36647_8_gram460_run24 : Option (Grid 11) := box36647_8_gram460_run24Rows.map Grid.ofRows
private theorem box36647_8_gram460_run24_eq : (box36647_8_gram460_run16.bind (run row36647Orientation.signs 8 0x824082a940a8a098807398428742704282a974929842)) = box36647_8_gram460_run24 := by decide +kernel

private def box36647_8_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram460_run24.bind (run row36647Orientation.signs 3 0x824082a940a8))).map Grid.toRows)
private def box36647_8_gram460_run32 : Option (Grid 11) := box36647_8_gram460_run32Rows.map Grid.ofRows
private theorem box36647_8_gram460_run32_eq : (box36647_8_gram460_run24.bind (run row36647Orientation.signs 3 0x824082a940a8)) = box36647_8_gram460_run32 := by decide +kernel

private theorem box36647_8_gram460_run : box36647_8_gram459_left.bind (run row36647Orientation.signs 35 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a986a491a4a964986442a6a496a4658694) = box36647_8_gram460_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a986a491a4a964986442a6a496a4658694 box36647_8_gram460_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a9 box36647_8_gram460_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a961 box36647_8_gram460_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x824082a940a8a098807398428742704282a974929842 box36647_8_gram460_run24_eq (box36647_8_gram460_run32_eq))))

def box36647_8_gram460 : Tree 11 := .close 35 0x824082a940a8a098807398428742704282a974929842a04240a1405182a992a6a0626052a96142515021a1652165615421a6618481a986a491a4a964986442a6a496a4658694
private theorem box36647_8_gram460_checked : box36647_8_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram459_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram460_run (by decide +kernel)

private def box36647_8_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram459_right.bind (run row36647Orientation.signs 4 0x6541615461949164))).map Grid.toRows)
private def box36647_8_gram461_run0 : Option (Grid 11) := box36647_8_gram461_run0Rows.map Grid.ofRows
private theorem box36647_8_gram461_run0_eq : (box36647_8_gram459_right.bind (run row36647Orientation.signs 4 0x6541615461949164)) = box36647_8_gram461_run0 := by decide +kernel

private theorem box36647_8_gram461_run : box36647_8_gram459_right.bind (run row36647Orientation.signs 4 0x6541615461949164) = box36647_8_gram461_run0 :=
  box36647_8_gram461_run0_eq

def box36647_8_gram461 : Tree 11 := .close 4 0x6541615461949164
private theorem box36647_8_gram461_checked : box36647_8_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram459_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram461_run (by decide +kernel)

def box36647_8_gram459 : Tree 11 := .split 3 0x6194915465a2 4 6 (-172840822932960) box36647_8_gram460 box36647_8_gram461
private theorem box36647_8_gram459_checked : box36647_8_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram455_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram459_run box36647_8_gram459_left_eq box36647_8_gram459_right_eq box36647_8_gram460_checked box36647_8_gram461_checked

def box36647_8_gram455 : Tree 11 := .split 8 0xa26565a2a26565a2a26565a261a5a265 4 5 (122349429750258) box36647_8_gram456 box36647_8_gram459
theorem box36647_8_gram455_checked : box36647_8_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram454_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram455_run box36647_8_gram455_left_eq box36647_8_gram455_right_eq box36647_8_gram456_checked box36647_8_gram459_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
