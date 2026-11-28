module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram586_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_10_gram587_run0 : Option (Grid 11) := box36647_10_gram587_run0Rows.map Grid.ofRows
private theorem box36647_10_gram587_run0_eq : (box36647_10_gram586_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_10_gram587_run0 := by decide +kernel

private theorem box36647_10_gram587_run : box36647_10_gram586_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_10_gram587_run0 :=
  box36647_10_gram587_run0_eq

private def box36647_10_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram587_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram587_left : Option (Grid 11) := box36647_10_gram587_leftRows.map Grid.ofRows
private theorem box36647_10_gram587_left_eq : splitChild? row36647Orientation.signs box36647_10_gram587_run0 0 0 4 5 (123794306852360) false = box36647_10_gram587_left := by decide +kernel

private def box36647_10_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram587_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram587_right : Option (Grid 11) := box36647_10_gram587_rightRows.map Grid.ofRows
private theorem box36647_10_gram587_right_eq : splitChild? row36647Orientation.signs box36647_10_gram587_run0 0 0 4 5 (123794306852360) true = box36647_10_gram587_right := by decide +kernel

private theorem box36647_10_gram588_run : box36647_10_gram587_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram587_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram587_left

private def box36647_10_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram587_left 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram588_left : Option (Grid 11) := box36647_10_gram588_leftRows.map Grid.ofRows
private theorem box36647_10_gram588_left_eq : splitChild? row36647Orientation.signs box36647_10_gram587_left 0 0 4 6 (-173895602054987) false = box36647_10_gram588_left := by decide +kernel

private def box36647_10_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram587_left 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram588_right : Option (Grid 11) := box36647_10_gram588_rightRows.map Grid.ofRows
private theorem box36647_10_gram588_right_eq : splitChild? row36647Orientation.signs box36647_10_gram587_left 0 0 4 6 (-173895602054987) true = box36647_10_gram588_right := by decide +kernel

private def box36647_10_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram588_left.bind (run row36647Orientation.signs 4 0x82a6a49686949564))).map Grid.toRows)
private def box36647_10_gram589_run0 : Option (Grid 11) := box36647_10_gram589_run0Rows.map Grid.ofRows
private theorem box36647_10_gram589_run0_eq : (box36647_10_gram588_left.bind (run row36647Orientation.signs 4 0x82a6a49686949564)) = box36647_10_gram589_run0 := by decide +kernel

private theorem box36647_10_gram589_run : box36647_10_gram588_left.bind (run row36647Orientation.signs 4 0x82a6a49686949564) = box36647_10_gram589_run0 :=
  box36647_10_gram589_run0_eq

private def box36647_10_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram589_run0 0 0 4 5 (111268983051703) false).map Grid.toRows)
private def box36647_10_gram589_left : Option (Grid 11) := box36647_10_gram589_leftRows.map Grid.ofRows
private theorem box36647_10_gram589_left_eq : splitChild? row36647Orientation.signs box36647_10_gram589_run0 0 0 4 5 (111268983051703) false = box36647_10_gram589_left := by decide +kernel

private def box36647_10_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram589_run0 0 0 4 5 (111268983051703) true).map Grid.toRows)
private def box36647_10_gram589_right : Option (Grid 11) := box36647_10_gram589_rightRows.map Grid.ofRows
private theorem box36647_10_gram589_right_eq : splitChild? row36647Orientation.signs box36647_10_gram589_run0 0 0 4 5 (111268983051703) true = box36647_10_gram589_right := by decide +kernel

private def box36647_10_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram589_left.bind (run row36647Orientation.signs 8 0x6152425121a6a964615442a661949154))).map Grid.toRows)
private def box36647_10_gram590_run0 : Option (Grid 11) := box36647_10_gram590_run0Rows.map Grid.ofRows
private theorem box36647_10_gram590_run0_eq : (box36647_10_gram589_left.bind (run row36647Orientation.signs 8 0x6152425121a6a964615442a661949154)) = box36647_10_gram590_run0 := by decide +kernel

private theorem box36647_10_gram590_run : box36647_10_gram589_left.bind (run row36647Orientation.signs 8 0x6152425121a6a964615442a661949154) = box36647_10_gram590_run0 :=
  box36647_10_gram590_run0_eq

private def box36647_10_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram590_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram590_left : Option (Grid 11) := box36647_10_gram590_leftRows.map Grid.ofRows
private theorem box36647_10_gram590_left_eq : splitChild? row36647Orientation.signs box36647_10_gram590_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram590_left := by decide +kernel

private def box36647_10_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram590_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram590_right : Option (Grid 11) := box36647_10_gram590_rightRows.map Grid.ofRows
private theorem box36647_10_gram590_right_eq : splitChild? row36647Orientation.signs box36647_10_gram590_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram590_right := by decide +kernel

private def box36647_10_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram590_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154))).map Grid.toRows)
private def box36647_10_gram591_run0 : Option (Grid 11) := box36647_10_gram591_run0Rows.map Grid.ofRows
private theorem box36647_10_gram591_run0_eq : (box36647_10_gram590_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154)) = box36647_10_gram591_run0 := by decide +kernel

private theorem box36647_10_gram591_run : box36647_10_gram590_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154) = box36647_10_gram591_run0 :=
  box36647_10_gram591_run0_eq

private def box36647_10_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram591_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram591_left : Option (Grid 11) := box36647_10_gram591_leftRows.map Grid.ofRows
private theorem box36647_10_gram591_left_eq : splitChild? row36647Orientation.signs box36647_10_gram591_run0 0 0 5 6 (61167687849076) false = box36647_10_gram591_left := by decide +kernel

private def box36647_10_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram591_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram591_right : Option (Grid 11) := box36647_10_gram591_rightRows.map Grid.ofRows
private theorem box36647_10_gram591_right_eq : splitChild? row36647Orientation.signs box36647_10_gram591_run0 0 0 5 6 (61167687849076) true = box36647_10_gram591_right := by decide +kernel

private def box36647_10_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram591_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a67495a465a2654265a165216561546152))).map Grid.toRows)
private def box36647_10_gram592_run0 : Option (Grid 11) := box36647_10_gram592_run0Rows.map Grid.ofRows
private theorem box36647_10_gram592_run0_eq : (box36647_10_gram591_left.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a67495a465a2654265a165216561546152)) = box36647_10_gram592_run0 := by decide +kernel

private def box36647_10_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram592_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a6))).map Grid.toRows)
private def box36647_10_gram592_run8 : Option (Grid 11) := box36647_10_gram592_run8Rows.map Grid.ofRows
private theorem box36647_10_gram592_run8_eq : (box36647_10_gram592_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a6)) = box36647_10_gram592_run8 := by decide +kernel

private def box36647_10_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram592_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a6))).map Grid.toRows)
private def box36647_10_gram592_run16 : Option (Grid 11) := box36647_10_gram592_run16Rows.map Grid.ofRows
private theorem box36647_10_gram592_run16_eq : (box36647_10_gram592_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427042405182a992a6)) = box36647_10_gram592_run16 := by decide +kernel

private theorem box36647_10_gram592_run : box36647_10_gram591_left.bind (run row36647Orientation.signs 24 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a67495a465a2654265a165216561546152) = box36647_10_gram592_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a67495a465a2654265a165216561546152 box36647_10_gram592_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a6 box36647_10_gram592_run8_eq (box36647_10_gram592_run16_eq))

def box36647_10_gram592 : Tree 11 := .close 24 0x40a8a084807387427042405182a992a67492a06260525042a9614051502192a67495a465a2654265a165216561546152
private theorem box36647_10_gram592_checked : box36647_10_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram591_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram592_run (by decide +kernel)

private def box36647_10_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram591_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a96176514051502174957195a465a26542652165956461546152))).map Grid.toRows)
private def box36647_10_gram593_run0 : Option (Grid 11) := box36647_10_gram593_run0Rows.map Grid.ofRows
private theorem box36647_10_gram593_run0_eq : (box36647_10_gram591_right.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a96176514051502174957195a465a26542652165956461546152)) = box36647_10_gram593_run0 := by decide +kernel

private def box36647_10_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram593_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a9617651405150217495))).map Grid.toRows)
private def box36647_10_gram593_run8 : Option (Grid 11) := box36647_10_gram593_run8Rows.map Grid.ofRows
private theorem box36647_10_gram593_run8_eq : (box36647_10_gram593_run0.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a9617651405150217495)) = box36647_10_gram593_run8 := by decide +kernel

private def box36647_10_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram593_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a99154))).map Grid.toRows)
private def box36647_10_gram593_run16 : Option (Grid 11) := box36647_10_gram593_run16Rows.map Grid.ofRows
private theorem box36647_10_gram593_run16_eq : (box36647_10_gram593_run8.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a99154)) = box36647_10_gram593_run16 := by decide +kernel

private def box36647_10_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram593_run16.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765))).map Grid.toRows)
private def box36647_10_gram593_run24 : Option (Grid 11) := box36647_10_gram593_run24Rows.map Grid.ofRows
private theorem box36647_10_gram593_run24_eq : (box36647_10_gram593_run16.bind (run row36647Orientation.signs 8 0x40a8a084807387427042749292a672a5a765)) = box36647_10_gram593_run24 := by decide +kernel

private def box36647_10_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram593_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_10_gram593_run32 : Option (Grid 11) := box36647_10_gram593_run32Rows.map Grid.ofRows
private theorem box36647_10_gram593_run32_eq : (box36647_10_gram593_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_10_gram593_run32 := by decide +kernel

private theorem box36647_10_gram593_run : box36647_10_gram591_right.bind (run row36647Orientation.signs 33 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a96176514051502174957195a465a26542652165956461546152) = box36647_10_gram593_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a96176514051502174957195a465a26542652165956461546152 box36647_10_gram593_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a9617651405150217495 box36647_10_gram593_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a99154 box36647_10_gram593_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a084807387427042749292a672a5a765 box36647_10_gram593_run24_eq (box36647_10_gram593_run32_eq))))

def box36647_10_gram593 : Tree 11 := .close 33 0x40a8a084807387427042749292a672a5a765a7917691a9614051804182a981a991547154a0525042a96176514051502174957195a465a26542652165956461546152
private theorem box36647_10_gram593_checked : box36647_10_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram591_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram593_run (by decide +kernel)

def box36647_10_gram591 : Tree 11 := .split 6 0xa96198649154869495646154 5 6 (61167687849076) box36647_10_gram592 box36647_10_gram593
private theorem box36647_10_gram591_checked : box36647_10_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram590_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram591_run box36647_10_gram591_left_eq box36647_10_gram591_right_eq box36647_10_gram592_checked box36647_10_gram593_checked

private def box36647_10_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram590_right.bind (run row36647Orientation.signs 3 0x546265424265))).map Grid.toRows)
private def box36647_10_gram594_run0 : Option (Grid 11) := box36647_10_gram594_run0Rows.map Grid.ofRows
private theorem box36647_10_gram594_run0_eq : (box36647_10_gram590_right.bind (run row36647Orientation.signs 3 0x546265424265)) = box36647_10_gram594_run0 := by decide +kernel

private theorem box36647_10_gram594_run : box36647_10_gram590_right.bind (run row36647Orientation.signs 3 0x546265424265) = box36647_10_gram594_run0 :=
  box36647_10_gram594_run0_eq

def box36647_10_gram594 : Tree 11 := .close 3 0x546265424265
private theorem box36647_10_gram594_checked : box36647_10_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram590_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram594_run (by decide +kernel)

def box36647_10_gram590 : Tree 11 := .split 8 0x6152425121a6a964615442a661949154 4 6 (-186420925855644) box36647_10_gram591 box36647_10_gram594
private theorem box36647_10_gram590_checked : box36647_10_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram589_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram590_run box36647_10_gram590_left_eq box36647_10_gram590_right_eq box36647_10_gram591_checked box36647_10_gram594_checked

private def box36647_10_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram589_right.bind (run row36647Orientation.signs 8 0x615221a6615221a6619491549564a451))).map Grid.toRows)
private def box36647_10_gram595_run0 : Option (Grid 11) := box36647_10_gram595_run0Rows.map Grid.ofRows
private theorem box36647_10_gram595_run0_eq : (box36647_10_gram589_right.bind (run row36647Orientation.signs 8 0x615221a6615221a6619491549564a451)) = box36647_10_gram595_run0 := by decide +kernel

private theorem box36647_10_gram595_run : box36647_10_gram589_right.bind (run row36647Orientation.signs 8 0x615221a6615221a6619491549564a451) = box36647_10_gram595_run0 :=
  box36647_10_gram595_run0_eq

private def box36647_10_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram595_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram595_left : Option (Grid 11) := box36647_10_gram595_leftRows.map Grid.ofRows
private theorem box36647_10_gram595_left_eq : splitChild? row36647Orientation.signs box36647_10_gram595_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram595_left := by decide +kernel

private def box36647_10_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram595_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram595_right : Option (Grid 11) := box36647_10_gram595_rightRows.map Grid.ofRows
private theorem box36647_10_gram595_right_eq : splitChild? row36647Orientation.signs box36647_10_gram595_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram595_right := by decide +kernel

private def box36647_10_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram595_left.bind (run row36647Orientation.signs 8 0xa96182546154425121a66194a9649864915442a6a49695648654))).map Grid.toRows)
private def box36647_10_gram596_run0 : Option (Grid 11) := box36647_10_gram596_run0Rows.map Grid.ofRows
private theorem box36647_10_gram596_run0_eq : (box36647_10_gram595_left.bind (run row36647Orientation.signs 8 0xa96182546154425121a66194a9649864915442a6a49695648654)) = box36647_10_gram596_run0 := by decide +kernel

private def box36647_10_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram596_run0.bind (run row36647Orientation.signs 5 0xa96182546154425121a6))).map Grid.toRows)
private def box36647_10_gram596_run8 : Option (Grid 11) := box36647_10_gram596_run8Rows.map Grid.ofRows
private theorem box36647_10_gram596_run8_eq : (box36647_10_gram596_run0.bind (run row36647Orientation.signs 5 0xa96182546154425121a6)) = box36647_10_gram596_run8 := by decide +kernel

private theorem box36647_10_gram596_run : box36647_10_gram595_left.bind (run row36647Orientation.signs 13 0xa96182546154425121a66194a9649864915442a6a49695648654) = box36647_10_gram596_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa96182546154425121a66194a9649864915442a6a49695648654 box36647_10_gram596_run0_eq (box36647_10_gram596_run8_eq)

private def box36647_10_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram596_run8 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram596_left : Option (Grid 11) := box36647_10_gram596_leftRows.map Grid.ofRows
private theorem box36647_10_gram596_left_eq : splitChild? row36647Orientation.signs box36647_10_gram596_run8 0 0 5 6 (61167687849076) false = box36647_10_gram596_left := by decide +kernel

private def box36647_10_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram596_run8 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram596_right : Option (Grid 11) := box36647_10_gram596_rightRows.map Grid.ofRows
private theorem box36647_10_gram596_right_eq : splitChild? row36647Orientation.signs box36647_10_gram596_run8 0 0 5 6 (61167687849076) true = box36647_10_gram596_right := by decide +kernel

private def box36647_10_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram596_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_10_gram597_run0 : Option (Grid 11) := box36647_10_gram597_run0Rows.map Grid.ofRows
private theorem box36647_10_gram597_run0_eq : (box36647_10_gram596_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a67495a465a26542652165956461546152)) = box36647_10_gram597_run0 := by decide +kernel

private def box36647_10_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram597_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a6))).map Grid.toRows)
private def box36647_10_gram597_run8 : Option (Grid 11) := box36647_10_gram597_run8Rows.map Grid.ofRows
private theorem box36647_10_gram597_run8_eq : (box36647_10_gram597_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a6)) = box36647_10_gram597_run8 := by decide +kernel

private def box36647_10_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram597_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051))).map Grid.toRows)
private def box36647_10_gram597_run16 : Option (Grid 11) := box36647_10_gram597_run16Rows.map Grid.ofRows
private theorem box36647_10_gram597_run16_eq : (box36647_10_gram597_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051)) = box36647_10_gram597_run16 := by decide +kernel

private theorem box36647_10_gram597_run : box36647_10_gram596_left.bind (run row36647Orientation.signs 23 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a67495a465a26542652165956461546152) = box36647_10_gram597_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a67495a465a26542652165956461546152 box36647_10_gram597_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a6 box36647_10_gram597_run8_eq (box36647_10_gram597_run16_eq))

def box36647_10_gram597 : Tree 11 := .close 23 0x40a8a08480738742a0427042405182a97492a0525042a9614051502192a67495a465a26542652165956461546152
private theorem box36647_10_gram597_checked : box36647_10_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram596_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram597_run (by decide +kernel)

private def box36647_10_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram596_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a0525042405150217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_10_gram598_run0 : Option (Grid 11) := box36647_10_gram598_run0Rows.map Grid.ofRows
private theorem box36647_10_gram598_run0_eq : (box36647_10_gram596_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a0525042405150217495a465a26542652165956461546152)) = box36647_10_gram598_run0 := by decide +kernel

private def box36647_10_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram598_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a052504240515021))).map Grid.toRows)
private def box36647_10_gram598_run8 : Option (Grid 11) := box36647_10_gram598_run8Rows.map Grid.ofRows
private theorem box36647_10_gram598_run8_eq : (box36647_10_gram598_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a052504240515021)) = box36647_10_gram598_run8 := by decide +kernel

private def box36647_10_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram598_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791))).map Grid.toRows)
private def box36647_10_gram598_run16 : Option (Grid 11) := box36647_10_gram598_run16Rows.map Grid.ofRows
private theorem box36647_10_gram598_run16_eq : (box36647_10_gram598_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791)) = box36647_10_gram598_run16 := by decide +kernel

private def box36647_10_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram598_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742704282a972a5))).map Grid.toRows)
private def box36647_10_gram598_run24 : Option (Grid 11) := box36647_10_gram598_run24Rows.map Grid.ofRows
private theorem box36647_10_gram598_run24_eq : (box36647_10_gram598_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742704282a972a5)) = box36647_10_gram598_run24 := by decide +kernel

private theorem box36647_10_gram598_run : box36647_10_gram596_right.bind (run row36647Orientation.signs 31 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a0525042405150217495a465a26542652165956461546152) = box36647_10_gram598_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a0525042405150217495a465a26542652165956461546152 box36647_10_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a052504240515021 box36647_10_gram598_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791 box36647_10_gram598_run16_eq (box36647_10_gram598_run24_eq)))

def box36647_10_gram598 : Tree 11 := .close 31 0x40a8a08480738742704282a972a5a7657492769192a676a572a5a042a791a961405171959154a0525042405150217495a465a26542652165956461546152
private theorem box36647_10_gram598_checked : box36647_10_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram596_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram598_run (by decide +kernel)

def box36647_10_gram596 : Tree 11 := .split 13 0xa96182546154425121a66194a9649864915442a6a49695648654 5 6 (61167687849076) box36647_10_gram597 box36647_10_gram598
private theorem box36647_10_gram596_checked : box36647_10_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram595_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram596_run box36647_10_gram596_left_eq box36647_10_gram596_right_eq box36647_10_gram597_checked box36647_10_gram598_checked

private def box36647_10_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram595_right.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a642a621a67495a465a964986495646154))).map Grid.toRows)
private def box36647_10_gram599_run0 : Option (Grid 11) := box36647_10_gram599_run0Rows.map Grid.ofRows
private theorem box36647_10_gram599_run0_eq : (box36647_10_gram595_right.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a642a621a67495a465a964986495646154)) = box36647_10_gram599_run0 := by decide +kernel

private def box36647_10_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run0.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a6))).map Grid.toRows)
private def box36647_10_gram599_run8 : Option (Grid 11) := box36647_10_gram599_run8Rows.map Grid.ofRows
private theorem box36647_10_gram599_run8_eq : (box36647_10_gram599_run0.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a6)) = box36647_10_gram599_run8 := by decide +kernel

private def box36647_10_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run8.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165))).map Grid.toRows)
private def box36647_10_gram599_run16 : Option (Grid 11) := box36647_10_gram599_run16Rows.map Grid.ofRows
private theorem box36647_10_gram599_run16_eq : (box36647_10_gram599_run8.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165)) = box36647_10_gram599_run16 := by decide +kernel

private def box36647_10_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run16.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a0526052))).map Grid.toRows)
private def box36647_10_gram599_run24 : Option (Grid 11) := box36647_10_gram599_run24Rows.map Grid.ofRows
private theorem box36647_10_gram599_run24_eq : (box36647_10_gram599_run16.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a0526052)) = box36647_10_gram599_run24 := by decide +kernel

private def box36647_10_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run24.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a1327074657042769174657165))).map Grid.toRows)
private def box36647_10_gram599_run32 : Option (Grid 11) := box36647_10_gram599_run32Rows.map Grid.ofRows
private theorem box36647_10_gram599_run32_eq : (box36647_10_gram599_run24.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a1327074657042769174657165)) = box36647_10_gram599_run32 := by decide +kernel

private def box36647_10_gram599_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run32.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742))).map Grid.toRows)
private def box36647_10_gram599_run40 : Option (Grid 11) := box36647_10_gram599_run40Rows.map Grid.ofRows
private theorem box36647_10_gram599_run40_eq : (box36647_10_gram599_run32.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742)) = box36647_10_gram599_run40 := by decide +kernel

private def box36647_10_gram599_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run40.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a36185416372324031203210))).map Grid.toRows)
private def box36647_10_gram599_run48 : Option (Grid 11) := box36647_10_gram599_run48Rows.map Grid.ofRows
private theorem box36647_10_gram599_run48_eq : (box36647_10_gram599_run40.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650324043a8a36185416372324031203210)) = box36647_10_gram599_run48 := by decide +kernel

private def box36647_10_gram599_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run48.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650))).map Grid.toRows)
private def box36647_10_gram599_run56 : Option (Grid 11) := box36647_10_gram599_run56Rows.map Grid.ofRows
private theorem box36647_10_gram599_run56_eq : (box36647_10_gram599_run48.bind (run row36647Orientation.signs 8 0x759495747482873282408230321082a980a9a084986431728650)) = box36647_10_gram599_run56 := by decide +kernel

private def box36647_10_gram599_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram599_run56.bind (run row36647Orientation.signs 5 0x75949574748287328240))).map Grid.toRows)
private def box36647_10_gram599_run64 : Option (Grid 11) := box36647_10_gram599_run64Rows.map Grid.ofRows
private theorem box36647_10_gram599_run64_eq : (box36647_10_gram599_run56.bind (run row36647Orientation.signs 5 0x75949574748287328240)) = box36647_10_gram599_run64 := by decide +kernel

private theorem box36647_10_gram599_run : box36647_10_gram595_right.bind (run row36647Orientation.signs 69 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a642a621a67495a465a964986495646154) = box36647_10_gram599_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a642a621a67495a465a964986495646154 box36647_10_gram599_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a6 box36647_10_gram599_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165 box36647_10_gram599_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a0526052 box36647_10_gram599_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a1327074657042769174657165 box36647_10_gram599_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742 box36647_10_gram599_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x759495747482873282408230321082a980a9a084986431728650324043a8a36185416372324031203210 box36647_10_gram599_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x759495747482873282408230321082a980a9a084986431728650 box36647_10_gram599_run56_eq (box36647_10_gram599_run64_eq))))))))

def box36647_10_gram599 : Tree 11 := .close 69 0x759495747482873282408230321082a980a9a084986431728650324043a8a3618541637232403120321043a8a361318031207165807363728742704290a13270746570427691746571657691405182a981a992a67165a052605250427691a96190514051502142652165765482549154715474926152425192a642a621a67495a465a964986495646154
private theorem box36647_10_gram599_checked : box36647_10_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram595_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram599_run (by decide +kernel)

def box36647_10_gram595 : Tree 11 := .split 8 0x615221a6615221a6619491549564a451 4 6 (-186420925855644) box36647_10_gram596 box36647_10_gram599
private theorem box36647_10_gram595_checked : box36647_10_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram589_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram595_run box36647_10_gram595_left_eq box36647_10_gram595_right_eq box36647_10_gram596_checked box36647_10_gram599_checked

def box36647_10_gram589 : Tree 11 := .split 4 0x82a6a49686949564 4 5 (111268983051703) box36647_10_gram590 box36647_10_gram595
private theorem box36647_10_gram589_checked : box36647_10_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram588_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram589_run box36647_10_gram589_left_eq box36647_10_gram589_right_eq box36647_10_gram590_checked box36647_10_gram595_checked

private def box36647_10_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram588_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_10_gram600_run0 : Option (Grid 11) := box36647_10_gram600_run0Rows.map Grid.ofRows
private theorem box36647_10_gram600_run0_eq : (box36647_10_gram588_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a6a4659564)) = box36647_10_gram600_run0 := by decide +kernel

private def box36647_10_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram600_run0.bind (run row36647Orientation.signs 2 0x54626542))).map Grid.toRows)
private def box36647_10_gram600_run8 : Option (Grid 11) := box36647_10_gram600_run8Rows.map Grid.ofRows
private theorem box36647_10_gram600_run8_eq : (box36647_10_gram600_run0.bind (run row36647Orientation.signs 2 0x54626542)) = box36647_10_gram600_run8 := by decide +kernel

private theorem box36647_10_gram600_run : box36647_10_gram588_right.bind (run row36647Orientation.signs 10 0x54626542425121a642656194915442a6a4659564) = box36647_10_gram600_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x54626542425121a642656194915442a6a4659564 box36647_10_gram600_run0_eq (box36647_10_gram600_run8_eq)

def box36647_10_gram600 : Tree 11 := .close 10 0x54626542425121a642656194915442a6a4659564
private theorem box36647_10_gram600_checked : box36647_10_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram588_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram600_run (by decide +kernel)

def box36647_10_gram588 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram589 box36647_10_gram600
private theorem box36647_10_gram588_checked : box36647_10_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram587_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram588_run box36647_10_gram588_left_eq box36647_10_gram588_right_eq box36647_10_gram589_checked box36647_10_gram600_checked

private def box36647_10_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram587_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_10_gram601_run0 : Option (Grid 11) := box36647_10_gram601_run0Rows.map Grid.ofRows
private theorem box36647_10_gram601_run0_eq : (box36647_10_gram587_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_10_gram601_run0 := by decide +kernel

private theorem box36647_10_gram601_run : box36647_10_gram587_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_10_gram601_run0 :=
  box36647_10_gram601_run0_eq

private def box36647_10_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram601_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram601_left : Option (Grid 11) := box36647_10_gram601_leftRows.map Grid.ofRows
private theorem box36647_10_gram601_left_eq : splitChild? row36647Orientation.signs box36647_10_gram601_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram601_left := by decide +kernel

private def box36647_10_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram601_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram601_right : Option (Grid 11) := box36647_10_gram601_rightRows.map Grid.ofRows
private theorem box36647_10_gram601_right_eq : splitChild? row36647Orientation.signs box36647_10_gram601_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram601_right := by decide +kernel

private def box36647_10_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram601_left.bind (run row36647Orientation.signs 7 0x81a921a992a6a964a49698648654))).map Grid.toRows)
private def box36647_10_gram602_run0 : Option (Grid 11) := box36647_10_gram602_run0Rows.map Grid.ofRows
private theorem box36647_10_gram602_run0_eq : (box36647_10_gram601_left.bind (run row36647Orientation.signs 7 0x81a921a992a6a964a49698648654)) = box36647_10_gram602_run0 := by decide +kernel

private theorem box36647_10_gram602_run : box36647_10_gram601_left.bind (run row36647Orientation.signs 7 0x81a921a992a6a964a49698648654) = box36647_10_gram602_run0 :=
  box36647_10_gram602_run0_eq

private def box36647_10_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram602_run0 0 0 4 5 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram602_left : Option (Grid 11) := box36647_10_gram602_leftRows.map Grid.ofRows
private theorem box36647_10_gram602_left_eq : splitChild? row36647Orientation.signs box36647_10_gram602_run0 0 0 4 5 (136319630653016) false = box36647_10_gram602_left := by decide +kernel

private def box36647_10_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram602_run0 0 0 4 5 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram602_right : Option (Grid 11) := box36647_10_gram602_rightRows.map Grid.ofRows
private theorem box36647_10_gram602_right_eq : splitChild? row36647Orientation.signs box36647_10_gram602_run0 0 0 4 5 (136319630653016) true = box36647_10_gram602_right := by decide +kernel

private def box36647_10_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram602_left.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a66184615281a942a621a661849864865491546152))).map Grid.toRows)
private def box36647_10_gram603_run0 : Option (Grid 11) := box36647_10_gram603_run0Rows.map Grid.ofRows
private theorem box36647_10_gram603_run0_eq : (box36647_10_gram602_left.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a66184615281a942a621a661849864865491546152)) = box36647_10_gram603_run0 := by decide +kernel

private def box36647_10_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram603_run0.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a661846152))).map Grid.toRows)
private def box36647_10_gram603_run8 : Option (Grid 11) := box36647_10_gram603_run8Rows.map Grid.ofRows
private theorem box36647_10_gram603_run8_eq : (box36647_10_gram603_run0.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a661846152)) = box36647_10_gram603_run8 := by decide +kernel

private def box36647_10_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram603_run8.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184))).map Grid.toRows)
private def box36647_10_gram603_run16 : Option (Grid 11) := box36647_10_gram603_run16Rows.map Grid.ofRows
private theorem box36647_10_gram603_run16_eq : (box36647_10_gram603_run8.bind (run row36647Orientation.signs 8 0x8254615242512154425121a6618481a96152a96121a66184)) = box36647_10_gram603_run16 := by decide +kernel

private def box36647_10_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram603_run16.bind (run row36647Orientation.signs 4 0x8254615242512154))).map Grid.toRows)
private def box36647_10_gram603_run24 : Option (Grid 11) := box36647_10_gram603_run24Rows.map Grid.ofRows
private theorem box36647_10_gram603_run24_eq : (box36647_10_gram603_run16.bind (run row36647Orientation.signs 4 0x8254615242512154)) = box36647_10_gram603_run24 := by decide +kernel

private theorem box36647_10_gram603_run : box36647_10_gram602_left.bind (run row36647Orientation.signs 28 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a66184615281a942a621a661849864865491546152) = box36647_10_gram603_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a66184615281a942a621a661849864865491546152 box36647_10_gram603_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a661846152 box36647_10_gram603_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8254615242512154425121a6618481a96152a96121a66184 box36647_10_gram603_run16_eq (box36647_10_gram603_run24_eq)))

private def box36647_10_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram603_run24 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram603_left : Option (Grid 11) := box36647_10_gram603_leftRows.map Grid.ofRows
private theorem box36647_10_gram603_left_eq : splitChild? row36647Orientation.signs box36647_10_gram603_run24 0 0 4 6 (-186420925855644) false = box36647_10_gram603_left := by decide +kernel

private def box36647_10_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram603_run24 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram603_right : Option (Grid 11) := box36647_10_gram603_rightRows.map Grid.ofRows
private theorem box36647_10_gram603_right_eq : splitChild? row36647Orientation.signs box36647_10_gram603_run24 0 0 4 6 (-186420925855644) true = box36647_10_gram603_right := by decide +kernel

private def box36647_10_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram603_left.bind (run row36647Orientation.signs 8 0x95a66184a9649154a052504281a942a6a496986495648654a961))).map Grid.toRows)
private def box36647_10_gram604_run0 : Option (Grid 11) := box36647_10_gram604_run0Rows.map Grid.ofRows
private theorem box36647_10_gram604_run0_eq : (box36647_10_gram603_left.bind (run row36647Orientation.signs 8 0x95a66184a9649154a052504281a942a6a496986495648654a961)) = box36647_10_gram604_run0 := by decide +kernel

private def box36647_10_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram604_run0.bind (run row36647Orientation.signs 5 0x95a66184a9649154a052))).map Grid.toRows)
private def box36647_10_gram604_run8 : Option (Grid 11) := box36647_10_gram604_run8Rows.map Grid.ofRows
private theorem box36647_10_gram604_run8_eq : (box36647_10_gram604_run0.bind (run row36647Orientation.signs 5 0x95a66184a9649154a052)) = box36647_10_gram604_run8 := by decide +kernel

private theorem box36647_10_gram604_run : box36647_10_gram603_left.bind (run row36647Orientation.signs 13 0x95a66184a9649154a052504281a942a6a496986495648654a961) = box36647_10_gram604_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x95a66184a9649154a052504281a942a6a496986495648654a961 box36647_10_gram604_run0_eq (box36647_10_gram604_run8_eq)

private def box36647_10_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram604_run8 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram604_left : Option (Grid 11) := box36647_10_gram604_leftRows.map Grid.ofRows
private theorem box36647_10_gram604_left_eq : splitChild? row36647Orientation.signs box36647_10_gram604_run8 0 0 5 6 (61167687849076) false = box36647_10_gram604_left := by decide +kernel

private def box36647_10_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram604_run8 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram604_right : Option (Grid 11) := box36647_10_gram604_rightRows.map Grid.ofRows
private theorem box36647_10_gram604_right_eq : splitChild? row36647Orientation.signs box36647_10_gram604_run8 0 0 5 6 (61167687849076) true = box36647_10_gram604_right := by decide +kernel

private def box36647_10_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram604_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a04270424051749292a682a67495a465a26542659564a961))).map Grid.toRows)
private def box36647_10_gram605_run0 : Option (Grid 11) := box36647_10_gram605_run0Rows.map Grid.ofRows
private theorem box36647_10_gram605_run0_eq : (box36647_10_gram604_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a04270424051749292a682a67495a465a26542659564a961)) = box36647_10_gram605_run0 := by decide +kernel

private def box36647_10_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram605_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492))).map Grid.toRows)
private def box36647_10_gram605_run8 : Option (Grid 11) := box36647_10_gram605_run8Rows.map Grid.ofRows
private theorem box36647_10_gram605_run8_eq : (box36647_10_gram605_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240517492)) = box36647_10_gram605_run8 := by decide +kernel

private theorem box36647_10_gram605_run : box36647_10_gram604_left.bind (run row36647Orientation.signs 16 0x40a8a08480738742a04270424051749292a682a67495a465a26542659564a961) = box36647_10_gram605_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x40a8a08480738742a04270424051749292a682a67495a465a26542659564a961 box36647_10_gram605_run0_eq (box36647_10_gram605_run8_eq)

def box36647_10_gram605 : Tree 11 := .close 16 0x40a8a08480738742a04270424051749292a682a67495a465a26542659564a961
private theorem box36647_10_gram605_checked : box36647_10_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram604_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram605_run (by decide +kernel)

private def box36647_10_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram604_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a961405176949154715442a6a4657465a2659564865461546152))).map Grid.toRows)
private def box36647_10_gram606_run0 : Option (Grid 11) := box36647_10_gram606_run0Rows.map Grid.ofRows
private theorem box36647_10_gram606_run0_eq : (box36647_10_gram604_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a961405176949154715442a6a4657465a2659564865461546152)) = box36647_10_gram606_run0 := by decide +kernel

private def box36647_10_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram606_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a9614051769491547154))).map Grid.toRows)
private def box36647_10_gram606_run8 : Option (Grid 11) := box36647_10_gram606_run8Rows.map Grid.ofRows
private theorem box36647_10_gram606_run8_eq : (box36647_10_gram606_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a9614051769491547154)) = box36647_10_gram606_run8 := by decide +kernel

private def box36647_10_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram606_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6))).map Grid.toRows)
private def box36647_10_gram606_run16 : Option (Grid 11) := box36647_10_gram606_run16Rows.map Grid.ofRows
private theorem box36647_10_gram606_run16_eq : (box36647_10_gram606_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a672a5a7657492a79192a6)) = box36647_10_gram606_run16 := by decide +kernel

private def box36647_10_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram606_run16.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_10_gram606_run24 : Option (Grid 11) := box36647_10_gram606_run24Rows.map Grid.ofRows
private theorem box36647_10_gram606_run24_eq : (box36647_10_gram606_run16.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_10_gram606_run24 := by decide +kernel

private theorem box36647_10_gram606_run : box36647_10_gram604_right.bind (run row36647Orientation.signs 28 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a961405176949154715442a6a4657465a2659564865461546152) = box36647_10_gram606_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a961405176949154715442a6a4657465a2659564865461546152 box36647_10_gram606_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a9614051769491547154 box36647_10_gram606_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a042704282a672a5a7657492a79192a6 box36647_10_gram606_run16_eq (box36647_10_gram606_run24_eq)))

def box36647_10_gram606 : Tree 11 := .close 28 0x40a8a08480738742a042704282a672a5a7657492a79192a6749671657691a961405176949154715442a6a4657465a2659564865461546152
private theorem box36647_10_gram606_checked : box36647_10_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram604_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram606_run (by decide +kernel)

def box36647_10_gram604 : Tree 11 := .split 13 0x95a66184a9649154a052504281a942a6a496986495648654a961 5 6 (61167687849076) box36647_10_gram605 box36647_10_gram606
private theorem box36647_10_gram604_checked : box36647_10_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram603_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram604_run box36647_10_gram604_left_eq box36647_10_gram604_right_eq box36647_10_gram605_checked box36647_10_gram606_checked

private def box36647_10_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram603_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_10_gram607_run0 : Option (Grid 11) := box36647_10_gram607_run0Rows.map Grid.ofRows
private theorem box36647_10_gram607_run0_eq : (box36647_10_gram603_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_10_gram607_run0 := by decide +kernel

private theorem box36647_10_gram607_run : box36647_10_gram603_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_10_gram607_run0 :=
  box36647_10_gram607_run0_eq

private def box36647_10_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram607_run0 0 0 5 6 (61167687849076) false).map Grid.toRows)
private def box36647_10_gram607_left : Option (Grid 11) := box36647_10_gram607_leftRows.map Grid.ofRows
private theorem box36647_10_gram607_left_eq : splitChild? row36647Orientation.signs box36647_10_gram607_run0 0 0 5 6 (61167687849076) false = box36647_10_gram607_left := by decide +kernel

private def box36647_10_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram607_run0 0 0 5 6 (61167687849076) true).map Grid.toRows)
private def box36647_10_gram607_right : Option (Grid 11) := box36647_10_gram607_rightRows.map Grid.ofRows
private theorem box36647_10_gram607_right_eq : splitChild? row36647Orientation.signs box36647_10_gram607_run0 0 0 5 6 (61167687849076) true = box36647_10_gram607_right := by decide +kernel

private def box36647_10_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram607_left.bind (run row36647Orientation.signs 5 0x51646154615265424265))).map Grid.toRows)
private def box36647_10_gram608_run0 : Option (Grid 11) := box36647_10_gram608_run0Rows.map Grid.ofRows
private theorem box36647_10_gram608_run0_eq : (box36647_10_gram607_left.bind (run row36647Orientation.signs 5 0x51646154615265424265)) = box36647_10_gram608_run0 := by decide +kernel

private theorem box36647_10_gram608_run : box36647_10_gram607_left.bind (run row36647Orientation.signs 5 0x51646154615265424265) = box36647_10_gram608_run0 :=
  box36647_10_gram608_run0_eq

def box36647_10_gram608 : Tree 11 := .close 5 0x51646154615265424265
private theorem box36647_10_gram608_checked : box36647_10_gram608.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram607_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram608_run (by decide +kernel)

private def box36647_10_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram607_right.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265a1652165956491648654915461546152))).map Grid.toRows)
private def box36647_10_gram609_run0 : Option (Grid 11) := box36647_10_gram609_run0Rows.map Grid.ofRows
private theorem box36647_10_gram609_run0_eq : (box36647_10_gram607_right.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265a1652165956491648654915461546152)) = box36647_10_gram609_run0 := by decide +kernel

private def box36647_10_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram609_run0.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265))).map Grid.toRows)
private def box36647_10_gram609_run8 : Option (Grid 11) := box36647_10_gram609_run8Rows.map Grid.ofRows
private theorem box36647_10_gram609_run8_eq : (box36647_10_gram609_run0.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265)) = box36647_10_gram609_run8 := by decide +kernel

private def box36647_10_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram609_run8.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a1))).map Grid.toRows)
private def box36647_10_gram609_run16 : Option (Grid 11) := box36647_10_gram609_run16Rows.map Grid.ofRows
private theorem box36647_10_gram609_run16_eq : (box36647_10_gram609_run8.bind (run row36647Orientation.signs 8 0x87428732327131203210319774657165749293a1)) = box36647_10_gram609_run16 := by decide +kernel

private def box36647_10_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram609_run16.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_10_gram609_run24 : Option (Grid 11) := box36647_10_gram609_run24Rows.map Grid.ofRows
private theorem box36647_10_gram609_run24_eq : (box36647_10_gram609_run16.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_10_gram609_run24 := by decide +kernel

private theorem box36647_10_gram609_run : box36647_10_gram607_right.bind (run row36647Orientation.signs 26 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265a1652165956491648654915461546152) = box36647_10_gram609_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265a1652165956491648654915461546152 box36647_10_gram609_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265 box36647_10_gram609_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x87428732327131203210319774657165749293a1 box36647_10_gram609_run16_eq (box36647_10_gram609_run24_eq)))

def box36647_10_gram609 : Tree 11 := .close 26 0x87428732327131203210319774657165749293a17691a961312082a674957195a2654265a1652165956491648654915461546152
private theorem box36647_10_gram609_checked : box36647_10_gram609.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram607_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram609_run (by decide +kernel)

def box36647_10_gram607 : Tree 11 := .split 2 0x42a69564 5 6 (61167687849076) box36647_10_gram608 box36647_10_gram609
private theorem box36647_10_gram607_checked : box36647_10_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram603_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram607_run box36647_10_gram607_left_eq box36647_10_gram607_right_eq box36647_10_gram608_checked box36647_10_gram609_checked

def box36647_10_gram603 : Tree 11 := .split 28 0x8254615242512154425121a6618481a96152a96121a66184615281a921a6a961615221a66184615281a942a621a661849864865491546152 4 6 (-186420925855644) box36647_10_gram604 box36647_10_gram607
private theorem box36647_10_gram603_checked : box36647_10_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram602_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram603_run box36647_10_gram603_left_eq box36647_10_gram603_right_eq box36647_10_gram604_checked box36647_10_gram607_checked

private def box36647_10_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram602_right.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a476946184a9649864865471546152a4517451))).map Grid.toRows)
private def box36647_10_gram610_run0 : Option (Grid 11) := box36647_10_gram610_run0Rows.map Grid.ofRows
private theorem box36647_10_gram610_run0_eq : (box36647_10_gram602_right.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a476946184a9649864865471546152a4517451)) = box36647_10_gram610_run0 := by decide +kernel

private def box36647_10_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run0.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a47694))).map Grid.toRows)
private def box36647_10_gram610_run8 : Option (Grid 11) := box36647_10_gram610_run8Rows.map Grid.ofRows
private theorem box36647_10_gram610_run8_eq : (box36647_10_gram610_run0.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a47694)) = box36647_10_gram610_run8 := by decide +kernel

private def box36647_10_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run8.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1))).map Grid.toRows)
private def box36647_10_gram610_run16 : Option (Grid 11) := box36647_10_gram610_run16Rows.map Grid.ofRows
private theorem box36647_10_gram610_run16_eq : (box36647_10_gram610_run8.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1)) = box36647_10_gram610_run16 := by decide +kernel

private def box36647_10_gram610_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run16.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961))).map Grid.toRows)
private def box36647_10_gram610_run24 : Option (Grid 11) := box36647_10_gram610_run24Rows.map Grid.ofRows
private theorem box36647_10_gram610_run24_eq : (box36647_10_gram610_run16.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961)) = box36647_10_gram610_run24 := by decide +kernel

private def box36647_10_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run24.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a1))).map Grid.toRows)
private def box36647_10_gram610_run32 : Option (Grid 11) := box36647_10_gram610_run32Rows.map Grid.ofRows
private theorem box36647_10_gram610_run32_eq : (box36647_10_gram610_run24.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a1)) = box36647_10_gram610_run32 := by decide +kernel

private def box36647_10_gram610_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run32.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154))).map Grid.toRows)
private def box36647_10_gram610_run40 : Option (Grid 11) := box36647_10_gram610_run40Rows.map Grid.ofRows
private theorem box36647_10_gram610_run40_eq : (box36647_10_gram610_run32.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154)) = box36647_10_gram610_run40 := by decide +kernel

private def box36647_10_gram610_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run40.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a1769174969154))).map Grid.toRows)
private def box36647_10_gram610_run48 : Option (Grid 11) := box36647_10_gram610_run48Rows.map Grid.ofRows
private theorem box36647_10_gram610_run48_eq : (box36647_10_gram610_run40.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1769174969154715495a1769174969154)) = box36647_10_gram610_run48 := by decide +kernel

private def box36647_10_gram610_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run48.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1))).map Grid.toRows)
private def box36647_10_gram610_run56 : Option (Grid 11) := box36647_10_gram610_run56Rows.map Grid.ofRows
private theorem box36647_10_gram610_run56_eq : (box36647_10_gram610_run48.bind (run row36647Orientation.signs 8 0x74969154715495a1769174969154715495a1)) = box36647_10_gram610_run56 := by decide +kernel

private def box36647_10_gram610_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_run56.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_10_gram610_run64 : Option (Grid 11) := box36647_10_gram610_run64Rows.map Grid.ofRows
private theorem box36647_10_gram610_run64_eq : (box36647_10_gram610_run56.bind (run row36647Orientation.signs 1 0x7496)) = box36647_10_gram610_run64 := by decide +kernel

private theorem box36647_10_gram610_run : box36647_10_gram602_right.bind (run row36647Orientation.signs 65 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a476946184a9649864865471546152a4517451) = box36647_10_gram610_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a476946184a9649864865471546152a4517451 box36647_10_gram610_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a47694 box36647_10_gram610_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1 box36647_10_gram610_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961 box36647_10_gram610_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a1 box36647_10_gram610_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154 box36647_10_gram610_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x74969154715495a1769174969154715495a1769174969154715495a1769174969154 box36647_10_gram610_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x74969154715495a1769174969154715495a1 box36647_10_gram610_run56_eq (box36647_10_gram610_run64_eq))))))))

private def box36647_10_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram610_run64 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram610_left : Option (Grid 11) := box36647_10_gram610_leftRows.map Grid.ofRows
private theorem box36647_10_gram610_left_eq : splitChild? row36647Orientation.signs box36647_10_gram610_run64 0 0 4 6 (-186420925855644) false = box36647_10_gram610_left := by decide +kernel

private def box36647_10_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram610_run64 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram610_right : Option (Grid 11) := box36647_10_gram610_rightRows.map Grid.ofRows
private theorem box36647_10_gram610_right_eq : splitChild? row36647Orientation.signs box36647_10_gram610_run64 0 0 4 6 (-186420925855644) true = box36647_10_gram610_right := by decide +kernel

private def box36647_10_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_left.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475a7656184986495648654a7917691a961))).map Grid.toRows)
private def box36647_10_gram611_run0 : Option (Grid 11) := box36647_10_gram611_run0Rows.map Grid.ofRows
private theorem box36647_10_gram611_run0_eq : (box36647_10_gram610_left.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475a7656184986495648654a7917691a961)) = box36647_10_gram611_run0 := by decide +kernel

private def box36647_10_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run0.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475))).map Grid.toRows)
private def box36647_10_gram611_run8 : Option (Grid 11) := box36647_10_gram611_run8Rows.map Grid.ofRows
private theorem box36647_10_gram611_run8_eq : (box36647_10_gram611_run0.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475)) = box36647_10_gram611_run8 := by decide +kernel

private def box36647_10_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run8.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a68254915471547492))).map Grid.toRows)
private def box36647_10_gram611_run16 : Option (Grid 11) := box36647_10_gram611_run16Rows.map Grid.ofRows
private theorem box36647_10_gram611_run16_eq : (box36647_10_gram611_run8.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a68254915471547492)) = box36647_10_gram611_run16 := by decide +kernel

private def box36647_10_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run16.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961))).map Grid.toRows)
private def box36647_10_gram611_run24 : Option (Grid 11) := box36647_10_gram611_run24Rows.map Grid.ofRows
private theorem box36647_10_gram611_run24_eq : (box36647_10_gram611_run16.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961)) = box36647_10_gram611_run24 := by decide +kernel

private def box36647_10_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run24.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a67496))).map Grid.toRows)
private def box36647_10_gram611_run32 : Option (Grid 11) := box36647_10_gram611_run32Rows.map Grid.ofRows
private theorem box36647_10_gram611_run32_eq : (box36647_10_gram611_run24.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a67496)) = box36647_10_gram611_run32 := by decide +kernel

private def box36647_10_gram611_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run32.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042))).map Grid.toRows)
private def box36647_10_gram611_run40 : Option (Grid 11) := box36647_10_gram611_run40Rows.map Grid.ofRows
private theorem box36647_10_gram611_run40_eq : (box36647_10_gram611_run32.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042)) = box36647_10_gram611_run40 := by decide +kernel

private def box36647_10_gram611_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run40.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a9))).map Grid.toRows)
private def box36647_10_gram611_run48 : Option (Grid 11) := box36647_10_gram611_run48Rows.map Grid.ofRows
private theorem box36647_10_gram611_run48_eq : (box36647_10_gram611_run40.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a9)) = box36647_10_gram611_run48 := by decide +kernel

private def box36647_10_gram611_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run48.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073))).map Grid.toRows)
private def box36647_10_gram611_run56 : Option (Grid 11) := box36647_10_gram611_run56Rows.map Grid.ofRows
private theorem box36647_10_gram611_run56_eq : (box36647_10_gram611_run48.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073)) = box36647_10_gram611_run56 := by decide +kernel

private def box36647_10_gram611_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run56.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a0427042))).map Grid.toRows)
private def box36647_10_gram611_run64 : Option (Grid 11) := box36647_10_gram611_run64Rows.map Grid.ofRows
private theorem box36647_10_gram611_run64_eq : (box36647_10_gram611_run56.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a892a682a69864807343828742a0427042)) = box36647_10_gram611_run64 := by decide +kernel

private def box36647_10_gram611_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run64.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a8))).map Grid.toRows)
private def box36647_10_gram611_run72 : Option (Grid 11) := box36647_10_gram611_run72Rows.map Grid.ofRows
private theorem box36647_10_gram611_run72_eq : (box36647_10_gram611_run64.bind (run row36647Orientation.signs 8 0x987387437482938243829372437287328240324040a8)) = box36647_10_gram611_run72 := by decide +kernel

private def box36647_10_gram611_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram611_run72.bind (run row36647Orientation.signs 3 0x987387437482))).map Grid.toRows)
private def box36647_10_gram611_run80 : Option (Grid 11) := box36647_10_gram611_run80Rows.map Grid.ofRows
private theorem box36647_10_gram611_run80_eq : (box36647_10_gram611_run72.bind (run row36647Orientation.signs 3 0x987387437482)) = box36647_10_gram611_run80 := by decide +kernel

private theorem box36647_10_gram611_run : box36647_10_gram610_left.bind (run row36647Orientation.signs 83 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475a7656184986495648654a7917691a961) = box36647_10_gram611_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475a7656184986495648654a7917691a961 box36647_10_gram611_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475 box36647_10_gram611_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a68254915471547492 box36647_10_gram611_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961 box36647_10_gram611_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a67496 box36647_10_gram611_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042 box36647_10_gram611_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a9 box36647_10_gram611_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073 box36647_10_gram611_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x987387437482938243829372437287328240324040a892a682a69864807343828742a0427042 box36647_10_gram611_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x987387437482938243829372437287328240324040a8 box36647_10_gram611_run72_eq (box36647_10_gram611_run80_eq))))))))))

def box36647_10_gram611 : Tree 11 := .close 83 0x987387437482938243829372437287328240324040a892a682a69864807343828742a04270423270824086a982a67496986470838073874280427042769140514380824086a982a67496618498647154807387428042704250427691a961425186a982a674962165618498649154715474927691a961405186a995a692a682549154715474925042a96195a692a642a6a4967496a475a7656184986495648654a7917691a961
private theorem box36647_10_gram611_checked : box36647_10_gram611.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram610_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram611_run (by decide +kernel)

private def box36647_10_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram610_right.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864956491546154704295a1a7917691a961))).map Grid.toRows)
private def box36647_10_gram612_run0 : Option (Grid 11) := box36647_10_gram612_run0Rows.map Grid.ofRows
private theorem box36647_10_gram612_run0_eq : (box36647_10_gram610_right.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864956491546154704295a1a7917691a961)) = box36647_10_gram612_run0 := by decide +kernel

private def box36647_10_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run0.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864))).map Grid.toRows)
private def box36647_10_gram612_run8 : Option (Grid 11) := box36647_10_gram612_run8Rows.map Grid.ofRows
private theorem box36647_10_gram612_run8_eq : (box36647_10_gram612_run0.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864)) = box36647_10_gram612_run8 := by decide +kernel

private def box36647_10_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run8.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a961))).map Grid.toRows)
private def box36647_10_gram612_run16 : Option (Grid 11) := box36647_10_gram612_run16Rows.map Grid.ofRows
private theorem box36647_10_gram612_run16_eq : (box36647_10_gram612_run8.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a961)) = box36647_10_gram612_run16 := by decide +kernel

private def box36647_10_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run16.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a961405132703120))).map Grid.toRows)
private def box36647_10_gram612_run24 : Option (Grid 11) := box36647_10_gram612_run24Rows.map Grid.ofRows
private theorem box36647_10_gram612_run24_eq : (box36647_10_gram612_run16.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a961405132703120)) = box36647_10_gram612_run24 := by decide +kernel

private def box36647_10_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run24.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a6716580737492))).map Grid.toRows)
private def box36647_10_gram612_run32 : Option (Grid 11) := box36647_10_gram612_run32Rows.map Grid.ofRows
private theorem box36647_10_gram612_run32_eq : (box36647_10_gram612_run24.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a6716580737492)) = box36647_10_gram612_run32 := by decide +kernel

private def box36647_10_gram612_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run32.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a342704276918541))).map Grid.toRows)
private def box36647_10_gram612_run40 : Option (Grid 11) := box36647_10_gram612_run40Rows.map Grid.ofRows
private theorem box36647_10_gram612_run40_eq : (box36647_10_gram612_run32.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a342704276918541)) = box36647_10_gram612_run40 := by decide +kernel

private def box36647_10_gram612_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run40.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a8))).map Grid.toRows)
private def box36647_10_gram612_run48 : Option (Grid 11) := box36647_10_gram612_run48Rows.map Grid.ofRows
private theorem box36647_10_gram612_run48_eq : (box36647_10_gram612_run40.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a8)) = box36647_10_gram612_run48 := by decide +kernel

private def box36647_10_gram612_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run48.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382))).map Grid.toRows)
private def box36647_10_gram612_run56 : Option (Grid 11) := box36647_10_gram612_run56Rows.map Grid.ofRows
private theorem box36647_10_gram612_run56_eq : (box36647_10_gram612_run48.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382)) = box36647_10_gram612_run56 := by decide +kernel

private def box36647_10_gram612_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run56.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691))).map Grid.toRows)
private def box36647_10_gram612_run64 : Option (Grid 11) := box36647_10_gram612_run64Rows.map Grid.ofRows
private theorem box36647_10_gram612_run64_eq : (box36647_10_gram612_run56.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691)) = box36647_10_gram612_run64 := by decide +kernel

private def box36647_10_gram612_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run64.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a76576946384))).map Grid.toRows)
private def box36647_10_gram612_run72 : Option (Grid 11) := box36647_10_gram612_run72Rows.map Grid.ofRows
private theorem box36647_10_gram612_run72_eq : (box36647_10_gram612_run64.bind (run row36647Orientation.signs 8 0x43824372321082a642a63176a475a76576946384)) = box36647_10_gram612_run72 := by decide +kernel

private def box36647_10_gram612_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram612_run72.bind (run row36647Orientation.signs 2 0x43824372))).map Grid.toRows)
private def box36647_10_gram612_run80 : Option (Grid 11) := box36647_10_gram612_run80Rows.map Grid.ofRows
private theorem box36647_10_gram612_run80_eq : (box36647_10_gram612_run72.bind (run row36647Orientation.signs 2 0x43824372)) = box36647_10_gram612_run80 := by decide +kernel

private theorem box36647_10_gram612_run : box36647_10_gram610_right.bind (run row36647Orientation.signs 82 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864956491546154704295a1a7917691a961) = box36647_10_gram612_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864956491546154704295a1a7917691a961 box36647_10_gram612_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864 box36647_10_gram612_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a961 box36647_10_gram612_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a961405132703120 box36647_10_gram612_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a6716580737492 box36647_10_gram612_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a342704276918541 box36647_10_gram612_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a8 box36647_10_gram612_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382 box36647_10_gram612_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691 box36647_10_gram612_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x43824372321082a642a63176a475a76576946384 box36647_10_gram612_run72_eq (box36647_10_gram612_run80_eq))))))))))

def box36647_10_gram612 : Tree 11 := .close 82 0x43824372321082a642a63176a475a7657694638471547482438286726372437287327691824032403120321082a6716580734382865287427042769131808240324043a87165807374928742a34270427691854182403240431081a992a67165807374928742804270427691a96140513270312092a6825491547154749270425042a9614251327092a642a6a475a76521659864956491546154704295a1a7917691a961
private theorem box36647_10_gram612_checked : box36647_10_gram612.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram610_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram612_run (by decide +kernel)

def box36647_10_gram610 : Tree 11 := .split 65 0x74969154715495a1769174969154715495a1769174969154715495a17691749691547691715495a17496915495a176919154715495a14051749676916184915495a181a995a691546152a052504295a1a961425121656184218482549154615295a1425181a995a682a642a621a691a476946184a9649864865471546152a4517451 4 6 (-186420925855644) box36647_10_gram611 box36647_10_gram612
private theorem box36647_10_gram610_checked : box36647_10_gram610.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram602_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram610_run box36647_10_gram610_left_eq box36647_10_gram610_right_eq box36647_10_gram611_checked box36647_10_gram612_checked

def box36647_10_gram602 : Tree 11 := .split 7 0x81a921a992a6a964a49698648654 4 5 (136319630653016) box36647_10_gram603 box36647_10_gram610
private theorem box36647_10_gram602_checked : box36647_10_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram601_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram602_run box36647_10_gram602_left_eq box36647_10_gram602_right_eq box36647_10_gram603_checked box36647_10_gram610_checked

private theorem box36647_10_gram613_run : box36647_10_gram601_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram601_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram601_right

private def box36647_10_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram601_right 0 0 4 5 (136319630653016) false).map Grid.toRows)
private def box36647_10_gram613_left : Option (Grid 11) := box36647_10_gram613_leftRows.map Grid.ofRows
private theorem box36647_10_gram613_left_eq : splitChild? row36647Orientation.signs box36647_10_gram601_right 0 0 4 5 (136319630653016) false = box36647_10_gram613_left := by decide +kernel

private def box36647_10_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram601_right 0 0 4 5 (136319630653016) true).map Grid.toRows)
private def box36647_10_gram613_right : Option (Grid 11) := box36647_10_gram613_rightRows.map Grid.ofRows
private theorem box36647_10_gram613_right_eq : splitChild? row36647Orientation.signs box36647_10_gram601_right 0 0 4 5 (136319630653016) true = box36647_10_gram613_right := by decide +kernel

private def box36647_10_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram613_left.bind (run row36647Orientation.signs 8 0x6542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_10_gram614_run0 : Option (Grid 11) := box36647_10_gram614_run0Rows.map Grid.ofRows
private theorem box36647_10_gram614_run0_eq : (box36647_10_gram613_left.bind (run row36647Orientation.signs 8 0x6542425121a66194915442a6a4659564)) = box36647_10_gram614_run0 := by decide +kernel

private theorem box36647_10_gram614_run : box36647_10_gram613_left.bind (run row36647Orientation.signs 8 0x6542425121a66194915442a6a4659564) = box36647_10_gram614_run0 :=
  box36647_10_gram614_run0_eq

def box36647_10_gram614 : Tree 11 := .close 8 0x6542425121a66194915442a6a4659564
private theorem box36647_10_gram614_checked : box36647_10_gram614.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram613_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram614_run (by decide +kernel)

private def box36647_10_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram613_right.bind (run row36647Orientation.signs 8 0x516461526542425142656451615421546152425121a6618481a942a6a465a964986486549154a451))).map Grid.toRows)
private def box36647_10_gram615_run0 : Option (Grid 11) := box36647_10_gram615_run0Rows.map Grid.ofRows
private theorem box36647_10_gram615_run0_eq : (box36647_10_gram613_right.bind (run row36647Orientation.signs 8 0x516461526542425142656451615421546152425121a6618481a942a6a465a964986486549154a451)) = box36647_10_gram615_run0 := by decide +kernel

private def box36647_10_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram615_run0.bind (run row36647Orientation.signs 8 0x516461526542425142656451615421546152425121a66184))).map Grid.toRows)
private def box36647_10_gram615_run8 : Option (Grid 11) := box36647_10_gram615_run8Rows.map Grid.ofRows
private theorem box36647_10_gram615_run8_eq : (box36647_10_gram615_run0.bind (run row36647Orientation.signs 8 0x516461526542425142656451615421546152425121a66184)) = box36647_10_gram615_run8 := by decide +kernel

private def box36647_10_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram615_run8.bind (run row36647Orientation.signs 4 0x5164615265424251))).map Grid.toRows)
private def box36647_10_gram615_run16 : Option (Grid 11) := box36647_10_gram615_run16Rows.map Grid.ofRows
private theorem box36647_10_gram615_run16_eq : (box36647_10_gram615_run8.bind (run row36647Orientation.signs 4 0x5164615265424251)) = box36647_10_gram615_run16 := by decide +kernel

private theorem box36647_10_gram615_run : box36647_10_gram613_right.bind (run row36647Orientation.signs 20 0x516461526542425142656451615421546152425121a6618481a942a6a465a964986486549154a451) = box36647_10_gram615_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x516461526542425142656451615421546152425121a6618481a942a6a465a964986486549154a451 box36647_10_gram615_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x516461526542425142656451615421546152425121a66184 box36647_10_gram615_run8_eq (box36647_10_gram615_run16_eq))

def box36647_10_gram615 : Tree 11 := .close 20 0x516461526542425142656451615421546152425121a6618481a942a6a465a964986486549154a451
private theorem box36647_10_gram615_checked : box36647_10_gram615.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram613_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram615_run (by decide +kernel)

def box36647_10_gram613 : Tree 11 := .split 0 0x0 4 5 (136319630653016) box36647_10_gram614 box36647_10_gram615
private theorem box36647_10_gram613_checked : box36647_10_gram613.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram601_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram613_run box36647_10_gram613_left_eq box36647_10_gram613_right_eq box36647_10_gram614_checked box36647_10_gram615_checked

def box36647_10_gram601 : Tree 11 := .split 2 0x9154a451 4 6 (-173895602054987) box36647_10_gram602 box36647_10_gram613
private theorem box36647_10_gram601_checked : box36647_10_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram587_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram601_run box36647_10_gram601_left_eq box36647_10_gram601_right_eq box36647_10_gram602_checked box36647_10_gram613_checked

def box36647_10_gram587 : Tree 11 := .split 2 0xa2656152 4 5 (123794306852360) box36647_10_gram588 box36647_10_gram601
theorem box36647_10_gram587_checked : box36647_10_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram586_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram587_run box36647_10_gram587_left_eq box36647_10_gram587_right_eq box36647_10_gram588_checked box36647_10_gram601_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
