module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box02.Bounds

/-! # Gram checks for row 29424 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_2_gram6_run : box29424_2_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_2_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_2_gram0_right

private def box29424_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram0_right 0 0 2 4 (-101511779470539) false).map Grid.toRows)
private def box29424_2_gram6_left : Option (Grid 12) := box29424_2_gram6_leftRows.map Grid.ofRows
private theorem box29424_2_gram6_left_eq : splitChild? row29424Orientation.signs box29424_2_gram0_right 0 0 2 4 (-101511779470539) false = box29424_2_gram6_left := by decide +kernel

private def box29424_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram0_right 0 0 2 4 (-101511779470539) true).map Grid.toRows)
private def box29424_2_gram6_right : Option (Grid 12) := box29424_2_gram6_rightRows.map Grid.ofRows
private theorem box29424_2_gram6_right_eq : splitChild? row29424Orientation.signs box29424_2_gram0_right 0 0 2 4 (-101511779470539) true = box29424_2_gram6_right := by decide +kernel

private def box29424_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240))).map Grid.toRows)
private def box29424_2_gram7_run0 : Option (Grid 12) := box29424_2_gram7_run0Rows.map Grid.ofRows
private theorem box29424_2_gram7_run0_eq : (box29424_2_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240)) = box29424_2_gram7_run0 := by decide +kernel

private theorem box29424_2_gram7_run : box29424_2_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240) = box29424_2_gram7_run0 :=
  box29424_2_gram7_run0_eq

private def box29424_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram7_run0 0 0 0 8 (158793572483719) false).map Grid.toRows)
private def box29424_2_gram7_left : Option (Grid 12) := box29424_2_gram7_leftRows.map Grid.ofRows
private theorem box29424_2_gram7_left_eq : splitChild? row29424Orientation.signs box29424_2_gram7_run0 0 0 0 8 (158793572483719) false = box29424_2_gram7_left := by decide +kernel

private def box29424_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram7_run0 0 0 0 8 (158793572483719) true).map Grid.toRows)
private def box29424_2_gram7_right : Option (Grid 12) := box29424_2_gram7_rightRows.map Grid.ofRows
private theorem box29424_2_gram7_right_eq : splitChild? row29424Orientation.signs box29424_2_gram7_run0 0 0 0 8 (158793572483719) true = box29424_2_gram7_right := by decide +kernel

private def box29424_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram7_left.bind (run row29424Orientation.signs 2 0x87608420))).map Grid.toRows)
private def box29424_2_gram8_run0 : Option (Grid 12) := box29424_2_gram8_run0Rows.map Grid.ofRows
private theorem box29424_2_gram8_run0_eq : (box29424_2_gram7_left.bind (run row29424Orientation.signs 2 0x87608420)) = box29424_2_gram8_run0 := by decide +kernel

private theorem box29424_2_gram8_run : box29424_2_gram7_left.bind (run row29424Orientation.signs 2 0x87608420) = box29424_2_gram8_run0 :=
  box29424_2_gram8_run0_eq

private def box29424_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram8_run0 0 0 2 4 (-141447397404516) false).map Grid.toRows)
private def box29424_2_gram8_left : Option (Grid 12) := box29424_2_gram8_leftRows.map Grid.ofRows
private theorem box29424_2_gram8_left_eq : splitChild? row29424Orientation.signs box29424_2_gram8_run0 0 0 2 4 (-141447397404516) false = box29424_2_gram8_left := by decide +kernel

private def box29424_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram8_run0 0 0 2 4 (-141447397404516) true).map Grid.toRows)
private def box29424_2_gram8_right : Option (Grid 12) := box29424_2_gram8_rightRows.map Grid.ofRows
private theorem box29424_2_gram8_right_eq : splitChild? row29424Orientation.signs box29424_2_gram8_run0 0 0 2 4 (-141447397404516) true = box29424_2_gram8_right := by decide +kernel

private def box29424_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420))).map Grid.toRows)
private def box29424_2_gram9_run0 : Option (Grid 12) := box29424_2_gram9_run0Rows.map Grid.ofRows
private theorem box29424_2_gram9_run0_eq : (box29424_2_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420)) = box29424_2_gram9_run0 := by decide +kernel

private theorem box29424_2_gram9_run : box29424_2_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420) = box29424_2_gram9_run0 :=
  box29424_2_gram9_run0_eq

def box29424_2_gram9 : Tree 12 := .close 10 0x8074876484728762706276426042423121408420
private theorem box29424_2_gram9_checked : box29424_2_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram9_run (by decide +kernel)

private def box29424_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram8_right.bind (run row29424Orientation.signs 14 0x90837082874083407082847283418740814084728740812084727642))).map Grid.toRows)
private def box29424_2_gram10_run0 : Option (Grid 12) := box29424_2_gram10_run0Rows.map Grid.ofRows
private theorem box29424_2_gram10_run0_eq : (box29424_2_gram8_right.bind (run row29424Orientation.signs 14 0x90837082874083407082847283418740814084728740812084727642)) = box29424_2_gram10_run0 := by decide +kernel

private theorem box29424_2_gram10_run : box29424_2_gram8_right.bind (run row29424Orientation.signs 14 0x90837082874083407082847283418740814084728740812084727642) = box29424_2_gram10_run0 :=
  box29424_2_gram10_run0_eq

private def box29424_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram10_run0 0 0 0 8 (135742263295922) false).map Grid.toRows)
private def box29424_2_gram10_left : Option (Grid 12) := box29424_2_gram10_leftRows.map Grid.ofRows
private theorem box29424_2_gram10_left_eq : splitChild? row29424Orientation.signs box29424_2_gram10_run0 0 0 0 8 (135742263295922) false = box29424_2_gram10_left := by decide +kernel

private def box29424_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram10_run0 0 0 0 8 (135742263295922) true).map Grid.toRows)
private def box29424_2_gram10_right : Option (Grid 12) := box29424_2_gram10_rightRows.map Grid.ofRows
private theorem box29424_2_gram10_right_eq : splitChild? row29424Orientation.signs box29424_2_gram10_run0 0 0 0 8 (135742263295922) true = box29424_2_gram10_right := by decide +kernel

private def box29424_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram10_left.bind (run row29424Orientation.signs 32 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a470847087407140a0847082a47084708740a0827082a47184708740a098a186a68461749043a68270828672762194808470874081407140a287904370829480847087408420))).map Grid.toRows)
private def box29424_2_gram11_run0 : Option (Grid 12) := box29424_2_gram11_run0Rows.map Grid.ofRows
private theorem box29424_2_gram11_run0_eq : (box29424_2_gram10_left.bind (run row29424Orientation.signs 32 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a470847087407140a0847082a47084708740a0827082a47184708740a098a186a68461749043a68270828672762194808470874081407140a287904370829480847087408420)) = box29424_2_gram11_run0 := by decide +kernel

private def box29424_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram11_run0.bind (run row29424Orientation.signs 32 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a47084708740))).map Grid.toRows)
private def box29424_2_gram11_run32 : Option (Grid 12) := box29424_2_gram11_run32Rows.map Grid.ofRows
private theorem box29424_2_gram11_run32_eq : (box29424_2_gram11_run0.bind (run row29424Orientation.signs 32 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a47084708740)) = box29424_2_gram11_run32 := by decide +kernel

private def box29424_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram11_run32.bind (run row29424Orientation.signs 26 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a470))).map Grid.toRows)
private def box29424_2_gram11_run64 : Option (Grid 12) := box29424_2_gram11_run64Rows.map Grid.ofRows
private theorem box29424_2_gram11_run64_eq : (box29424_2_gram11_run32.bind (run row29424Orientation.signs 26 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a470)) = box29424_2_gram11_run64 := by decide +kernel

private theorem box29424_2_gram11_run : box29424_2_gram10_left.bind (run row29424Orientation.signs 90 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a470847087407140a0847082a47084708740a0827082a47184708740a098a186a68461749043a68270828672762194808470874081407140a287904370829480847087408420) = box29424_2_gram11_run64 :=
  run_from_eq row29424Orientation.signs 32 58 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a470847087407140a0847082a47084708740a0827082a47184708740a098a186a68461749043a68270828672762194808470874081407140a287904370829480847087408420 box29424_2_gram11_run0_eq (run_from_eq row29424Orientation.signs 32 26 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a47084708740 box29424_2_gram11_run32_eq (box29424_2_gram11_run64_eq))

private def box29424_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram11_run64 0 0 2 4 (-121479588437528) false).map Grid.toRows)
private def box29424_2_gram11_left : Option (Grid 12) := box29424_2_gram11_leftRows.map Grid.ofRows
private theorem box29424_2_gram11_left_eq : splitChild? row29424Orientation.signs box29424_2_gram11_run64 0 0 2 4 (-121479588437528) false = box29424_2_gram11_left := by decide +kernel

private def box29424_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram11_run64 0 0 2 4 (-121479588437528) true).map Grid.toRows)
private def box29424_2_gram11_right : Option (Grid 12) := box29424_2_gram11_rightRows.map Grid.ofRows
private theorem box29424_2_gram11_right_eq : splitChild? row29424Orientation.signs box29424_2_gram11_run64 0 0 2 4 (-121479588437528) true = box29424_2_gram11_right := by decide +kernel

private def box29424_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram11_left.bind (run row29424Orientation.signs 7 0xa8545481a4708540814084205410))).map Grid.toRows)
private def box29424_2_gram12_run0 : Option (Grid 12) := box29424_2_gram12_run0Rows.map Grid.ofRows
private theorem box29424_2_gram12_run0_eq : (box29424_2_gram11_left.bind (run row29424Orientation.signs 7 0xa8545481a4708540814084205410)) = box29424_2_gram12_run0 := by decide +kernel

private theorem box29424_2_gram12_run : box29424_2_gram11_left.bind (run row29424Orientation.signs 7 0xa8545481a4708540814084205410) = box29424_2_gram12_run0 :=
  box29424_2_gram12_run0_eq

def box29424_2_gram12 : Tree 12 := .close 7 0xa8545481a4708540814084205410
private theorem box29424_2_gram12_checked : box29424_2_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram12_run (by decide +kernel)

private def box29424_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram11_right.bind (run row29424Orientation.signs 7 0xa48585a45481a470854081405410))).map Grid.toRows)
private def box29424_2_gram13_run0 : Option (Grid 12) := box29424_2_gram13_run0Rows.map Grid.ofRows
private theorem box29424_2_gram13_run0_eq : (box29424_2_gram11_right.bind (run row29424Orientation.signs 7 0xa48585a45481a470854081405410)) = box29424_2_gram13_run0 := by decide +kernel

private theorem box29424_2_gram13_run : box29424_2_gram11_right.bind (run row29424Orientation.signs 7 0xa48585a45481a470854081405410) = box29424_2_gram13_run0 :=
  box29424_2_gram13_run0_eq

def box29424_2_gram13 : Tree 12 := .close 7 0xa48585a45481a470854081405410
private theorem box29424_2_gram13_checked : box29424_2_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram13_run (by decide +kernel)

def box29424_2_gram11 : Tree 12 := .split 90 0x84a585a450a4a084a054a4708540541085a750a4a084a054a470541050a4a084a0545471a051a47050a4a084a1747082a051a4708470714050a4a084a174a051a470874050a4a084a174a051a47050a4a084a17470825471a051a47084708740714050a4a084a174708254717541a470847087407140a0847082a47084708740a0827082a47184708740a098a186a68461749043a68270828672762194808470874081407140a287904370829480847087408420 2 4 (-121479588437528) box29424_2_gram12 box29424_2_gram13
private theorem box29424_2_gram11_checked : box29424_2_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram11_run box29424_2_gram11_left_eq box29424_2_gram11_right_eq box29424_2_gram12_checked box29424_2_gram13_checked

private def box29424_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram10_right.bind (run row29424Orientation.signs 7 0x61747621327073407140b1657082))).map Grid.toRows)
private def box29424_2_gram14_run0 : Option (Grid 12) := box29424_2_gram14_run0Rows.map Grid.ofRows
private theorem box29424_2_gram14_run0_eq : (box29424_2_gram10_right.bind (run row29424Orientation.signs 7 0x61747621327073407140b1657082)) = box29424_2_gram14_run0 := by decide +kernel

private theorem box29424_2_gram14_run : box29424_2_gram10_right.bind (run row29424Orientation.signs 7 0x61747621327073407140b1657082) = box29424_2_gram14_run0 :=
  box29424_2_gram14_run0_eq

private def box29424_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram14_run0 0 0 2 4 (-121479588437528) false).map Grid.toRows)
private def box29424_2_gram14_left : Option (Grid 12) := box29424_2_gram14_leftRows.map Grid.ofRows
private theorem box29424_2_gram14_left_eq : splitChild? row29424Orientation.signs box29424_2_gram14_run0 0 0 2 4 (-121479588437528) false = box29424_2_gram14_left := by decide +kernel

private def box29424_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram14_run0 0 0 2 4 (-121479588437528) true).map Grid.toRows)
private def box29424_2_gram14_right : Option (Grid 12) := box29424_2_gram14_rightRows.map Grid.ofRows
private theorem box29424_2_gram14_right_eq : splitChild? row29424Orientation.signs box29424_2_gram14_run0 0 0 2 4 (-121479588437528) true = box29424_2_gram14_right := by decide +kernel

private def box29424_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram14_left.bind (run row29424Orientation.signs 32 0x816585a465b3b39265b1b29192815471a470a09885a7a087b3969043b192a0729132968194819281b261754163408140a28760846174217486728472716276426321874032408420))).map Grid.toRows)
private def box29424_2_gram15_run0 : Option (Grid 12) := box29424_2_gram15_run0Rows.map Grid.ofRows
private theorem box29424_2_gram15_run0_eq : (box29424_2_gram14_left.bind (run row29424Orientation.signs 32 0x816585a465b3b39265b1b29192815471a470a09885a7a087b3969043b192a0729132968194819281b261754163408140a28760846174217486728472716276426321874032408420)) = box29424_2_gram15_run0 := by decide +kernel

private def box29424_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram15_run0.bind (run row29424Orientation.signs 4 0x816585a465b3b392))).map Grid.toRows)
private def box29424_2_gram15_run32 : Option (Grid 12) := box29424_2_gram15_run32Rows.map Grid.ofRows
private theorem box29424_2_gram15_run32_eq : (box29424_2_gram15_run0.bind (run row29424Orientation.signs 4 0x816585a465b3b392)) = box29424_2_gram15_run32 := by decide +kernel

private theorem box29424_2_gram15_run : box29424_2_gram14_left.bind (run row29424Orientation.signs 36 0x816585a465b3b39265b1b29192815471a470a09885a7a087b3969043b192a0729132968194819281b261754163408140a28760846174217486728472716276426321874032408420) = box29424_2_gram15_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x816585a465b3b39265b1b29192815471a470a09885a7a087b3969043b192a0729132968194819281b261754163408140a28760846174217486728472716276426321874032408420 box29424_2_gram15_run0_eq (box29424_2_gram15_run32_eq)

def box29424_2_gram15 : Tree 12 := .close 36 0x816585a465b3b39265b1b29192815471a470a09885a7a087b3969043b192a0729132968194819281b261754163408140a28760846174217486728472716276426321874032408420
private theorem box29424_2_gram15_checked : box29424_2_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram15_run (by decide +kernel)

private def box29424_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram14_right.bind (run row29424Orientation.signs 32 0xb192b1529132b291928152818561b26152618120321085a7b16575b365b3b763b392b7628732913265b19281b261b32163212130812032106174b192764291329281b2613240814021408420))).map Grid.toRows)
private def box29424_2_gram16_run0 : Option (Grid 12) := box29424_2_gram16_run0Rows.map Grid.ofRows
private theorem box29424_2_gram16_run0_eq : (box29424_2_gram14_right.bind (run row29424Orientation.signs 32 0xb192b1529132b291928152818561b26152618120321085a7b16575b365b3b763b392b7628732913265b19281b261b32163212130812032106174b192764291329281b2613240814021408420)) = box29424_2_gram16_run0 := by decide +kernel

private def box29424_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram16_run0.bind (run row29424Orientation.signs 6 0xb192b1529132b29192815281))).map Grid.toRows)
private def box29424_2_gram16_run32 : Option (Grid 12) := box29424_2_gram16_run32Rows.map Grid.ofRows
private theorem box29424_2_gram16_run32_eq : (box29424_2_gram16_run0.bind (run row29424Orientation.signs 6 0xb192b1529132b29192815281)) = box29424_2_gram16_run32 := by decide +kernel

private theorem box29424_2_gram16_run : box29424_2_gram14_right.bind (run row29424Orientation.signs 38 0xb192b1529132b291928152818561b26152618120321085a7b16575b365b3b763b392b7628732913265b19281b261b32163212130812032106174b192764291329281b2613240814021408420) = box29424_2_gram16_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xb192b1529132b291928152818561b26152618120321085a7b16575b365b3b763b392b7628732913265b19281b261b32163212130812032106174b192764291329281b2613240814021408420 box29424_2_gram16_run0_eq (box29424_2_gram16_run32_eq)

def box29424_2_gram16 : Tree 12 := .close 38 0xb192b1529132b291928152818561b26152618120321085a7b16575b365b3b763b392b7628732913265b19281b261b32163212130812032106174b192764291329281b2613240814021408420
private theorem box29424_2_gram16_checked : box29424_2_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram16_run (by decide +kernel)

def box29424_2_gram14 : Tree 12 := .split 7 0x61747621327073407140b1657082 2 4 (-121479588437528) box29424_2_gram15 box29424_2_gram16
private theorem box29424_2_gram14_checked : box29424_2_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram14_run box29424_2_gram14_left_eq box29424_2_gram14_right_eq box29424_2_gram15_checked box29424_2_gram16_checked

def box29424_2_gram10 : Tree 12 := .split 14 0x90837082874083407082847283418740814084728740812084727642 0 8 (135742263295922) box29424_2_gram11 box29424_2_gram14
private theorem box29424_2_gram10_checked : box29424_2_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram10_run box29424_2_gram10_left_eq box29424_2_gram10_right_eq box29424_2_gram11_checked box29424_2_gram14_checked

def box29424_2_gram8 : Tree 12 := .split 2 0x87608420 2 4 (-141447397404516) box29424_2_gram9 box29424_2_gram10
private theorem box29424_2_gram8_checked : box29424_2_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram8_run box29424_2_gram8_left_eq box29424_2_gram8_right_eq box29424_2_gram9_checked box29424_2_gram10_checked

private theorem box29424_2_gram17_run : box29424_2_gram7_right.bind (run row29424Orientation.signs 0 0x0) = box29424_2_gram7_right :=
  run_from_zero row29424Orientation.signs 0 box29424_2_gram7_right

private def box29424_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram7_right 0 0 2 4 (-141447397404516) false).map Grid.toRows)
private def box29424_2_gram17_left : Option (Grid 12) := box29424_2_gram17_leftRows.map Grid.ofRows
private theorem box29424_2_gram17_left_eq : splitChild? row29424Orientation.signs box29424_2_gram7_right 0 0 2 4 (-141447397404516) false = box29424_2_gram17_left := by decide +kernel

private def box29424_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram7_right 0 0 2 4 (-141447397404516) true).map Grid.toRows)
private def box29424_2_gram17_right : Option (Grid 12) := box29424_2_gram17_rightRows.map Grid.ofRows
private theorem box29424_2_gram17_right_eq : splitChild? row29424Orientation.signs box29424_2_gram7_right 0 0 2 4 (-141447397404516) true = box29424_2_gram17_right := by decide +kernel

private def box29424_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b1656174217497828672847283727162706287427642913265819281526142317621734081407140813083203210217487648472837287627062764260424231324021408420))).map Grid.toRows)
private def box29424_2_gram18_run0 : Option (Grid 12) := box29424_2_gram18_run0Rows.map Grid.ofRows
private theorem box29424_2_gram18_run0_eq : (box29424_2_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b1656174217497828672847283727162706287427642913265819281526142317621734081407140813083203210217487648472837287627062764260424231324021408420)) = box29424_2_gram18_run0 := by decide +kernel

private def box29424_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram18_run0.bind (run row29424Orientation.signs 32 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b16561742174))).map Grid.toRows)
private def box29424_2_gram18_run32 : Option (Grid 12) := box29424_2_gram18_run32Rows.map Grid.ofRows
private theorem box29424_2_gram18_run32_eq : (box29424_2_gram18_run0.bind (run row29424Orientation.signs 32 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b16561742174)) = box29424_2_gram18_run32 := by decide +kernel

private def box29424_2_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram18_run32.bind (run row29424Orientation.signs 10 0x21b55284217452a3a273a392a3828472b162b291))).map Grid.toRows)
private def box29424_2_gram18_run64 : Option (Grid 12) := box29424_2_gram18_run64Rows.map Grid.ofRows
private theorem box29424_2_gram18_run64_eq : (box29424_2_gram18_run32.bind (run row29424Orientation.signs 10 0x21b55284217452a3a273a392a3828472b162b291)) = box29424_2_gram18_run64 := by decide +kernel

private theorem box29424_2_gram18_run : box29424_2_gram17_left.bind (run row29424Orientation.signs 74 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b1656174217497828672847283727162706287427642913265819281526142317621734081407140813083203210217487648472837287627062764260424231324021408420) = box29424_2_gram18_run64 :=
  run_from_eq row29424Orientation.signs 32 42 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b1656174217497828672847283727162706287427642913265819281526142317621734081407140813083203210217487648472837287627062764260424231324021408420 box29424_2_gram18_run0_eq (run_from_eq row29424Orientation.signs 32 10 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b16561742174 box29424_2_gram18_run32_eq (box29424_2_gram18_run64_eq))

def box29424_2_gram18 : Tree 12 := .close 74 0x21b55284217452a3a273a392a3828472b162b291a398a298a297a287b1656184a982978297329132928173408140706287427642804260429132658192815471b26175414231814071403210a287b1656174217497828672847283727162706287427642913265819281526142317621734081407140813083203210217487648472837287627062764260424231324021408420
private theorem box29424_2_gram18_checked : box29424_2_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram18_run (by decide +kernel)

private def box29424_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram17_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_2_gram19_run0 : Option (Grid 12) := box29424_2_gram19_run0Rows.map Grid.ofRows
private theorem box29424_2_gram19_run0_eq : (box29424_2_gram17_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_2_gram19_run0 := by decide +kernel

private theorem box29424_2_gram19_run : box29424_2_gram17_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_2_gram19_run0 :=
  box29424_2_gram19_run0_eq

private def box29424_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram19_run0 0 0 0 8 (181844881671515) false).map Grid.toRows)
private def box29424_2_gram19_left : Option (Grid 12) := box29424_2_gram19_leftRows.map Grid.ofRows
private theorem box29424_2_gram19_left_eq : splitChild? row29424Orientation.signs box29424_2_gram19_run0 0 0 0 8 (181844881671515) false = box29424_2_gram19_left := by decide +kernel

private def box29424_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram19_run0 0 0 0 8 (181844881671515) true).map Grid.toRows)
private def box29424_2_gram19_right : Option (Grid 12) := box29424_2_gram19_rightRows.map Grid.ofRows
private theorem box29424_2_gram19_right_eq : splitChild? row29424Orientation.signs box29424_2_gram19_run0 0 0 0 8 (181844881671515) true = box29424_2_gram19_right := by decide +kernel

private def box29424_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram19_left.bind (run row29424Orientation.signs 31 0x7140617421747082847287408430837073407082834181407140873070828472874073408130708284728341874081407082847287408472876081308420))).map Grid.toRows)
private def box29424_2_gram20_run0 : Option (Grid 12) := box29424_2_gram20_run0Rows.map Grid.ofRows
private theorem box29424_2_gram20_run0_eq : (box29424_2_gram19_left.bind (run row29424Orientation.signs 31 0x7140617421747082847287408430837073407082834181407140873070828472874073408130708284728341874081407082847287408472876081308420)) = box29424_2_gram20_run0 := by decide +kernel

private theorem box29424_2_gram20_run : box29424_2_gram19_left.bind (run row29424Orientation.signs 31 0x7140617421747082847287408430837073407082834181407140873070828472874073408130708284728341874081407082847287408472876081308420) = box29424_2_gram20_run0 :=
  box29424_2_gram20_run0_eq

private def box29424_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram20_run0 0 0 2 4 (-121479588437528) false).map Grid.toRows)
private def box29424_2_gram20_left : Option (Grid 12) := box29424_2_gram20_leftRows.map Grid.ofRows
private theorem box29424_2_gram20_left_eq : splitChild? row29424Orientation.signs box29424_2_gram20_run0 0 0 2 4 (-121479588437528) false = box29424_2_gram20_left := by decide +kernel

private def box29424_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram20_run0 0 0 2 4 (-121479588437528) true).map Grid.toRows)
private def box29424_2_gram20_right : Option (Grid 12) := box29424_2_gram20_rightRows.map Grid.ofRows
private theorem box29424_2_gram20_right_eq : splitChild? row29424Orientation.signs box29424_2_gram20_run0 0 0 2 4 (-121479588437528) true = box29424_2_gram20_right := by decide +kernel

private def box29424_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram20_left.bind (run row29424Orientation.signs 32 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062913265b1b2919281b321617421746074b192706291329281b2613270734081407140b16565846174217460748472716270627642604291329281324081408420))).map Grid.toRows)
private def box29424_2_gram21_run0 : Option (Grid 12) := box29424_2_gram21_run0Rows.map Grid.ofRows
private theorem box29424_2_gram21_run0_eq : (box29424_2_gram20_left.bind (run row29424Orientation.signs 32 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062913265b1b2919281b321617421746074b192706291329281b2613270734081407140b16565846174217460748472716270627642604291329281324081408420)) = box29424_2_gram21_run0 := by decide +kernel

private def box29424_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram21_run0.bind (run row29424Orientation.signs 30 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062))).map Grid.toRows)
private def box29424_2_gram21_run32 : Option (Grid 12) := box29424_2_gram21_run32Rows.map Grid.ofRows
private theorem box29424_2_gram21_run32_eq : (box29424_2_gram21_run0.bind (run row29424Orientation.signs 30 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062)) = box29424_2_gram21_run32 := by decide +kernel

private theorem box29424_2_gram21_run : box29424_2_gram20_left.bind (run row29424Orientation.signs 62 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062913265b1b2919281b321617421746074b192706291329281b2613270734081407140b16565846174217460748472716270627642604291329281324081408420) = box29424_2_gram21_run32 :=
  run_from_eq row29424Orientation.signs 32 30 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062913265b1b2919281b321617421746074b192706291329281b2613270734081407140b16565846174217460748472716270627642604291329281324081408420 box29424_2_gram21_run0_eq (box29424_2_gram21_run32_eq)

def box29424_2_gram21 : Tree 12 := .close 62 0x75a885a787a585617561862185a76174217475b365b3b39265b1b2919281b761b261b7517541632132708740734063407140b1656074b192b7627062913265b1b2919281b321617421746074b192706291329281b2613270734081407140b16565846174217460748472716270627642604291329281324081408420
private theorem box29424_2_gram21_checked : box29424_2_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram21_run (by decide +kernel)

private def box29424_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram20_right.bind (run row29424Orientation.signs 32 0xa672a261a651a670a198a098a287876465b3b392a972a6729732873291329281b2618621b32163217340324081303210b1656584a28461749782706276426042913292813241602187408340814021408420))).map Grid.toRows)
private def box29424_2_gram22_run0 : Option (Grid 12) := box29424_2_gram22_run0Rows.map Grid.ofRows
private theorem box29424_2_gram22_run0_eq : (box29424_2_gram20_right.bind (run row29424Orientation.signs 32 0xa672a261a651a670a198a098a287876465b3b392a972a6729732873291329281b2618621b32163217340324081303210b1656584a28461749782706276426042913292813241602187408340814021408420)) = box29424_2_gram22_run0 := by decide +kernel

private def box29424_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram22_run0.bind (run row29424Orientation.signs 9 0xa672a261a651a670a198a098a287876465b3))).map Grid.toRows)
private def box29424_2_gram22_run32 : Option (Grid 12) := box29424_2_gram22_run32Rows.map Grid.ofRows
private theorem box29424_2_gram22_run32_eq : (box29424_2_gram22_run0.bind (run row29424Orientation.signs 9 0xa672a261a651a670a198a098a287876465b3)) = box29424_2_gram22_run32 := by decide +kernel

private theorem box29424_2_gram22_run : box29424_2_gram20_right.bind (run row29424Orientation.signs 41 0xa672a261a651a670a198a098a287876465b3b392a972a6729732873291329281b2618621b32163217340324081303210b1656584a28461749782706276426042913292813241602187408340814021408420) = box29424_2_gram22_run32 :=
  run_from_eq row29424Orientation.signs 32 9 0xa672a261a651a670a198a098a287876465b3b392a972a6729732873291329281b2618621b32163217340324081303210b1656584a28461749782706276426042913292813241602187408340814021408420 box29424_2_gram22_run0_eq (box29424_2_gram22_run32_eq)

def box29424_2_gram22 : Tree 12 := .close 41 0xa672a261a651a670a198a098a287876465b3b392a972a6729732873291329281b2618621b32163217340324081303210b1656584a28461749782706276426042913292813241602187408340814021408420
private theorem box29424_2_gram22_checked : box29424_2_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram22_run (by decide +kernel)

def box29424_2_gram20 : Tree 12 := .split 31 0x7140617421747082847287408430837073407082834181407140873070828472874073408130708284728341874081407082847287408472876081308420 2 4 (-121479588437528) box29424_2_gram21 box29424_2_gram22
private theorem box29424_2_gram20_checked : box29424_2_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram20_run box29424_2_gram20_left_eq box29424_2_gram20_right_eq box29424_2_gram21_checked box29424_2_gram22_checked

private def box29424_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320))).map Grid.toRows)
private def box29424_2_gram23_run0 : Option (Grid 12) := box29424_2_gram23_run0Rows.map Grid.ofRows
private theorem box29424_2_gram23_run0_eq : (box29424_2_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320)) = box29424_2_gram23_run0 := by decide +kernel

private theorem box29424_2_gram23_run : box29424_2_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320) = box29424_2_gram23_run0 :=
  box29424_2_gram23_run0_eq

private def box29424_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram23_run0 0 0 2 4 (-121479588437528) false).map Grid.toRows)
private def box29424_2_gram23_left : Option (Grid 12) := box29424_2_gram23_leftRows.map Grid.ofRows
private theorem box29424_2_gram23_left_eq : splitChild? row29424Orientation.signs box29424_2_gram23_run0 0 0 2 4 (-121479588437528) false = box29424_2_gram23_left := by decide +kernel

private def box29424_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram23_run0 0 0 2 4 (-121479588437528) true).map Grid.toRows)
private def box29424_2_gram23_right : Option (Grid 12) := box29424_2_gram23_rightRows.map Grid.ofRows
private theorem box29424_2_gram23_right_eq : splitChild? row29424Orientation.signs box29424_2_gram23_run0 0 0 2 4 (-121479588437528) true = box29424_2_gram23_right := by decide +kernel

private def box29424_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram23_left.bind (run row29424Orientation.signs 17 0x70628472876183419421814081306174217460748472837271627642874032408420))).map Grid.toRows)
private def box29424_2_gram24_run0 : Option (Grid 12) := box29424_2_gram24_run0Rows.map Grid.ofRows
private theorem box29424_2_gram24_run0_eq : (box29424_2_gram23_left.bind (run row29424Orientation.signs 17 0x70628472876183419421814081306174217460748472837271627642874032408420)) = box29424_2_gram24_run0 := by decide +kernel

private theorem box29424_2_gram24_run : box29424_2_gram23_left.bind (run row29424Orientation.signs 17 0x70628472876183419421814081306174217460748472837271627642874032408420) = box29424_2_gram24_run0 :=
  box29424_2_gram24_run0_eq

private def box29424_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram24_run0 0 0 0 8 (193370536265413) false).map Grid.toRows)
private def box29424_2_gram24_left : Option (Grid 12) := box29424_2_gram24_leftRows.map Grid.ofRows
private theorem box29424_2_gram24_left_eq : splitChild? row29424Orientation.signs box29424_2_gram24_run0 0 0 0 8 (193370536265413) false = box29424_2_gram24_left := by decide +kernel

private def box29424_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram24_run0 0 0 0 8 (193370536265413) true).map Grid.toRows)
private def box29424_2_gram24_right : Option (Grid 12) := box29424_2_gram24_rightRows.map Grid.ofRows
private theorem box29424_2_gram24_right_eq : splitChild? row29424Orientation.signs box29424_2_gram24_run0 0 0 0 8 (193370536265413) true = box29424_2_gram24_right := by decide +kernel

private def box29424_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram24_left.bind (run row29424Orientation.signs 32 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b1658392b192913265b1b2919281b261862163218130b196b16561742174839291329681658192817541734186216340714060747082913292813280834081408130))).map Grid.toRows)
private def box29424_2_gram25_run0 : Option (Grid 12) := box29424_2_gram25_run0Rows.map Grid.ofRows
private theorem box29424_2_gram25_run0_eq : (box29424_2_gram24_left.bind (run row29424Orientation.signs 32 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b1658392b192913265b1b2919281b261862163218130b196b16561742174839291329681658192817541734186216340714060747082913292813280834081408130)) = box29424_2_gram25_run0 := by decide +kernel

private def box29424_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram25_run0.bind (run row29424Orientation.signs 32 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b165))).map Grid.toRows)
private def box29424_2_gram25_run32 : Option (Grid 12) := box29424_2_gram25_run32Rows.map Grid.ofRows
private theorem box29424_2_gram25_run32_eq : (box29424_2_gram25_run0.bind (run row29424Orientation.signs 32 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b165)) = box29424_2_gram25_run32 := by decide +kernel

private def box29424_2_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram25_run32.bind (run row29424Orientation.signs 23 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561))).map Grid.toRows)
private def box29424_2_gram25_run64 : Option (Grid 12) := box29424_2_gram25_run64Rows.map Grid.ofRows
private theorem box29424_2_gram25_run64_eq : (box29424_2_gram25_run32.bind (run row29424Orientation.signs 23 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561)) = box29424_2_gram25_run64 := by decide +kernel

private theorem box29424_2_gram25_run : box29424_2_gram24_left.bind (run row29424Orientation.signs 87 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b1658392b192913265b1b2919281b261862163218130b196b16561742174839291329681658192817541734186216340714060747082913292813280834081408130) = box29424_2_gram25_run64 :=
  run_from_eq row29424Orientation.signs 32 55 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b1658392b192913265b1b2919281b261862163218130b196b16561742174839291329681658192817541734186216340714060747082913292813280834081408130 box29424_2_gram25_run0_eq (run_from_eq row29424Orientation.signs 32 23 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b165 box29424_2_gram25_run32_eq (box29424_2_gram25_run64_eq))

def box29424_2_gram25 : Tree 12 := .close 87 0xb175b753b392b192b762b29192817561b261765165b875a885a787a5b165b19265b1b891b291b861876185617561b261813085a7b16575b365b3b3928392b192b7627532913265b1b2919281b2615261b75186218130b1658392b192913265b1b29192818761b2618130b396b1658392b192913265b1b2919281b261862163218130b196b16561742174839291329681658192817541734186216340714060747082913292813280834081408130
private theorem box29424_2_gram25_checked : box29424_2_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram25_run (by decide +kernel)

private def box29424_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram24_right.bind (run row29424Orientation.signs 26 0x94308130b16590438392b1929082913265b1b29194819281b1929132b2919281b2613298b1659132658192818340814084308130))).map Grid.toRows)
private def box29424_2_gram26_run0 : Option (Grid 12) := box29424_2_gram26_run0Rows.map Grid.ofRows
private theorem box29424_2_gram26_run0_eq : (box29424_2_gram24_right.bind (run row29424Orientation.signs 26 0x94308130b16590438392b1929082913265b1b29194819281b1929132b2919281b2613298b1659132658192818340814084308130)) = box29424_2_gram26_run0 := by decide +kernel

private theorem box29424_2_gram26_run : box29424_2_gram24_right.bind (run row29424Orientation.signs 26 0x94308130b16590438392b1929082913265b1b29194819281b1929132b2919281b2613298b1659132658192818340814084308130) = box29424_2_gram26_run0 :=
  box29424_2_gram26_run0_eq

private def box29424_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram26_run0 0 0 2 4 (-131463492921022) false).map Grid.toRows)
private def box29424_2_gram26_left : Option (Grid 12) := box29424_2_gram26_leftRows.map Grid.ofRows
private theorem box29424_2_gram26_left_eq : splitChild? row29424Orientation.signs box29424_2_gram26_run0 0 0 2 4 (-131463492921022) false = box29424_2_gram26_left := by decide +kernel

private def box29424_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_2_gram26_run0 0 0 2 4 (-131463492921022) true).map Grid.toRows)
private def box29424_2_gram26_right : Option (Grid 12) := box29424_2_gram26_rightRows.map Grid.ofRows
private theorem box29424_2_gram26_right_eq : splitChild? row29424Orientation.signs box29424_2_gram26_run0 0 0 2 4 (-131463492921022) true = box29424_2_gram26_right := by decide +kernel

private def box29424_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram26_left.bind (run row29424Orientation.signs 32 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392b19286728742913265b1b2919281b2617541b321834073408140714084308130b165617421748392b19284727162706276426042913265b1b2919281b2613240))).map Grid.toRows)
private def box29424_2_gram27_run0 : Option (Grid 12) := box29424_2_gram27_run0Rows.map Grid.ofRows
private theorem box29424_2_gram27_run0_eq : (box29424_2_gram26_left.bind (run row29424Orientation.signs 32 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392b19286728742913265b1b2919281b2617541b321834073408140714084308130b165617421748392b19284727162706276426042913265b1b2919281b2613240)) = box29424_2_gram27_run0 := by decide +kernel

private def box29424_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram27_run0.bind (run row29424Orientation.signs 27 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392))).map Grid.toRows)
private def box29424_2_gram27_run32 : Option (Grid 12) := box29424_2_gram27_run32Rows.map Grid.ofRows
private theorem box29424_2_gram27_run32_eq : (box29424_2_gram27_run0.bind (run row29424Orientation.signs 27 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392)) = box29424_2_gram27_run32 := by decide +kernel

private theorem box29424_2_gram27_run : box29424_2_gram26_left.bind (run row29424Orientation.signs 59 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392b19286728742913265b1b2919281b2617541b321834073408140714084308130b165617421748392b19284727162706276426042913265b1b2919281b2613240) = box29424_2_gram27_run32 :=
  run_from_eq row29424Orientation.signs 32 27 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392b19286728742913265b1b2919281b2617541b321834073408140714084308130b165617421748392b19284727162706276426042913265b1b2919281b2613240 box29424_2_gram27_run0_eq (box29424_2_gram27_run32_eq)

def box29424_2_gram27 : Tree 12 := .close 59 0x7541714054b875a885a7b48675b3b39270828672b762874285b1b891b2919281b861b261b7518140843081303298b165617421748392b19286728742913265b1b2919281b2617541b321834073408140714084308130b165617421748392b19284727162706276426042913265b1b2919281b2613240
private theorem box29424_2_gram27_checked : box29424_2_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_2_gram27_run (by decide +kernel)

private def box29424_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram26_right.bind (run row29424Orientation.signs 16 0x9320329890848493839280929082904290329281324194808340814021408420))).map Grid.toRows)
private def box29424_2_gram28_run0 : Option (Grid 12) := box29424_2_gram28_run0Rows.map Grid.ofRows
private theorem box29424_2_gram28_run0_eq : (box29424_2_gram26_right.bind (run row29424Orientation.signs 16 0x9320329890848493839280929082904290329281324194808340814021408420)) = box29424_2_gram28_run0 := by decide +kernel

private theorem box29424_2_gram28_run : box29424_2_gram26_right.bind (run row29424Orientation.signs 16 0x9320329890848493839280929082904290329281324194808340814021408420) = box29424_2_gram28_run0 :=
  box29424_2_gram28_run0_eq

def box29424_2_gram28 : Tree 12 := .close 16 0x9320329890848493839280929082904290329281324194808340814021408420
private theorem box29424_2_gram28_checked : box29424_2_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram28_run (by decide +kernel)

def box29424_2_gram26 : Tree 12 := .split 26 0x94308130b16590438392b1929082913265b1b29194819281b1929132b2919281b2613298b1659132658192818340814084308130 2 4 (-131463492921022) box29424_2_gram27 box29424_2_gram28
private theorem box29424_2_gram26_checked : box29424_2_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram26_run box29424_2_gram26_left_eq box29424_2_gram26_right_eq box29424_2_gram27_checked box29424_2_gram28_checked

def box29424_2_gram24 : Tree 12 := .split 17 0x70628472876183419421814081306174217460748472837271627642874032408420 0 8 (193370536265413) box29424_2_gram25 box29424_2_gram26
private theorem box29424_2_gram24_checked : box29424_2_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram24_run box29424_2_gram24_left_eq box29424_2_gram24_right_eq box29424_2_gram25_checked box29424_2_gram26_checked

private def box29424_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram23_right.bind (run row29424Orientation.signs 21 0x908290428032928192403240943081309420904390829132903294819281324184318321814021408420))).map Grid.toRows)
private def box29424_2_gram29_run0 : Option (Grid 12) := box29424_2_gram29_run0Rows.map Grid.ofRows
private theorem box29424_2_gram29_run0_eq : (box29424_2_gram23_right.bind (run row29424Orientation.signs 21 0x908290428032928192403240943081309420904390829132903294819281324184318321814021408420)) = box29424_2_gram29_run0 := by decide +kernel

private theorem box29424_2_gram29_run : box29424_2_gram23_right.bind (run row29424Orientation.signs 21 0x908290428032928192403240943081309420904390829132903294819281324184318321814021408420) = box29424_2_gram29_run0 :=
  box29424_2_gram29_run0_eq

def box29424_2_gram29 : Tree 12 := .close 21 0x908290428032928192403240943081309420904390829132903294819281324184318321814021408420
private theorem box29424_2_gram29_checked : box29424_2_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram29_run (by decide +kernel)

def box29424_2_gram23 : Tree 12 := .split 4 0x8472873081308320 2 4 (-121479588437528) box29424_2_gram24 box29424_2_gram29
private theorem box29424_2_gram23_checked : box29424_2_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram23_run box29424_2_gram23_left_eq box29424_2_gram23_right_eq box29424_2_gram24_checked box29424_2_gram29_checked

def box29424_2_gram19 : Tree 12 := .split 1 0x7642 0 8 (181844881671515) box29424_2_gram20 box29424_2_gram23
private theorem box29424_2_gram19_checked : box29424_2_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram19_run box29424_2_gram19_left_eq box29424_2_gram19_right_eq box29424_2_gram20_checked box29424_2_gram23_checked

def box29424_2_gram17 : Tree 12 := .split 0 0x0 2 4 (-141447397404516) box29424_2_gram18 box29424_2_gram19
private theorem box29424_2_gram17_checked : box29424_2_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram17_run box29424_2_gram17_left_eq box29424_2_gram17_right_eq box29424_2_gram18_checked box29424_2_gram19_checked

def box29424_2_gram7 : Tree 12 := .split 3 0x602121743240 0 8 (158793572483719) box29424_2_gram8 box29424_2_gram17
private theorem box29424_2_gram7_checked : box29424_2_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box29424_2_gram7_run box29424_2_gram7_left_eq box29424_2_gram7_right_eq box29424_2_gram8_checked box29424_2_gram17_checked

private def box29424_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_2_gram6_right.bind (run row29424Orientation.signs 21 0x321032402140423032103241213032103241214021707062602121707140607470626031617460747642))).map Grid.toRows)
private def box29424_2_gram30_run0 : Option (Grid 12) := box29424_2_gram30_run0Rows.map Grid.ofRows
private theorem box29424_2_gram30_run0_eq : (box29424_2_gram6_right.bind (run row29424Orientation.signs 21 0x321032402140423032103241213032103241214021707062602121707140607470626031617460747642)) = box29424_2_gram30_run0 := by decide +kernel

private theorem box29424_2_gram30_run : box29424_2_gram6_right.bind (run row29424Orientation.signs 21 0x321032402140423032103241213032103241214021707062602121707140607470626031617460747642) = box29424_2_gram30_run0 :=
  box29424_2_gram30_run0_eq

def box29424_2_gram30 : Tree 12 := .close 21 0x321032402140423032103241213032103241214021707062602121707140607470626031617460747642
private theorem box29424_2_gram30_checked : box29424_2_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_2_gram30_run (by decide +kernel)

def box29424_2_gram6 : Tree 12 := .split 0 0x0 2 4 (-101511779470539) box29424_2_gram7 box29424_2_gram30
theorem box29424_2_gram6_checked : box29424_2_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_2_gram6_run box29424_2_gram6_left_eq box29424_2_gram6_right_eq box29424_2_gram7_checked box29424_2_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
