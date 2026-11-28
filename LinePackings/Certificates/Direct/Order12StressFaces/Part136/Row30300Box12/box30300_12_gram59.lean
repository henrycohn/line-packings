module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.Bounds

/-! # Gram checks for row 30300 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_12_gram59_run : box30300_12_gram58_left.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram58_left :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram58_left

private def box30300_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram58_left 0 0 4 5 (102556405816504) false).map Grid.toRows)
private def box30300_12_gram59_left : Option (Grid 12) := box30300_12_gram59_leftRows.map Grid.ofRows
private theorem box30300_12_gram59_left_eq : splitChild? row30300Orientation.signs box30300_12_gram58_left 0 0 4 5 (102556405816504) false = box30300_12_gram59_left := by decide +kernel

private def box30300_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram58_left 0 0 4 5 (102556405816504) true).map Grid.toRows)
private def box30300_12_gram59_right : Option (Grid 12) := box30300_12_gram59_rightRows.map Grid.ofRows
private theorem box30300_12_gram59_right_eq : splitChild? row30300Orientation.signs box30300_12_gram58_left 0 0 4 5 (102556405816504) true = box30300_12_gram59_right := by decide +kernel

private def box30300_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram59_left.bind (run row30300Orientation.signs 4 0x9651219491546154))).map Grid.toRows)
private def box30300_12_gram60_run0 : Option (Grid 12) := box30300_12_gram60_run0Rows.map Grid.ofRows
private theorem box30300_12_gram60_run0_eq : (box30300_12_gram59_left.bind (run row30300Orientation.signs 4 0x9651219491546154)) = box30300_12_gram60_run0 := by decide +kernel

private theorem box30300_12_gram60_run : box30300_12_gram59_left.bind (run row30300Orientation.signs 4 0x9651219491546154) = box30300_12_gram60_run0 :=
  box30300_12_gram60_run0_eq

private def box30300_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram60_run0 0 0 5 6 (76691952324065) false).map Grid.toRows)
private def box30300_12_gram60_left : Option (Grid 12) := box30300_12_gram60_leftRows.map Grid.ofRows
private theorem box30300_12_gram60_left_eq : splitChild? row30300Orientation.signs box30300_12_gram60_run0 0 0 5 6 (76691952324065) false = box30300_12_gram60_left := by decide +kernel

private def box30300_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram60_run0 0 0 5 6 (76691952324065) true).map Grid.toRows)
private def box30300_12_gram60_right : Option (Grid 12) := box30300_12_gram60_rightRows.map Grid.ofRows
private theorem box30300_12_gram60_right_eq : splitChild? row30300Orientation.signs box30300_12_gram60_run0 0 0 5 6 (76691952324065) true = box30300_12_gram60_right := by decide +kernel

private def box30300_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram60_left.bind (run row30300Orientation.signs 17 0x4365536132103165a96153a8a36131209386a68574654265b1652165619485649654))).map Grid.toRows)
private def box30300_12_gram61_run0 : Option (Grid 12) := box30300_12_gram61_run0Rows.map Grid.ofRows
private theorem box30300_12_gram61_run0_eq : (box30300_12_gram60_left.bind (run row30300Orientation.signs 17 0x4365536132103165a96153a8a36131209386a68574654265b1652165619485649654)) = box30300_12_gram61_run0 := by decide +kernel

private theorem box30300_12_gram61_run : box30300_12_gram60_left.bind (run row30300Orientation.signs 17 0x4365536132103165a96153a8a36131209386a68574654265b1652165619485649654) = box30300_12_gram61_run0 :=
  box30300_12_gram61_run0_eq

private def box30300_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram61_run0 0 0 4 5 (97130102649929) false).map Grid.toRows)
private def box30300_12_gram61_left : Option (Grid 12) := box30300_12_gram61_leftRows.map Grid.ofRows
private theorem box30300_12_gram61_left_eq : splitChild? row30300Orientation.signs box30300_12_gram61_run0 0 0 4 5 (97130102649929) false = box30300_12_gram61_left := by decide +kernel

private def box30300_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram61_run0 0 0 4 5 (97130102649929) true).map Grid.toRows)
private def box30300_12_gram61_right : Option (Grid 12) := box30300_12_gram61_rightRows.map Grid.ofRows
private theorem box30300_12_gram61_right_eq : splitChild? row30300Orientation.signs box30300_12_gram61_run0 0 0 4 5 (97130102649929) true = box30300_12_gram61_right := by decide +kernel

private def box30300_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram61_left.bind (run row30300Orientation.signs 16 0xa3b7ba61b361a3613120b196a195a985a6852165619498648564a95496549154))).map Grid.toRows)
private def box30300_12_gram62_run0 : Option (Grid 12) := box30300_12_gram62_run0Rows.map Grid.ofRows
private theorem box30300_12_gram62_run0_eq : (box30300_12_gram61_left.bind (run row30300Orientation.signs 16 0xa3b7ba61b361a3613120b196a195a985a6852165619498648564a95496549154)) = box30300_12_gram62_run0 := by decide +kernel

private theorem box30300_12_gram62_run : box30300_12_gram61_left.bind (run row30300Orientation.signs 16 0xa3b7ba61b361a3613120b196a195a985a6852165619498648564a95496549154) = box30300_12_gram62_run0 :=
  box30300_12_gram62_run0_eq

def box30300_12_gram62 : Tree 12 := .close 16 0xa3b7ba61b361a3613120b196a195a985a6852165619498648564a95496549154
private theorem box30300_12_gram62_checked : box30300_12_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram62_run (by decide +kernel)

private def box30300_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram61_right.bind (run row30300Orientation.signs 32 0x312031b8329893b7b3a7b385b194925481549732ba61a3619361536131203210b598b896b496b196a195a985a68593856385b4658265426581653165216572a4619498648564a954a6549654a254925491547432))).map Grid.toRows)
private def box30300_12_gram63_run0 : Option (Grid 12) := box30300_12_gram63_run0Rows.map Grid.ofRows
private theorem box30300_12_gram63_run0_eq : (box30300_12_gram61_right.bind (run row30300Orientation.signs 32 0x312031b8329893b7b3a7b385b194925481549732ba61a3619361536131203210b598b896b496b196a195a985a68593856385b4658265426581653165216572a4619498648564a954a6549654a254925491547432)) = box30300_12_gram63_run0 := by decide +kernel

private def box30300_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram63_run0.bind (run row30300Orientation.signs 10 0x312031b8329893b7b3a7b385b194925481549732))).map Grid.toRows)
private def box30300_12_gram63_run32 : Option (Grid 12) := box30300_12_gram63_run32Rows.map Grid.ofRows
private theorem box30300_12_gram63_run32_eq : (box30300_12_gram63_run0.bind (run row30300Orientation.signs 10 0x312031b8329893b7b3a7b385b194925481549732)) = box30300_12_gram63_run32 := by decide +kernel

private theorem box30300_12_gram63_run : box30300_12_gram61_right.bind (run row30300Orientation.signs 42 0x312031b8329893b7b3a7b385b194925481549732ba61a3619361536131203210b598b896b496b196a195a985a68593856385b4658265426581653165216572a4619498648564a954a6549654a254925491547432) = box30300_12_gram63_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x312031b8329893b7b3a7b385b194925481549732ba61a3619361536131203210b598b896b496b196a195a985a68593856385b4658265426581653165216572a4619498648564a954a6549654a254925491547432 box30300_12_gram63_run0_eq (box30300_12_gram63_run32_eq)

def box30300_12_gram63 : Tree 12 := .close 42 0x312031b8329893b7b3a7b385b194925481549732ba61a3619361536131203210b598b896b496b196a195a985a68593856385b4658265426581653165216572a4619498648564a954a6549654a254925491547432
private theorem box30300_12_gram63_checked : box30300_12_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram63_run (by decide +kernel)

def box30300_12_gram61 : Tree 12 := .split 17 0x4365536132103165a96153a8a36131209386a68574654265b1652165619485649654 4 5 (97130102649929) box30300_12_gram62 box30300_12_gram63
private theorem box30300_12_gram61_checked : box30300_12_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram61_run box30300_12_gram61_left_eq box30300_12_gram61_right_eq box30300_12_gram62_checked box30300_12_gram63_checked

private def box30300_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram60_right.bind (run row30300Orientation.signs 20 0xa365536153a8a9425398a2659254a3619361312093b8a6854265b1652165619498648564a6549654))).map Grid.toRows)
private def box30300_12_gram64_run0 : Option (Grid 12) := box30300_12_gram64_run0Rows.map Grid.ofRows
private theorem box30300_12_gram64_run0_eq : (box30300_12_gram60_right.bind (run row30300Orientation.signs 20 0xa365536153a8a9425398a2659254a3619361312093b8a6854265b1652165619498648564a6549654)) = box30300_12_gram64_run0 := by decide +kernel

private theorem box30300_12_gram64_run : box30300_12_gram60_right.bind (run row30300Orientation.signs 20 0xa365536153a8a9425398a2659254a3619361312093b8a6854265b1652165619498648564a6549654) = box30300_12_gram64_run0 :=
  box30300_12_gram64_run0_eq

private def box30300_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram64_run0 0 0 4 5 (97130102649929) false).map Grid.toRows)
private def box30300_12_gram64_left : Option (Grid 12) := box30300_12_gram64_leftRows.map Grid.ofRows
private theorem box30300_12_gram64_left_eq : splitChild? row30300Orientation.signs box30300_12_gram64_run0 0 0 4 5 (97130102649929) false = box30300_12_gram64_left := by decide +kernel

private def box30300_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram64_run0 0 0 4 5 (97130102649929) true).map Grid.toRows)
private def box30300_12_gram64_right : Option (Grid 12) := box30300_12_gram64_rightRows.map Grid.ofRows
private theorem box30300_12_gram64_right_eq : splitChild? row30300Orientation.signs box30300_12_gram64_run0 0 0 4 5 (97130102649929) true = box30300_12_gram64_right := by decide +kernel

private def box30300_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram64_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5b385a36575b35362b361321063a8b3a7316592548154ba61a361312053a8b59831a6b1968196a195a985a68582652165619498648564a95496549154))).map Grid.toRows)
private def box30300_12_gram65_run0 : Option (Grid 12) := box30300_12_gram65_run0Rows.map Grid.ofRows
private theorem box30300_12_gram65_run0_eq : (box30300_12_gram64_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797a5b385a36575b35362b361321063a8b3a7316592548154ba61a361312053a8b59831a6b1968196a195a985a68582652165619498648564a95496549154)) = box30300_12_gram65_run0 := by decide +kernel

private def box30300_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram65_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7))).map Grid.toRows)
private def box30300_12_gram65_run32 : Option (Grid 12) := box30300_12_gram65_run32Rows.map Grid.ofRows
private theorem box30300_12_gram65_run32_eq : (box30300_12_gram65_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7)) = box30300_12_gram65_run32 := by decide +kernel

private theorem box30300_12_gram65_run : box30300_12_gram64_left.bind (run row30300Orientation.signs 36 0x32103298319893b7b3a797a5b385a36575b35362b361321063a8b3a7316592548154ba61a361312053a8b59831a6b1968196a195a985a68582652165619498648564a95496549154) = box30300_12_gram65_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x32103298319893b7b3a797a5b385a36575b35362b361321063a8b3a7316592548154ba61a361312053a8b59831a6b1968196a195a985a68582652165619498648564a95496549154 box30300_12_gram65_run0_eq (box30300_12_gram65_run32_eq)

def box30300_12_gram65 : Tree 12 := .close 36 0x32103298319893b7b3a797a5b385a36575b35362b361321063a8b3a7316592548154ba61a361312053a8b59831a6b1968196a195a985a68582652165619498648564a95496549154
private theorem box30300_12_gram65_checked : box30300_12_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram65_run (by decide +kernel)

private def box30300_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram64_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7b3a797b5b385316575a472a492548154ba61a3615361312053a8b598819674a5a195a985a68574658265426531652165619498648564a954a6549654a2549154))).map Grid.toRows)
private def box30300_12_gram66_run0 : Option (Grid 12) := box30300_12_gram66_run0Rows.map Grid.ofRows
private theorem box30300_12_gram66_run0_eq : (box30300_12_gram64_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7b3a797b5b385316575a472a492548154ba61a3615361312053a8b598819674a5a195a985a68574658265426531652165619498648564a954a6549654a2549154)) = box30300_12_gram66_run0 := by decide +kernel

private def box30300_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram66_run0.bind (run row30300Orientation.signs 26 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7))).map Grid.toRows)
private def box30300_12_gram66_run32 : Option (Grid 12) := box30300_12_gram66_run32Rows.map Grid.ofRows
private theorem box30300_12_gram66_run32_eq : (box30300_12_gram66_run0.bind (run row30300Orientation.signs 26 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7)) = box30300_12_gram66_run32 := by decide +kernel

private theorem box30300_12_gram66_run : box30300_12_gram64_right.bind (run row30300Orientation.signs 58 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7b3a797b5b385316575a472a492548154ba61a3615361312053a8b598819674a5a195a985a68574658265426531652165619498648564a954a6549654a2549154) = box30300_12_gram66_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7b3a797b5b385316575a472a492548154ba61a3615361312053a8b598819674a5a195a985a68574658265426531652165619498648564a954a6549654a2549154 box30300_12_gram66_run0_eq (box30300_12_gram66_run32_eq)

def box30300_12_gram66 : Tree 12 := .close 58 0x9321213031203298319893b7b3a7b385a36553629732321063985398319893b7b3a7b385a3659382536297329361321063a893b7b3a797b5b385316575a472a492548154ba61a3615361312053a8b598819674a5a195a985a68574658265426531652165619498648564a954a6549654a2549154
private theorem box30300_12_gram66_checked : box30300_12_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram66_run (by decide +kernel)

def box30300_12_gram64 : Tree 12 := .split 20 0xa365536153a8a9425398a2659254a3619361312093b8a6854265b1652165619498648564a6549654 4 5 (97130102649929) box30300_12_gram65 box30300_12_gram66
private theorem box30300_12_gram64_checked : box30300_12_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram64_run box30300_12_gram64_left_eq box30300_12_gram64_right_eq box30300_12_gram65_checked box30300_12_gram66_checked

def box30300_12_gram60 : Tree 12 := .split 4 0x9651219491546154 5 6 (76691952324065) box30300_12_gram61 box30300_12_gram64
private theorem box30300_12_gram60_checked : box30300_12_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram60_run box30300_12_gram60_left_eq box30300_12_gram60_right_eq box30300_12_gram61_checked box30300_12_gram64_checked

private def box30300_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram59_right.bind (run row30300Orientation.signs 4 0x2194a654a2549154))).map Grid.toRows)
private def box30300_12_gram67_run0 : Option (Grid 12) := box30300_12_gram67_run0Rows.map Grid.ofRows
private theorem box30300_12_gram67_run0_eq : (box30300_12_gram59_right.bind (run row30300Orientation.signs 4 0x2194a654a2549154)) = box30300_12_gram67_run0 := by decide +kernel

private theorem box30300_12_gram67_run : box30300_12_gram59_right.bind (run row30300Orientation.signs 4 0x2194a654a2549154) = box30300_12_gram67_run0 :=
  box30300_12_gram67_run0_eq

private def box30300_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram67_run0 0 0 5 6 (76691952324065) false).map Grid.toRows)
private def box30300_12_gram67_left : Option (Grid 12) := box30300_12_gram67_leftRows.map Grid.ofRows
private theorem box30300_12_gram67_left_eq : splitChild? row30300Orientation.signs box30300_12_gram67_run0 0 0 5 6 (76691952324065) false = box30300_12_gram67_left := by decide +kernel

private def box30300_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram67_run0 0 0 5 6 (76691952324065) true).map Grid.toRows)
private def box30300_12_gram67_right : Option (Grid 12) := box30300_12_gram67_rightRows.map Grid.ofRows
private theorem box30300_12_gram67_right_eq : splitChild? row30300Orientation.signs box30300_12_gram67_run0 0 0 5 6 (76691952324065) true = box30300_12_gram67_right := by decide +kernel

private def box30300_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram67_left.bind (run row30300Orientation.signs 15 0x53613165b19453203120b496216561949654965142515021216561545362))).map Grid.toRows)
private def box30300_12_gram68_run0 : Option (Grid 12) := box30300_12_gram68_run0Rows.map Grid.ofRows
private theorem box30300_12_gram68_run0_eq : (box30300_12_gram67_left.bind (run row30300Orientation.signs 15 0x53613165b19453203120b496216561949654965142515021216561545362)) = box30300_12_gram68_run0 := by decide +kernel

private theorem box30300_12_gram68_run : box30300_12_gram67_left.bind (run row30300Orientation.signs 15 0x53613165b19453203120b496216561949654965142515021216561545362) = box30300_12_gram68_run0 :=
  box30300_12_gram68_run0_eq

private def box30300_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram68_run0 0 0 4 5 (107982708983079) false).map Grid.toRows)
private def box30300_12_gram68_left : Option (Grid 12) := box30300_12_gram68_leftRows.map Grid.ofRows
private theorem box30300_12_gram68_left_eq : splitChild? row30300Orientation.signs box30300_12_gram68_run0 0 0 4 5 (107982708983079) false = box30300_12_gram68_left := by decide +kernel

private def box30300_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram68_run0 0 0 4 5 (107982708983079) true).map Grid.toRows)
private def box30300_12_gram68_right : Option (Grid 12) := box30300_12_gram68_rightRows.map Grid.ofRows
private theorem box30300_12_gram68_right_eq : splitChild? row30300Orientation.signs box30300_12_gram68_run0 0 0 4 5 (107982708983079) true = box30300_12_gram68_right := by decide +kernel

private def box30300_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram68_left.bind (run row30300Orientation.signs 32 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7b3a797b5a195a985b385a365316572a42194a95492548154a9615361312053a8b59874b6a685a3658265426581653165216561949864856496549154a6b1ba61))).map Grid.toRows)
private def box30300_12_gram69_run0 : Option (Grid 12) := box30300_12_gram69_run0Rows.map Grid.ofRows
private theorem box30300_12_gram69_run0_eq : (box30300_12_gram68_left.bind (run row30300Orientation.signs 32 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7b3a797b5a195a985b385a365316572a42194a95492548154a9615361312053a8b59874b6a685a3658265426581653165216561949864856496549154a6b1ba61)) = box30300_12_gram69_run0 := by decide +kernel

private def box30300_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram69_run0.bind (run row30300Orientation.signs 19 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7))).map Grid.toRows)
private def box30300_12_gram69_run32 : Option (Grid 12) := box30300_12_gram69_run32Rows.map Grid.ofRows
private theorem box30300_12_gram69_run32_eq : (box30300_12_gram69_run0.bind (run row30300Orientation.signs 19 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7)) = box30300_12_gram69_run32 := by decide +kernel

private theorem box30300_12_gram69_run : box30300_12_gram68_left.bind (run row30300Orientation.signs 51 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7b3a797b5a195a985b385a365316572a42194a95492548154a9615361312053a8b59874b6a685a3658265426581653165216561949864856496549154a6b1ba61) = box30300_12_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 19 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7b3a797b5a195a985b385a365316572a42194a95492548154a9615361312053a8b59874b6a685a3658265426581653165216561949864856496549154a6b1ba61 box30300_12_gram69_run0_eq (box30300_12_gram69_run32_eq)

def box30300_12_gram69 : Tree 12 := .close 51 0x8463439243826352321063985398319893b7b3a7b385938253629732a3619361321063a893b7b3a797b5a195a985b385a365316572a42194a95492548154a9615361312053a8b59874b6a685a3658265426581653165216561949864856496549154a6b1ba61
private theorem box30300_12_gram69_checked : box30300_12_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram69_run (by decide +kernel)

private def box30300_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram68_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1536140515021312075ba53a8b598b298b496b196a98674a5b4657465a365826542658165316521656194219498648564a954a6549654a25492549154a6b1ba61))).map Grid.toRows)
private def box30300_12_gram70_run0 : Option (Grid 12) := box30300_12_gram70_run0Rows.map Grid.ofRows
private theorem box30300_12_gram70_run0_eq : (box30300_12_gram68_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1536140515021312075ba53a8b598b298b496b196a98674a5b4657465a365826542658165316521656194219498648564a954a6549654a25492549154a6b1ba61)) = box30300_12_gram70_run0 := by decide +kernel

private def box30300_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram70_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1))).map Grid.toRows)
private def box30300_12_gram70_run32 : Option (Grid 12) := box30300_12_gram70_run32Rows.map Grid.ofRows
private theorem box30300_12_gram70_run32_eq : (box30300_12_gram70_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1)) = box30300_12_gram70_run32 := by decide +kernel

private def box30300_12_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram70_run32.bind (run row30300Orientation.signs 18 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195))).map Grid.toRows)
private def box30300_12_gram70_run64 : Option (Grid 12) := box30300_12_gram70_run64Rows.map Grid.ofRows
private theorem box30300_12_gram70_run64_eq : (box30300_12_gram70_run32.bind (run row30300Orientation.signs 18 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195)) = box30300_12_gram70_run64 := by decide +kernel

private theorem box30300_12_gram70_run : box30300_12_gram68_right.bind (run row30300Orientation.signs 82 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1536140515021312075ba53a8b598b298b496b196a98674a5b4657465a365826542658165316521656194219498648564a954a6549654a25492549154a6b1ba61) = box30300_12_gram70_run64 :=
  run_from_eq row30300Orientation.signs 32 50 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1536140515021312075ba53a8b598b298b496b196a98674a5b4657465a365826542658165316521656194219498648564a954a6549654a25492549154a6b1ba61 box30300_12_gram70_run0_eq (run_from_eq row30300Orientation.signs 32 18 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1 box30300_12_gram70_run32_eq (box30300_12_gram70_run64_eq))

def box30300_12_gram70 : Tree 12 := .close 82 0x32103298319893b7b376b385638576b15361713063a85398319893b7b3a7719670967195b385a365605250429732a6b176a193615361905140515021321063a893b7b3a772b697b5a1957195b385a365b265316575a472a4b1942194925481545042a6b1536140515021312075ba53a8b598b298b496b196a98674a5b4657465a365826542658165316521656194219498648564a954a6549654a25492549154a6b1ba61
private theorem box30300_12_gram70_checked : box30300_12_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram70_run (by decide +kernel)

def box30300_12_gram68 : Tree 12 := .split 15 0x53613165b19453203120b496216561949654965142515021216561545362 4 5 (107982708983079) box30300_12_gram69 box30300_12_gram70
private theorem box30300_12_gram68_checked : box30300_12_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram68_run box30300_12_gram68_left_eq box30300_12_gram68_right_eq box30300_12_gram69_checked box30300_12_gram70_checked

private def box30300_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram67_right.bind (run row30300Orientation.signs 14 0xa265a6b1ba6142b67465b265b594b194b286b465826581658564a654))).map Grid.toRows)
private def box30300_12_gram71_run0 : Option (Grid 12) := box30300_12_gram71_run0Rows.map Grid.ofRows
private theorem box30300_12_gram71_run0_eq : (box30300_12_gram67_right.bind (run row30300Orientation.signs 14 0xa265a6b1ba6142b67465b265b594b194b286b465826581658564a654)) = box30300_12_gram71_run0 := by decide +kernel

private theorem box30300_12_gram71_run : box30300_12_gram67_right.bind (run row30300Orientation.signs 14 0xa265a6b1ba6142b67465b265b594b194b286b465826581658564a654) = box30300_12_gram71_run0 :=
  box30300_12_gram71_run0_eq

private def box30300_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram71_run0 0 0 4 5 (107982708983079) false).map Grid.toRows)
private def box30300_12_gram71_left : Option (Grid 12) := box30300_12_gram71_leftRows.map Grid.ofRows
private theorem box30300_12_gram71_left_eq : splitChild? row30300Orientation.signs box30300_12_gram71_run0 0 0 4 5 (107982708983079) false = box30300_12_gram71_left := by decide +kernel

private def box30300_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram71_run0 0 0 4 5 (107982708983079) true).map Grid.toRows)
private def box30300_12_gram71_right : Option (Grid 12) := box30300_12_gram71_rightRows.map Grid.ofRows
private theorem box30300_12_gram71_right_eq : splitChild? row30300Orientation.signs box30300_12_gram71_run0 0 0 4 5 (107982708983079) true = box30300_12_gram71_right := by decide +kernel

private def box30300_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram71_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4619421949864a9549654925481546052a94253425042a6b1ba6193619651925140515021312075ba93b8746582654265216575a4b594b1948564985491546154))).map Grid.toRows)
private def box30300_12_gram72_run0 : Option (Grid 12) := box30300_12_gram72_run0Rows.map Grid.ofRows
private theorem box30300_12_gram72_run0_eq : (box30300_12_gram71_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4619421949864a9549654925481546052a94253425042a6b1ba6193619651925140515021312075ba93b8746582654265216575a4b594b1948564985491546154)) = box30300_12_gram72_run0 := by decide +kernel

private def box30300_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram72_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4))).map Grid.toRows)
private def box30300_12_gram72_run32 : Option (Grid 12) := box30300_12_gram72_run32Rows.map Grid.ofRows
private theorem box30300_12_gram72_run32_eq : (box30300_12_gram72_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4)) = box30300_12_gram72_run32 := by decide +kernel

private def box30300_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram72_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051))).map Grid.toRows)
private def box30300_12_gram72_run64 : Option (Grid 12) := box30300_12_gram72_run64Rows.map Grid.ofRows
private theorem box30300_12_gram72_run64_eq : (box30300_12_gram72_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051)) = box30300_12_gram72_run64 := by decide +kernel

private def box30300_12_gram72_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram72_run64.bind (run row30300Orientation.signs 12 0x32103298319893b7b376b385536276b1321063a853983198))).map Grid.toRows)
private def box30300_12_gram72_run96 : Option (Grid 12) := box30300_12_gram72_run96Rows.map Grid.ofRows
private theorem box30300_12_gram72_run96_eq : (box30300_12_gram72_run64.bind (run row30300Orientation.signs 12 0x32103298319893b7b376b385536276b1321063a853983198)) = box30300_12_gram72_run96 := by decide +kernel

private theorem box30300_12_gram72_run : box30300_12_gram71_left.bind (run row30300Orientation.signs 108 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4619421949864a9549654925481546052a94253425042a6b1ba6193619651925140515021312075ba93b8746582654265216575a4b594b1948564985491546154) = box30300_12_gram72_run96 :=
  run_from_eq row30300Orientation.signs 32 76 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4619421949864a9549654925481546052a94253425042a6b1ba6193619651925140515021312075ba93b8746582654265216575a4b594b1948564985491546154 box30300_12_gram72_run0_eq (run_from_eq row30300Orientation.signs 32 44 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4 box30300_12_gram72_run32_eq (run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051 box30300_12_gram72_run64_eq (box30300_12_gram72_run96_eq)))

def box30300_12_gram72 : Tree 12 := .close 108 0x32103298319893b7b376b385536276b1321063a85398319893b77196b376b38571833192973276a1a36193615361321087b963a85398319893b7b37671959732a3619361329063a893b7b37672a4973276a1a36193619051321075ba74b963a893b7b3a772b697b571a5b3857465b265316575a472a45042a6b1ba61a3615361405150213160312075bab598539874a5a1957465216575a4619421949864a9549654925481546052a94253425042a6b1ba6193619651925140515021312075ba93b8746582654265216575a4b594b1948564985491546154
private theorem box30300_12_gram72_checked : box30300_12_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram72_run (by decide +kernel)

private def box30300_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram71_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075bab5985398a1b596857465216575a4b594b194618498548154a6b1ba619361312093b863a8a376b46574658265216575a4b19485649854a6549654a25491546154))).map Grid.toRows)
private def box30300_12_gram73_run0 : Option (Grid 12) := box30300_12_gram73_run0Rows.map Grid.ofRows
private theorem box30300_12_gram73_run0_eq : (box30300_12_gram71_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075bab5985398a1b596857465216575a4b594b194618498548154a6b1ba619361312093b863a8a376b46574658265216575a4b19485649854a6549654a25491546154)) = box30300_12_gram73_run0 := by decide +kernel

private def box30300_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram73_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075ba))).map Grid.toRows)
private def box30300_12_gram73_run32 : Option (Grid 12) := box30300_12_gram73_run32Rows.map Grid.ofRows
private theorem box30300_12_gram73_run32_eq : (box30300_12_gram73_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075ba)) = box30300_12_gram73_run32 := by decide +kernel

private def box30300_12_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram73_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b6))).map Grid.toRows)
private def box30300_12_gram73_run64 : Option (Grid 12) := box30300_12_gram73_run64Rows.map Grid.ofRows
private theorem box30300_12_gram73_run64_eq : (box30300_12_gram73_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b6)) = box30300_12_gram73_run64 := by decide +kernel

private theorem box30300_12_gram73_run : box30300_12_gram71_right.bind (run row30300Orientation.signs 96 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075bab5985398a1b596857465216575a4b594b194618498548154a6b1ba619361312093b863a8a376b46574658265216575a4b19485649854a6549654a25491546154) = box30300_12_gram73_run64 :=
  run_from_eq row30300Orientation.signs 32 64 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075bab5985398a1b596857465216575a4b594b194618498548154a6b1ba619361312093b863a8a376b46574658265216575a4b19485649854a6549654a25491546154 box30300_12_gram73_run0_eq (run_from_eq row30300Orientation.signs 32 32 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075ba box30300_12_gram73_run32_eq (box30300_12_gram73_run64_eq))

def box30300_12_gram73 : Tree 12 := .close 96 0x9321213031203298319893b7b376b3855362973276a19251321063a85398319893b77196b376a1957195b3859732a36193615361a941321063a8b59893b772b63196b37672a575a42194a6b176a19761a36163a893b7b37697b576a571a5a195b385b8657465b2657165316575a4a95492545342a961a36153614251312075bab5985398a1b596857465216575a4b594b194618498548154a6b1ba619361312093b863a8a376b46574658265216575a4b19485649854a6549654a25491546154
private theorem box30300_12_gram73_checked : box30300_12_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram73_run (by decide +kernel)

def box30300_12_gram71 : Tree 12 := .split 14 0xa265a6b1ba6142b67465b265b594b194b286b465826581658564a654 4 5 (107982708983079) box30300_12_gram72 box30300_12_gram73
private theorem box30300_12_gram71_checked : box30300_12_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram71_run box30300_12_gram71_left_eq box30300_12_gram71_right_eq box30300_12_gram72_checked box30300_12_gram73_checked

def box30300_12_gram67 : Tree 12 := .split 4 0x2194a654a2549154 5 6 (76691952324065) box30300_12_gram68 box30300_12_gram71
private theorem box30300_12_gram67_checked : box30300_12_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram67_run box30300_12_gram67_left_eq box30300_12_gram67_right_eq box30300_12_gram68_checked box30300_12_gram71_checked

def box30300_12_gram59 : Tree 12 := .split 0 0x0 4 5 (102556405816504) box30300_12_gram60 box30300_12_gram67
theorem box30300_12_gram59_checked : box30300_12_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram59_run box30300_12_gram59_left_eq box30300_12_gram59_right_eq box30300_12_gram60_checked box30300_12_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
