module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.Bounds

/-! # Gram checks for row 30300 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_11_gram55_run : box30300_11_gram54_left.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram54_left :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram54_left

private def box30300_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram54_left 0 0 4 5 (102759805052624) false).map Grid.toRows)
private def box30300_11_gram55_left : Option (Grid 12) := box30300_11_gram55_leftRows.map Grid.ofRows
private theorem box30300_11_gram55_left_eq : splitChild? row30300Orientation.signs box30300_11_gram54_left 0 0 4 5 (102759805052624) false = box30300_11_gram55_left := by decide +kernel

private def box30300_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram54_left 0 0 4 5 (102759805052624) true).map Grid.toRows)
private def box30300_11_gram55_right : Option (Grid 12) := box30300_11_gram55_rightRows.map Grid.ofRows
private theorem box30300_11_gram55_right_eq : splitChild? row30300Orientation.signs box30300_11_gram54_left 0 0 4 5 (102759805052624) true = box30300_11_gram55_right := by decide +kernel

private def box30300_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram55_left.bind (run row30300Orientation.signs 4 0x9651219491546154))).map Grid.toRows)
private def box30300_11_gram56_run0 : Option (Grid 12) := box30300_11_gram56_run0Rows.map Grid.ofRows
private theorem box30300_11_gram56_run0_eq : (box30300_11_gram55_left.bind (run row30300Orientation.signs 4 0x9651219491546154)) = box30300_11_gram56_run0 := by decide +kernel

private theorem box30300_11_gram56_run : box30300_11_gram55_left.bind (run row30300Orientation.signs 4 0x9651219491546154) = box30300_11_gram56_run0 :=
  box30300_11_gram56_run0_eq

private def box30300_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram56_run0 0 0 5 6 (76190932386090) false).map Grid.toRows)
private def box30300_11_gram56_left : Option (Grid 12) := box30300_11_gram56_leftRows.map Grid.ofRows
private theorem box30300_11_gram56_left_eq : splitChild? row30300Orientation.signs box30300_11_gram56_run0 0 0 5 6 (76190932386090) false = box30300_11_gram56_left := by decide +kernel

private def box30300_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram56_run0 0 0 5 6 (76190932386090) true).map Grid.toRows)
private def box30300_11_gram56_right : Option (Grid 12) := box30300_11_gram56_rightRows.map Grid.ofRows
private theorem box30300_11_gram56_right_eq : splitChild? row30300Orientation.signs box30300_11_gram56_run0 0 0 5 6 (76190932386090) true = box30300_11_gram56_right := by decide +kernel

private def box30300_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram56_left.bind (run row30300Orientation.signs 32 0x87b993b772a49732743293b772a474b99732b3a7a36572a493427432ba61b3619361536132104365316572a4536153a8b194a9649254a3613120b4969386a68574654265b165816521656194986485649654))).map Grid.toRows)
private def box30300_11_gram57_run0 : Option (Grid 12) := box30300_11_gram57_run0Rows.map Grid.ofRows
private theorem box30300_11_gram57_run0_eq : (box30300_11_gram56_left.bind (run row30300Orientation.signs 32 0x87b993b772a49732743293b772a474b99732b3a7a36572a493427432ba61b3619361536132104365316572a4536153a8b194a9649254a3613120b4969386a68574654265b165816521656194986485649654)) = box30300_11_gram57_run0 := by decide +kernel

private def box30300_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram57_run0.bind (run row30300Orientation.signs 9 0x87b993b772a49732743293b772a474b99732))).map Grid.toRows)
private def box30300_11_gram57_run32 : Option (Grid 12) := box30300_11_gram57_run32Rows.map Grid.ofRows
private theorem box30300_11_gram57_run32_eq : (box30300_11_gram57_run0.bind (run row30300Orientation.signs 9 0x87b993b772a49732743293b772a474b99732)) = box30300_11_gram57_run32 := by decide +kernel

private theorem box30300_11_gram57_run : box30300_11_gram56_left.bind (run row30300Orientation.signs 41 0x87b993b772a49732743293b772a474b99732b3a7a36572a493427432ba61b3619361536132104365316572a4536153a8b194a9649254a3613120b4969386a68574654265b165816521656194986485649654) = box30300_11_gram57_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x87b993b772a49732743293b772a474b99732b3a7a36572a493427432ba61b3619361536132104365316572a4536153a8b194a9649254a3613120b4969386a68574654265b165816521656194986485649654 box30300_11_gram57_run0_eq (box30300_11_gram57_run32_eq)

private def box30300_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram57_run32 0 0 4 5 (97240959720658) false).map Grid.toRows)
private def box30300_11_gram57_left : Option (Grid 12) := box30300_11_gram57_leftRows.map Grid.ofRows
private theorem box30300_11_gram57_left_eq : splitChild? row30300Orientation.signs box30300_11_gram57_run32 0 0 4 5 (97240959720658) false = box30300_11_gram57_left := by decide +kernel

private def box30300_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram57_run32 0 0 4 5 (97240959720658) true).map Grid.toRows)
private def box30300_11_gram57_right : Option (Grid 12) := box30300_11_gram57_rightRows.map Grid.ofRows
private theorem box30300_11_gram57_right_eq : splitChild? row30300Orientation.signs box30300_11_gram57_run32 0 0 4 5 (97240959720658) true = box30300_11_gram57_right := by decide +kernel

private def box30300_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram57_left.bind (run row30300Orientation.signs 32 0xb1a7719697a5b194758371837163315276b176a1ba6153613120321087b953a831a6b896b496b196a195a985a68581652165619498648564a95496549154718371639732))).map Grid.toRows)
private def box30300_11_gram58_run0 : Option (Grid 12) := box30300_11_gram58_run0Rows.map Grid.ofRows
private theorem box30300_11_gram58_run0_eq : (box30300_11_gram57_left.bind (run row30300Orientation.signs 32 0xb1a7719697a5b194758371837163315276b176a1ba6153613120321087b953a831a6b896b496b196a195a985a68581652165619498648564a95496549154718371639732)) = box30300_11_gram58_run0 := by decide +kernel

private def box30300_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram58_run0.bind (run row30300Orientation.signs 2 0xb1a77196))).map Grid.toRows)
private def box30300_11_gram58_run32 : Option (Grid 12) := box30300_11_gram58_run32Rows.map Grid.ofRows
private theorem box30300_11_gram58_run32_eq : (box30300_11_gram58_run0.bind (run row30300Orientation.signs 2 0xb1a77196)) = box30300_11_gram58_run32 := by decide +kernel

private theorem box30300_11_gram58_run : box30300_11_gram57_left.bind (run row30300Orientation.signs 34 0xb1a7719697a5b194758371837163315276b176a1ba6153613120321087b953a831a6b896b496b196a195a985a68581652165619498648564a95496549154718371639732) = box30300_11_gram58_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xb1a7719697a5b194758371837163315276b176a1ba6153613120321087b953a831a6b896b496b196a195a985a68581652165619498648564a95496549154718371639732 box30300_11_gram58_run0_eq (box30300_11_gram58_run32_eq)

def box30300_11_gram58 : Tree 12 := .close 34 0xb1a7719697a5b194758371837163315276b176a1ba6153613120321087b953a831a6b896b496b196a195a985a68581652165619498648564a95496549154718371639732
private theorem box30300_11_gram58_checked : box30300_11_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram58_run (by decide +kernel)

private def box30300_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram57_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a361b196a195a985a685638561948564a95496549154))).map Grid.toRows)
private def box30300_11_gram59_run0 : Option (Grid 12) := box30300_11_gram59_run0Rows.map Grid.ofRows
private theorem box30300_11_gram59_run0_eq : (box30300_11_gram57_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a361b196a195a985a685638561948564a95496549154)) = box30300_11_gram59_run0 := by decide +kernel

private theorem box30300_11_gram59_run : box30300_11_gram57_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a361b196a195a985a685638561948564a95496549154) = box30300_11_gram59_run0 :=
  box30300_11_gram59_run0_eq

def box30300_11_gram59 : Tree 12 := .close 14 0xa3b7ba61b361a361b196a195a985a685638561948564a95496549154
private theorem box30300_11_gram59_checked : box30300_11_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram59_run (by decide +kernel)

def box30300_11_gram57 : Tree 12 := .split 41 0x87b993b772a49732743293b772a474b99732b3a7a36572a493427432ba61b3619361536132104365316572a4536153a8b194a9649254a3613120b4969386a68574654265b165816521656194986485649654 4 5 (97240959720658) box30300_11_gram58 box30300_11_gram59
private theorem box30300_11_gram57_checked : box30300_11_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram57_run box30300_11_gram57_left_eq box30300_11_gram57_right_eq box30300_11_gram58_checked box30300_11_gram59_checked

private def box30300_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram56_right.bind (run row30300Orientation.signs 16 0xa9425398a265a3619361312093b8a6854265b1652165619498648564a6549654))).map Grid.toRows)
private def box30300_11_gram60_run0 : Option (Grid 12) := box30300_11_gram60_run0Rows.map Grid.ofRows
private theorem box30300_11_gram60_run0_eq : (box30300_11_gram56_right.bind (run row30300Orientation.signs 16 0xa9425398a265a3619361312093b8a6854265b1652165619498648564a6549654)) = box30300_11_gram60_run0 := by decide +kernel

private theorem box30300_11_gram60_run : box30300_11_gram56_right.bind (run row30300Orientation.signs 16 0xa9425398a265a3619361312093b8a6854265b1652165619498648564a6549654) = box30300_11_gram60_run0 :=
  box30300_11_gram60_run0_eq

private def box30300_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram60_run0 0 0 4 5 (97240959720658) false).map Grid.toRows)
private def box30300_11_gram60_left : Option (Grid 12) := box30300_11_gram60_leftRows.map Grid.ofRows
private theorem box30300_11_gram60_left_eq : splitChild? row30300Orientation.signs box30300_11_gram60_run0 0 0 4 5 (97240959720658) false = box30300_11_gram60_left := by decide +kernel

private def box30300_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram60_run0 0 0 4 5 (97240959720658) true).map Grid.toRows)
private def box30300_11_gram60_right : Option (Grid 12) := box30300_11_gram60_rightRows.map Grid.ofRows
private theorem box30300_11_gram60_right_eq : splitChild? row30300Orientation.signs box30300_11_gram60_run0 0 0 4 5 (97240959720658) true = box30300_11_gram60_right := by decide +kernel

private def box30300_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram60_left.bind (run row30300Orientation.signs 32 0x532121303120321031b853a832a8a3b7b3a7b385a2655362ba61a3613120321053a8b59831a6b196a195a985a685826581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_11_gram61_run0 : Option (Grid 12) := box30300_11_gram61_run0Rows.map Grid.ofRows
private theorem box30300_11_gram61_run0_eq : (box30300_11_gram60_left.bind (run row30300Orientation.signs 32 0x532121303120321031b853a832a8a3b7b3a7b385a2655362ba61a3613120321053a8b59831a6b196a195a985a685826581652165619498648564a95496549154)) = box30300_11_gram61_run0 := by decide +kernel

private theorem box30300_11_gram61_run : box30300_11_gram60_left.bind (run row30300Orientation.signs 32 0x532121303120321031b853a832a8a3b7b3a7b385a2655362ba61a3613120321053a8b59831a6b196a195a985a685826581652165619498648564a95496549154) = box30300_11_gram61_run0 :=
  box30300_11_gram61_run0_eq

def box30300_11_gram61 : Tree 12 := .close 32 0x532121303120321031b853a832a8a3b7b3a7b385a2655362ba61a3613120321053a8b59831a6b196a195a985a685826581652165619498648564a95496549154
private theorem box30300_11_gram61_checked : box30300_11_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram61_run (by decide +kernel)

private def box30300_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram60_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385316572a492548154ba61a36193615361312053a8b598819674a5a195a6857465826542652165619498648564a954a6549654a2549154))).map Grid.toRows)
private def box30300_11_gram62_run0 : Option (Grid 12) := box30300_11_gram62_run0Rows.map Grid.ofRows
private theorem box30300_11_gram62_run0_eq : (box30300_11_gram60_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385316572a492548154ba61a36193615361312053a8b598819674a5a195a6857465826542652165619498648564a954a6549654a2549154)) = box30300_11_gram62_run0 := by decide +kernel

private def box30300_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram62_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7b385a365536297323210))).map Grid.toRows)
private def box30300_11_gram62_run32 : Option (Grid 12) := box30300_11_gram62_run32Rows.map Grid.ofRows
private theorem box30300_11_gram62_run32_eq : (box30300_11_gram62_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7b385a365536297323210)) = box30300_11_gram62_run32 := by decide +kernel

private theorem box30300_11_gram62_run : box30300_11_gram60_right.bind (run row30300Orientation.signs 42 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385316572a492548154ba61a36193615361312053a8b598819674a5a195a6857465826542652165619498648564a954a6549654a2549154) = box30300_11_gram62_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385316572a492548154ba61a36193615361312053a8b598819674a5a195a6857465826542652165619498648564a954a6549654a2549154 box30300_11_gram62_run0_eq (box30300_11_gram62_run32_eq)

def box30300_11_gram62 : Tree 12 := .close 42 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385316572a492548154ba61a36193615361312053a8b598819674a5a195a6857465826542652165619498648564a954a6549654a2549154
private theorem box30300_11_gram62_checked : box30300_11_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram62_run (by decide +kernel)

def box30300_11_gram60 : Tree 12 := .split 16 0xa9425398a265a3619361312093b8a6854265b1652165619498648564a6549654 4 5 (97240959720658) box30300_11_gram61 box30300_11_gram62
private theorem box30300_11_gram60_checked : box30300_11_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram60_run box30300_11_gram60_left_eq box30300_11_gram60_right_eq box30300_11_gram61_checked box30300_11_gram62_checked

def box30300_11_gram56 : Tree 12 := .split 4 0x9651219491546154 5 6 (76190932386090) box30300_11_gram57 box30300_11_gram60
private theorem box30300_11_gram56_checked : box30300_11_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram56_run box30300_11_gram56_left_eq box30300_11_gram56_right_eq box30300_11_gram57_checked box30300_11_gram60_checked

private def box30300_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram55_right.bind (run row30300Orientation.signs 3 0x2194a2549154))).map Grid.toRows)
private def box30300_11_gram63_run0 : Option (Grid 12) := box30300_11_gram63_run0Rows.map Grid.ofRows
private theorem box30300_11_gram63_run0_eq : (box30300_11_gram55_right.bind (run row30300Orientation.signs 3 0x2194a2549154)) = box30300_11_gram63_run0 := by decide +kernel

private theorem box30300_11_gram63_run : box30300_11_gram55_right.bind (run row30300Orientation.signs 3 0x2194a2549154) = box30300_11_gram63_run0 :=
  box30300_11_gram63_run0_eq

private def box30300_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram63_run0 0 0 5 6 (76190932386090) false).map Grid.toRows)
private def box30300_11_gram63_left : Option (Grid 12) := box30300_11_gram63_leftRows.map Grid.ofRows
private theorem box30300_11_gram63_left_eq : splitChild? row30300Orientation.signs box30300_11_gram63_run0 0 0 5 6 (76190932386090) false = box30300_11_gram63_left := by decide +kernel

private def box30300_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram63_run0 0 0 5 6 (76190932386090) true).map Grid.toRows)
private def box30300_11_gram63_right : Option (Grid 12) := box30300_11_gram63_rightRows.map Grid.ofRows
private theorem box30300_11_gram63_right_eq : splitChild? row30300Orientation.signs box30300_11_gram63_run0 0 0 5 6 (76190932386090) true = box30300_11_gram63_right := by decide +kernel

private def box30300_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram63_left.bind (run row30300Orientation.signs 14 0x53613165b19453203120b49642659654965142515021216561545362))).map Grid.toRows)
private def box30300_11_gram64_run0 : Option (Grid 12) := box30300_11_gram64_run0Rows.map Grid.ofRows
private theorem box30300_11_gram64_run0_eq : (box30300_11_gram63_left.bind (run row30300Orientation.signs 14 0x53613165b19453203120b49642659654965142515021216561545362)) = box30300_11_gram64_run0 := by decide +kernel

private theorem box30300_11_gram64_run : box30300_11_gram63_left.bind (run row30300Orientation.signs 14 0x53613165b19453203120b49642659654965142515021216561545362) = box30300_11_gram64_run0 :=
  box30300_11_gram64_run0_eq

private def box30300_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram64_run0 0 0 4 5 (108278650384590) false).map Grid.toRows)
private def box30300_11_gram64_left : Option (Grid 12) := box30300_11_gram64_leftRows.map Grid.ofRows
private theorem box30300_11_gram64_left_eq : splitChild? row30300Orientation.signs box30300_11_gram64_run0 0 0 4 5 (108278650384590) false = box30300_11_gram64_left := by decide +kernel

private def box30300_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram64_run0 0 0 4 5 (108278650384590) true).map Grid.toRows)
private def box30300_11_gram64_right : Option (Grid 12) := box30300_11_gram64_rightRows.map Grid.ofRows
private theorem box30300_11_gram64_right_eq : splitChild? row30300Orientation.signs box30300_11_gram64_run0 0 0 4 5 (108278650384590) true = box30300_11_gram64_right := by decide +kernel

private def box30300_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram64_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b385b86553629732ba61a36193613210b598a195a985938563859365316572a4a95492548154a9615361312074b953a8a685a365826542658165216561949864856496549154a6b1))).map Grid.toRows)
private def box30300_11_gram65_run0 : Option (Grid 12) := box30300_11_gram65_run0Rows.map Grid.ofRows
private theorem box30300_11_gram65_run0_eq : (box30300_11_gram64_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a7b385b86553629732ba61a36193613210b598a195a985938563859365316572a4a95492548154a9615361312074b953a8a685a365826542658165216561949864856496549154a6b1)) = box30300_11_gram65_run0 := by decide +kernel

private def box30300_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram65_run0.bind (run row30300Orientation.signs 9 0x31203298319893b7b3a7b385b86553629732))).map Grid.toRows)
private def box30300_11_gram65_run32 : Option (Grid 12) := box30300_11_gram65_run32Rows.map Grid.ofRows
private theorem box30300_11_gram65_run32_eq : (box30300_11_gram65_run0.bind (run row30300Orientation.signs 9 0x31203298319893b7b3a7b385b86553629732)) = box30300_11_gram65_run32 := by decide +kernel

private theorem box30300_11_gram65_run : box30300_11_gram64_left.bind (run row30300Orientation.signs 41 0x31203298319893b7b3a7b385b86553629732ba61a36193613210b598a195a985938563859365316572a4a95492548154a9615361312074b953a8a685a365826542658165216561949864856496549154a6b1) = box30300_11_gram65_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x31203298319893b7b3a7b385b86553629732ba61a36193613210b598a195a985938563859365316572a4a95492548154a9615361312074b953a8a685a365826542658165216561949864856496549154a6b1 box30300_11_gram65_run0_eq (box30300_11_gram65_run32_eq)

def box30300_11_gram65 : Tree 12 := .close 41 0x31203298319893b7b3a7b385b86553629732ba61a36193613210b598a195a985938563859365316572a4a95492548154a9615361312074b953a8a685a365826542658165216561949864856496549154a6b1
private theorem box30300_11_gram65_checked : box30300_11_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram65_run (by decide +kernel)

private def box30300_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram64_right.bind (run row30300Orientation.signs 32 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b19421948164a9549254a942a6b1ba615361312053a8b598b298b496b196b4657465a3654365a2658265426581652165619498648564a6549654a254925491545042a6b1))).map Grid.toRows)
private def box30300_11_gram66_run0 : Option (Grid 12) := box30300_11_gram66_run0Rows.map Grid.ofRows
private theorem box30300_11_gram66_run0_eq : (box30300_11_gram64_right.bind (run row30300Orientation.signs 32 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b19421948164a9549254a942a6b1ba615361312053a8b598b298b496b196b4657465a3654365a2658265426581652165619498648564a6549654a254925491545042a6b1)) = box30300_11_gram66_run0 := by decide +kernel

private def box30300_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram66_run0.bind (run row30300Orientation.signs 32 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b1942194))).map Grid.toRows)
private def box30300_11_gram66_run32 : Option (Grid 12) := box30300_11_gram66_run32Rows.map Grid.ofRows
private theorem box30300_11_gram66_run32_eq : (box30300_11_gram66_run0.bind (run row30300Orientation.signs 32 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b1942194)) = box30300_11_gram66_run32 := by decide +kernel

private def box30300_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram66_run32.bind (run row30300Orientation.signs 5 0x92737263938276b17130))).map Grid.toRows)
private def box30300_11_gram66_run64 : Option (Grid 12) := box30300_11_gram66_run64Rows.map Grid.ofRows
private theorem box30300_11_gram66_run64_eq : (box30300_11_gram66_run32.bind (run row30300Orientation.signs 5 0x92737263938276b17130)) = box30300_11_gram66_run64 := by decide +kernel

private theorem box30300_11_gram66_run : box30300_11_gram64_right.bind (run row30300Orientation.signs 69 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b19421948164a9549254a942a6b1ba615361312053a8b598b298b496b196b4657465a3654365a2658265426581652165619498648564a6549654a254925491545042a6b1) = box30300_11_gram66_run64 :=
  run_from_eq row30300Orientation.signs 32 37 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b19421948164a9549254a942a6b1ba615361312053a8b598b298b496b196b4657465a3654365a2658265426581652165619498648564a6549654a254925491545042a6b1 box30300_11_gram66_run0_eq (run_from_eq row30300Orientation.signs 32 5 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b1942194 box30300_11_gram66_run32_eq (box30300_11_gram66_run64_eq))

def box30300_11_gram66 : Tree 12 := .close 69 0x92737263938276b1713032106398319893b7b3a771967096719575a4605250429732743276a1a3619361905140515021321075ba93b772b697b5a1957195b385316575a472a4b19421948164a9549254a942a6b1ba615361312053a8b598b298b496b196b4657465a3654365a2658265426581652165619498648564a6549654a254925491545042a6b1
private theorem box30300_11_gram66_checked : box30300_11_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram66_run (by decide +kernel)

def box30300_11_gram64 : Tree 12 := .split 14 0x53613165b19453203120b49642659654965142515021216561545362 4 5 (108278650384590) box30300_11_gram65 box30300_11_gram66
private theorem box30300_11_gram64_checked : box30300_11_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram64_run box30300_11_gram64_left_eq box30300_11_gram64_right_eq box30300_11_gram65_checked box30300_11_gram66_checked

private def box30300_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram63_right.bind (run row30300Orientation.signs 16 0xa2655042a6b1ba6142b67465b265b594b194b286b4658265b16581658564a654))).map Grid.toRows)
private def box30300_11_gram67_run0 : Option (Grid 12) := box30300_11_gram67_run0Rows.map Grid.ofRows
private theorem box30300_11_gram67_run0_eq : (box30300_11_gram63_right.bind (run row30300Orientation.signs 16 0xa2655042a6b1ba6142b67465b265b594b194b286b4658265b16581658564a654)) = box30300_11_gram67_run0 := by decide +kernel

private theorem box30300_11_gram67_run : box30300_11_gram63_right.bind (run row30300Orientation.signs 16 0xa2655042a6b1ba6142b67465b265b594b194b286b4658265b16581658564a654) = box30300_11_gram67_run0 :=
  box30300_11_gram67_run0_eq

private def box30300_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram67_run0 0 0 4 5 (108278650384590) false).map Grid.toRows)
private def box30300_11_gram67_left : Option (Grid 12) := box30300_11_gram67_leftRows.map Grid.ofRows
private theorem box30300_11_gram67_left_eq : splitChild? row30300Orientation.signs box30300_11_gram67_run0 0 0 4 5 (108278650384590) false = box30300_11_gram67_left := by decide +kernel

private def box30300_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram67_run0 0 0 4 5 (108278650384590) true).map Grid.toRows)
private def box30300_11_gram67_right : Option (Grid 12) := box30300_11_gram67_rightRows.map Grid.ofRows
private theorem box30300_11_gram67_right_eq : splitChild? row30300Orientation.signs box30300_11_gram67_run0 0 0 4 5 (108278650384590) true = box30300_11_gram67_right := by decide +kernel

private def box30300_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram67_left.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a1957465216575a4619421949864a954965492548154a942a6b1ba61a361936196519251312075ba93b8746582654265216575a4b594b19485649854a15491546154))).map Grid.toRows)
private def box30300_11_gram68_run0 : Option (Grid 12) := box30300_11_gram68_run0Rows.map Grid.ofRows
private theorem box30300_11_gram68_run0_eq : (box30300_11_gram67_left.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a1957465216575a4619421949864a954965492548154a942a6b1ba61a361936196519251312075ba93b8746582654265216575a4b594b19485649854a15491546154)) = box30300_11_gram68_run0 := by decide +kernel

private def box30300_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram68_run0.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a195))).map Grid.toRows)
private def box30300_11_gram68_run32 : Option (Grid 12) := box30300_11_gram68_run32Rows.map Grid.ofRows
private theorem box30300_11_gram68_run32_eq : (box30300_11_gram68_run0.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a195)) = box30300_11_gram68_run32 := by decide +kernel

private def box30300_11_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram68_run32.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba))).map Grid.toRows)
private def box30300_11_gram68_run64 : Option (Grid 12) := box30300_11_gram68_run64Rows.map Grid.ofRows
private theorem box30300_11_gram68_run64_eq : (box30300_11_gram68_run32.bind (run row30300Orientation.signs 32 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba)) = box30300_11_gram68_run64 := by decide +kernel

private def box30300_11_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram68_run64.bind (run row30300Orientation.signs 10 0x9273726376b19361713031203210639832983198))).map Grid.toRows)
private def box30300_11_gram68_run96 : Option (Grid 12) := box30300_11_gram68_run96Rows.map Grid.ofRows
private theorem box30300_11_gram68_run96_eq : (box30300_11_gram68_run64.bind (run row30300Orientation.signs 10 0x9273726376b19361713031203210639832983198)) = box30300_11_gram68_run96 := by decide +kernel

private theorem box30300_11_gram68_run : box30300_11_gram67_left.bind (run row30300Orientation.signs 106 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a1957465216575a4619421949864a954965492548154a942a6b1ba61a361936196519251312075ba93b8746582654265216575a4b594b19485649854a15491546154) = box30300_11_gram68_run96 :=
  run_from_eq row30300Orientation.signs 32 74 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a1957465216575a4619421949864a954965492548154a942a6b1ba61a361936196519251312075ba93b8746582654265216575a4b594b19485649854a15491546154 box30300_11_gram68_run0_eq (run_from_eq row30300Orientation.signs 32 42 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a195 box30300_11_gram68_run32_eq (run_from_eq row30300Orientation.signs 32 10 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba box30300_11_gram68_run64_eq (box30300_11_gram68_run96_eq)))

def box30300_11_gram68 : Tree 12 := .close 106 0x9273726376b1936171303120321063983298319893b771967096b376b38570835362973276b193617130321087b963a85398319893b7b3a770967195b38572a480929732a6b176a1a361936153619051321075ba74b963a853a893b7b3a772b697b571a5a195b385316575a472a4b19460525042a6b1ba61a36153614051a9415021312075ba53a8b5985398b298b49674a5a1957465216575a4619421949864a954965492548154a942a6b1ba61a361936196519251312075ba93b8746582654265216575a4b594b19485649854a15491546154
private theorem box30300_11_gram68_checked : box30300_11_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram68_run (by decide +kernel)

private def box30300_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram67_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594b194219461849854815453425042a6b1ba6193613140312093b842b69685b4657465b2658265216575a4b594b19485649854a6549654a2549254915461544051))).map Grid.toRows)
private def box30300_11_gram69_run0 : Option (Grid 12) := box30300_11_gram69_run0Rows.map Grid.ofRows
private theorem box30300_11_gram69_run0_eq : (box30300_11_gram67_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594b194219461849854815453425042a6b1ba6193613140312093b842b69685b4657465b2658265216575a4b594b19485649854a6549654a2549254915461544051)) = box30300_11_gram69_run0 := by decide +kernel

private def box30300_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram69_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594))).map Grid.toRows)
private def box30300_11_gram69_run32 : Option (Grid 12) := box30300_11_gram69_run32Rows.map Grid.ofRows
private theorem box30300_11_gram69_run32_eq : (box30300_11_gram69_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594)) = box30300_11_gram69_run32 := by decide +kernel

private def box30300_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram69_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a361))).map Grid.toRows)
private def box30300_11_gram69_run64 : Option (Grid 12) := box30300_11_gram69_run64Rows.map Grid.ofRows
private theorem box30300_11_gram69_run64_eq : (box30300_11_gram69_run32.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a361)) = box30300_11_gram69_run64 := by decide +kernel

private def box30300_11_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram69_run64.bind (run row30300Orientation.signs 25 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361))).map Grid.toRows)
private def box30300_11_gram69_run96 : Option (Grid 12) := box30300_11_gram69_run96Rows.map Grid.ofRows
private theorem box30300_11_gram69_run96_eq : (box30300_11_gram69_run64.bind (run row30300Orientation.signs 25 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361)) = box30300_11_gram69_run96 := by decide +kernel

private theorem box30300_11_gram69_run : box30300_11_gram67_right.bind (run row30300Orientation.signs 121 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594b194219461849854815453425042a6b1ba6193613140312093b842b69685b4657465b2658265216575a4b594b19485649854a6549654a2549254915461544051) = box30300_11_gram69_run96 :=
  run_from_eq row30300Orientation.signs 32 89 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594b194219461849854815453425042a6b1ba6193613140312093b842b69685b4657465b2658265216575a4b594b19485649854a6549654a2549254915461544051 box30300_11_gram69_run0_eq (run_from_eq row30300Orientation.signs 32 57 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594 box30300_11_gram69_run32_eq (run_from_eq row30300Orientation.signs 32 25 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a361 box30300_11_gram69_run64_eq (box30300_11_gram69_run96_eq)))

def box30300_11_gram69 : Tree 12 := .close 121 0x32103298319893b7b376b385986496549653536276a1321063a8539893b771963196b3767195b385973276a1a36193615361321063a893b73196b37671a5a195b38572a49732a6b176a1a36193615361a941329075ba74b963a893b7b37671a5a195b38572a49042a6b176a1ba619761a36193615361925190514051a941502174b963a872b697b576a571a5a1957465b2657165316575a42194a954a961a36192514251312075bab5985398a1b52165b594b194219461849854815453425042a6b1ba6193613140312093b842b69685b4657465b2658265216575a4b594b19485649854a6549654a2549254915461544051
private theorem box30300_11_gram69_checked : box30300_11_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram69_run (by decide +kernel)

def box30300_11_gram67 : Tree 12 := .split 16 0xa2655042a6b1ba6142b67465b265b594b194b286b4658265b16581658564a654 4 5 (108278650384590) box30300_11_gram68 box30300_11_gram69
private theorem box30300_11_gram67_checked : box30300_11_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram67_run box30300_11_gram67_left_eq box30300_11_gram67_right_eq box30300_11_gram68_checked box30300_11_gram69_checked

def box30300_11_gram63 : Tree 12 := .split 3 0x2194a2549154 5 6 (76190932386090) box30300_11_gram64 box30300_11_gram67
private theorem box30300_11_gram63_checked : box30300_11_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram63_run box30300_11_gram63_left_eq box30300_11_gram63_right_eq box30300_11_gram64_checked box30300_11_gram67_checked

def box30300_11_gram55 : Tree 12 := .split 0 0x0 4 5 (102759805052624) box30300_11_gram56 box30300_11_gram63
theorem box30300_11_gram55_checked : box30300_11_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram55_run box30300_11_gram55_left_eq box30300_11_gram55_right_eq box30300_11_gram56_checked box30300_11_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
