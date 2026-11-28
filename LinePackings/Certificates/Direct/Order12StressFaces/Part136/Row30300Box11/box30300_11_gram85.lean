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
private def box30300_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165))).map Grid.toRows)
private def box30300_11_gram85_run0 : Option (Grid 12) := box30300_11_gram85_run0Rows.map Grid.ofRows
private theorem box30300_11_gram85_run0_eq : (box30300_11_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165)) = box30300_11_gram85_run0 := by decide +kernel

private theorem box30300_11_gram85_run : box30300_11_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165) = box30300_11_gram85_run0 :=
  box30300_11_gram85_run0_eq

private def box30300_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram85_run0 0 0 4 5 (69646733060827) false).map Grid.toRows)
private def box30300_11_gram85_left : Option (Grid 12) := box30300_11_gram85_leftRows.map Grid.ofRows
private theorem box30300_11_gram85_left_eq : splitChild? row30300Orientation.signs box30300_11_gram85_run0 0 0 4 5 (69646733060827) false = box30300_11_gram85_left := by decide +kernel

private def box30300_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram85_run0 0 0 4 5 (69646733060827) true).map Grid.toRows)
private def box30300_11_gram85_right : Option (Grid 12) := box30300_11_gram85_rightRows.map Grid.ofRows
private theorem box30300_11_gram85_right_eq : splitChild? row30300Orientation.signs box30300_11_gram85_run0 0 0 4 5 (69646733060827) true = box30300_11_gram85_right := by decide +kernel

private def box30300_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram85_left.bind (run row30300Orientation.signs 4 0x9541915454919154))).map Grid.toRows)
private def box30300_11_gram86_run0 : Option (Grid 12) := box30300_11_gram86_run0Rows.map Grid.ofRows
private theorem box30300_11_gram86_run0_eq : (box30300_11_gram85_left.bind (run row30300Orientation.signs 4 0x9541915454919154)) = box30300_11_gram86_run0 := by decide +kernel

private theorem box30300_11_gram86_run : box30300_11_gram85_left.bind (run row30300Orientation.signs 4 0x9541915454919154) = box30300_11_gram86_run0 :=
  box30300_11_gram86_run0_eq

def box30300_11_gram86 : Tree 12 := .close 4 0x9541915454919154
private theorem box30300_11_gram86_checked : box30300_11_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram86_run (by decide +kernel)

private def box30300_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram85_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
private def box30300_11_gram87_run0 : Option (Grid 12) := box30300_11_gram87_run0Rows.map Grid.ofRows
private theorem box30300_11_gram87_run0_eq : (box30300_11_gram85_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_11_gram87_run0 := by decide +kernel

private theorem box30300_11_gram87_run : box30300_11_gram85_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_11_gram87_run0 :=
  box30300_11_gram87_run0_eq

private def box30300_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram87_run0 0 0 5 6 (130184573133427) false).map Grid.toRows)
private def box30300_11_gram87_left : Option (Grid 12) := box30300_11_gram87_leftRows.map Grid.ofRows
private theorem box30300_11_gram87_left_eq : splitChild? row30300Orientation.signs box30300_11_gram87_run0 0 0 5 6 (130184573133427) false = box30300_11_gram87_left := by decide +kernel

private def box30300_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram87_run0 0 0 5 6 (130184573133427) true).map Grid.toRows)
private def box30300_11_gram87_right : Option (Grid 12) := box30300_11_gram87_rightRows.map Grid.ofRows
private theorem box30300_11_gram87_right_eq : splitChild? row30300Orientation.signs box30300_11_gram87_run0 0 0 5 6 (130184573133427) true = box30300_11_gram87_right := by decide +kernel

private def box30300_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram87_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_11_gram88_run0 : Option (Grid 12) := box30300_11_gram88_run0Rows.map Grid.ofRows
private theorem box30300_11_gram88_run0_eq : (box30300_11_gram87_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_11_gram88_run0 := by decide +kernel

private theorem box30300_11_gram88_run : box30300_11_gram87_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_11_gram88_run0 :=
  box30300_11_gram88_run0_eq

private def box30300_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram88_run0 0 0 4 5 (88724692157461) false).map Grid.toRows)
private def box30300_11_gram88_left : Option (Grid 12) := box30300_11_gram88_leftRows.map Grid.ofRows
private theorem box30300_11_gram88_left_eq : splitChild? row30300Orientation.signs box30300_11_gram88_run0 0 0 4 5 (88724692157461) false = box30300_11_gram88_left := by decide +kernel

private def box30300_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram88_run0 0 0 4 5 (88724692157461) true).map Grid.toRows)
private def box30300_11_gram88_right : Option (Grid 12) := box30300_11_gram88_rightRows.map Grid.ofRows
private theorem box30300_11_gram88_right_eq : splitChild? row30300Orientation.signs box30300_11_gram88_run0 0 0 4 5 (88724692157461) true = box30300_11_gram88_right := by decide +kernel

private def box30300_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram88_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_11_gram89_run0 : Option (Grid 12) := box30300_11_gram89_run0Rows.map Grid.ofRows
private theorem box30300_11_gram89_run0_eq : (box30300_11_gram88_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_11_gram89_run0 := by decide +kernel

private theorem box30300_11_gram89_run : box30300_11_gram88_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_11_gram89_run0 :=
  box30300_11_gram89_run0_eq

private def box30300_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram89_run0 0 0 5 6 (118396241354056) false).map Grid.toRows)
private def box30300_11_gram89_left : Option (Grid 12) := box30300_11_gram89_leftRows.map Grid.ofRows
private theorem box30300_11_gram89_left_eq : splitChild? row30300Orientation.signs box30300_11_gram89_run0 0 0 5 6 (118396241354056) false = box30300_11_gram89_left := by decide +kernel

private def box30300_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram89_run0 0 0 5 6 (118396241354056) true).map Grid.toRows)
private def box30300_11_gram89_right : Option (Grid 12) := box30300_11_gram89_rightRows.map Grid.ofRows
private theorem box30300_11_gram89_right_eq : splitChild? row30300Orientation.signs box30300_11_gram89_run0 0 0 5 6 (118396241354056) true = box30300_11_gram89_right := by decide +kernel

private theorem box30300_11_gram90_run : box30300_11_gram89_left.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram89_left :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram89_left

private def box30300_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram89_left 0 0 4 5 (79185712609144) false).map Grid.toRows)
private def box30300_11_gram90_left : Option (Grid 12) := box30300_11_gram90_leftRows.map Grid.ofRows
private theorem box30300_11_gram90_left_eq : splitChild? row30300Orientation.signs box30300_11_gram89_left 0 0 4 5 (79185712609144) false = box30300_11_gram90_left := by decide +kernel

private def box30300_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram89_left 0 0 4 5 (79185712609144) true).map Grid.toRows)
private def box30300_11_gram90_right : Option (Grid 12) := box30300_11_gram90_rightRows.map Grid.ofRows
private theorem box30300_11_gram90_right_eq : splitChild? row30300Orientation.signs box30300_11_gram89_left 0 0 4 5 (79185712609144) true = box30300_11_gram90_right := by decide +kernel

private def box30300_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram90_left.bind (run row30300Orientation.signs 7 0x6184605250618196965491548154))).map Grid.toRows)
private def box30300_11_gram91_run0 : Option (Grid 12) := box30300_11_gram91_run0Rows.map Grid.ofRows
private theorem box30300_11_gram91_run0_eq : (box30300_11_gram90_left.bind (run row30300Orientation.signs 7 0x6184605250618196965491548154)) = box30300_11_gram91_run0 := by decide +kernel

private theorem box30300_11_gram91_run : box30300_11_gram90_left.bind (run row30300Orientation.signs 7 0x6184605250618196965491548154) = box30300_11_gram91_run0 :=
  box30300_11_gram91_run0_eq

private def box30300_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram91_run0 0 0 5 6 (112502075464371) false).map Grid.toRows)
private def box30300_11_gram91_left : Option (Grid 12) := box30300_11_gram91_leftRows.map Grid.ofRows
private theorem box30300_11_gram91_left_eq : splitChild? row30300Orientation.signs box30300_11_gram91_run0 0 0 5 6 (112502075464371) false = box30300_11_gram91_left := by decide +kernel

private def box30300_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram91_run0 0 0 5 6 (112502075464371) true).map Grid.toRows)
private def box30300_11_gram91_right : Option (Grid 12) := box30300_11_gram91_rightRows.map Grid.ofRows
private theorem box30300_11_gram91_right_eq : splitChild? row30300Orientation.signs box30300_11_gram91_run0 0 0 5 6 (112502075464371) true = box30300_11_gram91_right := by decide +kernel

private def box30300_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram91_left.bind (run row30300Orientation.signs 32 0xa583856353626352a342a432321063a843863165a653438253626352321063a8a3654365316553615320312053a832a8a265a36150213160a68582654265216585646154))).map Grid.toRows)
private def box30300_11_gram92_run0 : Option (Grid 12) := box30300_11_gram92_run0Rows.map Grid.ofRows
private theorem box30300_11_gram92_run0_eq : (box30300_11_gram91_left.bind (run row30300Orientation.signs 32 0xa583856353626352a342a432321063a843863165a653438253626352321063a8a3654365316553615320312053a832a8a265a36150213160a68582654265216585646154)) = box30300_11_gram92_run0 := by decide +kernel

private def box30300_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram92_run0.bind (run row30300Orientation.signs 2 0xa5838563))).map Grid.toRows)
private def box30300_11_gram92_run32 : Option (Grid 12) := box30300_11_gram92_run32Rows.map Grid.ofRows
private theorem box30300_11_gram92_run32_eq : (box30300_11_gram92_run0.bind (run row30300Orientation.signs 2 0xa5838563)) = box30300_11_gram92_run32 := by decide +kernel

private theorem box30300_11_gram92_run : box30300_11_gram91_left.bind (run row30300Orientation.signs 34 0xa583856353626352a342a432321063a843863165a653438253626352321063a8a3654365316553615320312053a832a8a265a36150213160a68582654265216585646154) = box30300_11_gram92_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xa583856353626352a342a432321063a843863165a653438253626352321063a8a3654365316553615320312053a832a8a265a36150213160a68582654265216585646154 box30300_11_gram92_run0_eq (box30300_11_gram92_run32_eq)

def box30300_11_gram92 : Tree 12 := .close 34 0xa583856353626352a342a432321063a843863165a653438253626352321063a8a3654365316553615320312053a832a8a265a36150213160a68582654265216585646154
private theorem box30300_11_gram92_checked : box30300_11_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram91_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram92_run (by decide +kernel)

private def box30300_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram91_right.bind (run row30300Orientation.signs 22 0x97b56052a6b1b56150615398a195b194a95461549361316093b8a986b465619498648564a654965460525061))).map Grid.toRows)
private def box30300_11_gram93_run0 : Option (Grid 12) := box30300_11_gram93_run0Rows.map Grid.ofRows
private theorem box30300_11_gram93_run0_eq : (box30300_11_gram91_right.bind (run row30300Orientation.signs 22 0x97b56052a6b1b56150615398a195b194a95461549361316093b8a986b465619498648564a654965460525061)) = box30300_11_gram93_run0 := by decide +kernel

private theorem box30300_11_gram93_run : box30300_11_gram91_right.bind (run row30300Orientation.signs 22 0x97b56052a6b1b56150615398a195b194a95461549361316093b8a986b465619498648564a654965460525061) = box30300_11_gram93_run0 :=
  box30300_11_gram93_run0_eq

private def box30300_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram93_run0 0 0 4 5 (74416222834985) false).map Grid.toRows)
private def box30300_11_gram93_left : Option (Grid 12) := box30300_11_gram93_leftRows.map Grid.ofRows
private theorem box30300_11_gram93_left_eq : splitChild? row30300Orientation.signs box30300_11_gram93_run0 0 0 4 5 (74416222834985) false = box30300_11_gram93_left := by decide +kernel

private def box30300_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram93_run0 0 0 4 5 (74416222834985) true).map Grid.toRows)
private def box30300_11_gram93_right : Option (Grid 12) := box30300_11_gram93_rightRows.map Grid.ofRows
private theorem box30300_11_gram93_right_eq : splitChild? row30300Orientation.signs box30300_11_gram93_run0 0 0 4 5 (74416222834985) true = box30300_11_gram93_right := by decide +kernel

private def box30300_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram93_left.bind (run row30300Orientation.signs 32 0x93b7b3a79732ba61b361a36193619251a6313120321072a832a893b7b3a772b631a6b286a195ba85a985a685b385a2858265216598648564a9549654a25491546154a36153613160))).map Grid.toRows)
private def box30300_11_gram94_run0 : Option (Grid 12) := box30300_11_gram94_run0Rows.map Grid.ofRows
private theorem box30300_11_gram94_run0_eq : (box30300_11_gram93_left.bind (run row30300Orientation.signs 32 0x93b7b3a79732ba61b361a36193619251a6313120321072a832a893b7b3a772b631a6b286a195ba85a985a685b385a2858265216598648564a9549654a25491546154a36153613160)) = box30300_11_gram94_run0 := by decide +kernel

private def box30300_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram94_run0.bind (run row30300Orientation.signs 4 0x93b7b3a79732ba61))).map Grid.toRows)
private def box30300_11_gram94_run32 : Option (Grid 12) := box30300_11_gram94_run32Rows.map Grid.ofRows
private theorem box30300_11_gram94_run32_eq : (box30300_11_gram94_run0.bind (run row30300Orientation.signs 4 0x93b7b3a79732ba61)) = box30300_11_gram94_run32 := by decide +kernel

private theorem box30300_11_gram94_run : box30300_11_gram93_left.bind (run row30300Orientation.signs 36 0x93b7b3a79732ba61b361a36193619251a6313120321072a832a893b7b3a772b631a6b286a195ba85a985a685b385a2858265216598648564a9549654a25491546154a36153613160) = box30300_11_gram94_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x93b7b3a79732ba61b361a36193619251a6313120321072a832a893b7b3a772b631a6b286a195ba85a985a685b385a2858265216598648564a9549654a25491546154a36153613160 box30300_11_gram94_run0_eq (box30300_11_gram94_run32_eq)

def box30300_11_gram94 : Tree 12 := .close 36 0x93b7b3a79732ba61b361a36193619251a6313120321072a832a893b7b3a772b631a6b286a195ba85a985a685b385a2858265216598648564a9549654a25491546154a36153613160
private theorem box30300_11_gram94_checked : box30300_11_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram94_run (by decide +kernel)

private def box30300_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram93_right.bind (run row30300Orientation.signs 32 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a26575a4b59492548154936153619061316075ba63a853a8b586a195a685ba65b865b465746582654265216598648564a954a6549654915461546052a36150613160))).map Grid.toRows)
private def box30300_11_gram95_run0 : Option (Grid 12) := box30300_11_gram95_run0Rows.map Grid.ofRows
private theorem box30300_11_gram95_run0_eq : (box30300_11_gram93_right.bind (run row30300Orientation.signs 32 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a26575a4b59492548154936153619061316075ba63a853a8b586a195a685ba65b865b465746582654265216598648564a954a6549654915461546052a36150613160)) = box30300_11_gram95_run0 := by decide +kernel

private def box30300_11_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram95_run0.bind (run row30300Orientation.signs 22 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a265))).map Grid.toRows)
private def box30300_11_gram95_run32 : Option (Grid 12) := box30300_11_gram95_run32Rows.map Grid.ofRows
private theorem box30300_11_gram95_run32_eq : (box30300_11_gram95_run0.bind (run row30300Orientation.signs 22 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a265)) = box30300_11_gram95_run32 := by decide +kernel

private theorem box30300_11_gram95_run : box30300_11_gram93_right.bind (run row30300Orientation.signs 54 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a26575a4b59492548154936153619061316075ba63a853a8b586a195a685ba65b865b465746582654265216598648564a954a6549654915461546052a36150613160) = box30300_11_gram95_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a26575a4b59492548154936153619061316075ba63a853a8b586a195a685ba65b865b465746582654265216598648564a954a6549654915461546052a36150613160 box30300_11_gram95_run0_eq (box30300_11_gram95_run32_eq)

def box30300_11_gram95 : Tree 12 := .close 54 0xa9739763a9535362973276a16391a36193613290312072a863983298319893b7b3a797b571a5b385a365a26575a4b59492548154936153619061316075ba63a853a8b586a195a685ba65b865b465746582654265216598648564a954a6549654915461546052a36150613160
private theorem box30300_11_gram95_checked : box30300_11_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram95_run (by decide +kernel)

def box30300_11_gram93 : Tree 12 := .split 22 0x97b56052a6b1b56150615398a195b194a95461549361316093b8a986b465619498648564a654965460525061 4 5 (74416222834985) box30300_11_gram94 box30300_11_gram95
private theorem box30300_11_gram93_checked : box30300_11_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram93_run box30300_11_gram93_left_eq box30300_11_gram93_right_eq box30300_11_gram94_checked box30300_11_gram95_checked

def box30300_11_gram91 : Tree 12 := .split 7 0x6184605250618196965491548154 5 6 (112502075464371) box30300_11_gram92 box30300_11_gram93
private theorem box30300_11_gram91_checked : box30300_11_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram91_run box30300_11_gram91_left_eq box30300_11_gram91_right_eq box30300_11_gram92_checked box30300_11_gram93_checked

private def box30300_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram90_right.bind (run row30300Orientation.signs 21 0x93613160a6b896b893b8b594b1946184b864605250618196b286b46582658564a6549654a25491548154))).map Grid.toRows)
private def box30300_11_gram96_run0 : Option (Grid 12) := box30300_11_gram96_run0Rows.map Grid.ofRows
private theorem box30300_11_gram96_run0_eq : (box30300_11_gram90_right.bind (run row30300Orientation.signs 21 0x93613160a6b896b893b8b594b1946184b864605250618196b286b46582658564a6549654a25491548154)) = box30300_11_gram96_run0 := by decide +kernel

private theorem box30300_11_gram96_run : box30300_11_gram90_right.bind (run row30300Orientation.signs 21 0x93613160a6b896b893b8b594b1946184b864605250618196b286b46582658564a6549654a25491548154) = box30300_11_gram96_run0 :=
  box30300_11_gram96_run0_eq

private def box30300_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram96_run0 0 0 5 6 (112502075464371) false).map Grid.toRows)
private def box30300_11_gram96_left : Option (Grid 12) := box30300_11_gram96_leftRows.map Grid.ofRows
private theorem box30300_11_gram96_left_eq : splitChild? row30300Orientation.signs box30300_11_gram96_run0 0 0 5 6 (112502075464371) false = box30300_11_gram96_left := by decide +kernel

private def box30300_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram96_run0 0 0 5 6 (112502075464371) true).map Grid.toRows)
private def box30300_11_gram96_right : Option (Grid 12) := box30300_11_gram96_rightRows.map Grid.ofRows
private theorem box30300_11_gram96_right_eq : splitChild? row30300Orientation.signs box30300_11_gram96_run0 0 0 5 6 (112502075464371) true = box30300_11_gram96_right := by decide +kernel

private def box30300_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram96_left.bind (run row30300Orientation.signs 24 0x746575a4a36175baa6b1ba613160a195746575a4a9546052a9425061746575a461849254815442b67465b265a2658564))).map Grid.toRows)
private def box30300_11_gram97_run0 : Option (Grid 12) := box30300_11_gram97_run0Rows.map Grid.ofRows
private theorem box30300_11_gram97_run0_eq : (box30300_11_gram96_left.bind (run row30300Orientation.signs 24 0x746575a4a36175baa6b1ba613160a195746575a4a9546052a9425061746575a461849254815442b67465b265a2658564)) = box30300_11_gram97_run0 := by decide +kernel

private theorem box30300_11_gram97_run : box30300_11_gram96_left.bind (run row30300Orientation.signs 24 0x746575a4a36175baa6b1ba613160a195746575a4a9546052a9425061746575a461849254815442b67465b265a2658564) = box30300_11_gram97_run0 :=
  box30300_11_gram97_run0_eq

private def box30300_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram97_run0 0 0 4 5 (83955202383302) false).map Grid.toRows)
private def box30300_11_gram97_left : Option (Grid 12) := box30300_11_gram97_leftRows.map Grid.ofRows
private theorem box30300_11_gram97_left_eq : splitChild? row30300Orientation.signs box30300_11_gram97_run0 0 0 4 5 (83955202383302) false = box30300_11_gram97_left := by decide +kernel

private def box30300_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram97_run0 0 0 4 5 (83955202383302) true).map Grid.toRows)
private def box30300_11_gram97_right : Option (Grid 12) := box30300_11_gram97_rightRows.map Grid.ofRows
private theorem box30300_11_gram97_right_eq : splitChild? row30300Orientation.signs box30300_11_gram97_run0 0 0 4 5 (83955202383302) true = box30300_11_gram97_right := by decide +kernel

private def box30300_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram97_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5a265316592548154b361a361316075ba87b953a85398a195a685826542652165b594b19498648564965491546154))).map Grid.toRows)
private def box30300_11_gram98_run0 : Option (Grid 12) := box30300_11_gram98_run0Rows.map Grid.ofRows
private theorem box30300_11_gram98_run0_eq : (box30300_11_gram97_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5a265316592548154b361a361316075ba87b953a85398a195a685826542652165b594b19498648564965491546154)) = box30300_11_gram98_run0 := by decide +kernel

private def box30300_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram98_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b385a3655362973293613160))).map Grid.toRows)
private def box30300_11_gram98_run32 : Option (Grid 12) := box30300_11_gram98_run32Rows.map Grid.ofRows
private theorem box30300_11_gram98_run32_eq : (box30300_11_gram98_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b385a3655362973293613160)) = box30300_11_gram98_run32 := by decide +kernel

private theorem box30300_11_gram98_run : box30300_11_gram97_left.bind (run row30300Orientation.signs 43 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5a265316592548154b361a361316075ba87b953a85398a195a685826542652165b594b19498648564965491546154) = box30300_11_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5a265316592548154b361a361316075ba87b953a85398a195a685826542652165b594b19498648564965491546154 box30300_11_gram98_run0_eq (box30300_11_gram98_run32_eq)

def box30300_11_gram98 : Tree 12 := .close 43 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5a265316592548154b361a361316075ba87b953a85398a195a685826542652165b594b19498648564965491546154
private theorem box30300_11_gram98_checked : box30300_11_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram98_run (by decide +kernel)

private def box30300_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram97_right.bind (run row30300Orientation.signs 32 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052a6b176a1ba61b361a3619361906150619051316075ba63a842b6b586b28671a5a195ba65b4657465b265826575a4b594b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_11_gram99_run0 : Option (Grid 12) := box30300_11_gram99_run0Rows.map Grid.ofRows
private theorem box30300_11_gram99_run0_eq : (box30300_11_gram97_right.bind (run row30300Orientation.signs 32 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052a6b176a1ba61b361a3619361906150619051316075ba63a842b6b586b28671a5a195ba65b4657465b265826575a4b594b19498648564a954a654965491546154)) = box30300_11_gram99_run0 := by decide +kernel

private def box30300_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram99_run0.bind (run row30300Orientation.signs 32 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052))).map Grid.toRows)
private def box30300_11_gram99_run32 : Option (Grid 12) := box30300_11_gram99_run32Rows.map Grid.ofRows
private theorem box30300_11_gram99_run32_eq : (box30300_11_gram99_run0.bind (run row30300Orientation.signs 32 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052)) = box30300_11_gram99_run32 := by decide +kernel

private def box30300_11_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram99_run32.bind (run row30300Orientation.signs 26 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a4))).map Grid.toRows)
private def box30300_11_gram99_run64 : Option (Grid 12) := box30300_11_gram99_run64Rows.map Grid.ofRows
private theorem box30300_11_gram99_run64_eq : (box30300_11_gram99_run32.bind (run row30300Orientation.signs 26 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a4)) = box30300_11_gram99_run64 := by decide +kernel

private theorem box30300_11_gram99_run : box30300_11_gram97_right.bind (run row30300Orientation.signs 90 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052a6b176a1ba61b361a3619361906150619051316075ba63a842b6b586b28671a5a195ba65b4657465b265826575a4b594b19498648564a954a654965491546154) = box30300_11_gram99_run64 :=
  run_from_eq row30300Orientation.signs 32 58 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052a6b176a1ba61b361a3619361906150619051316075ba63a842b6b586b28671a5a195ba65b4657465b265826575a4b594b19498648564a954a654965491546154 box30300_11_gram99_run0_eq (run_from_eq row30300Orientation.signs 32 26 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052 box30300_11_gram99_run32_eq (box30300_11_gram99_run64_eq))

def box30300_11_gram99 : Tree 12 := .close 90 0x93a5a395a97397635362a34276b19361713071203120321063a853983298319893b731967096b37697b5b3854385a26575a472a49254708353626052a6b176a1906150615021329075ba87b963a853a893b772b642b68096b37697b571a57465b265216575a4b594b19461849254815443926052a6b176a1ba61b361a3619361906150619051316075ba63a842b6b586b28671a5a195ba65b4657465b265826575a4b594b19498648564a954a654965491546154
private theorem box30300_11_gram99_checked : box30300_11_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram99_run (by decide +kernel)

def box30300_11_gram97 : Tree 12 := .split 24 0x746575a4a36175baa6b1ba613160a195746575a4a9546052a9425061746575a461849254815442b67465b265a2658564 4 5 (83955202383302) box30300_11_gram98 box30300_11_gram99
private theorem box30300_11_gram97_checked : box30300_11_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram97_run box30300_11_gram97_left_eq box30300_11_gram97_right_eq box30300_11_gram98_checked box30300_11_gram99_checked

private def box30300_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram96_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a46184b864a954925481545361906190515360316075baa6b896b863a853a8539885b642b6b586a376a9b5a6b5b865b4657465b265b5648564a654965460525061))).map Grid.toRows)
private def box30300_11_gram100_run0 : Option (Grid 12) := box30300_11_gram100_run0Rows.map Grid.ofRows
private theorem box30300_11_gram100_run0_eq : (box30300_11_gram96_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a46184b864a954925481545361906190515360316075baa6b896b863a853a8539885b642b6b586a376a9b5a6b5b865b4657465b265b5648564a654965460525061)) = box30300_11_gram100_run0 := by decide +kernel

private def box30300_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram100_run0.bind (run row30300Orientation.signs 22 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a4))).map Grid.toRows)
private def box30300_11_gram100_run32 : Option (Grid 12) := box30300_11_gram100_run32Rows.map Grid.ofRows
private theorem box30300_11_gram100_run32_eq : (box30300_11_gram100_run0.bind (run row30300Orientation.signs 22 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a4)) = box30300_11_gram100_run32 := by decide +kernel

private theorem box30300_11_gram100_run : box30300_11_gram96_right.bind (run row30300Orientation.signs 54 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a46184b864a954925481545361906190515360316075baa6b896b863a853a8539885b642b6b586a376a9b5a6b5b865b4657465b265b5648564a654965460525061) = box30300_11_gram100_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a46184b864a954925481545361906190515360316075baa6b896b863a853a8539885b642b6b586a376a9b5a6b5b865b4657465b265b5648564a654965460525061 box30300_11_gram100_run0_eq (box30300_11_gram100_run32_eq)

def box30300_11_gram100 : Tree 12 := .close 54 0x93b7b3a7b385a3659763536276a1936132909360316063a853a893b7ba8697b571a5a195a685b385a36575a46184b864a954925481545361906190515360316075baa6b896b863a853a8539885b642b6b586a376a9b5a6b5b865b4657465b265b5648564a654965460525061
private theorem box30300_11_gram100_checked : box30300_11_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram100_run (by decide +kernel)

def box30300_11_gram96 : Tree 12 := .split 21 0x93613160a6b896b893b8b594b1946184b864605250618196b286b46582658564a6549654a25491548154 5 6 (112502075464371) box30300_11_gram97 box30300_11_gram100
private theorem box30300_11_gram96_checked : box30300_11_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram96_run box30300_11_gram96_left_eq box30300_11_gram96_right_eq box30300_11_gram97_checked box30300_11_gram100_checked

def box30300_11_gram90 : Tree 12 := .split 0 0x0 4 5 (79185712609144) box30300_11_gram91 box30300_11_gram96
private theorem box30300_11_gram90_checked : box30300_11_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram90_run box30300_11_gram90_left_eq box30300_11_gram90_right_eq box30300_11_gram91_checked box30300_11_gram96_checked

private def box30300_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram89_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361906150619051316075ba96b8ba86b586548674b576a5a685b1946184b8649864815475ba93b853a885b68196b586a376b465b165ba648564a654965460525061))).map Grid.toRows)
private def box30300_11_gram101_run0 : Option (Grid 12) := box30300_11_gram101_run0Rows.map Grid.ofRows
private theorem box30300_11_gram101_run0_eq : (box30300_11_gram89_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361906150619051316075ba96b8ba86b586548674b576a5a685b1946184b8649864815475ba93b853a885b68196b586a376b465b165ba648564a654965460525061)) = box30300_11_gram101_run0 := by decide +kernel

private def box30300_11_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram101_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361))).map Grid.toRows)
private def box30300_11_gram101_run32 : Option (Grid 12) := box30300_11_gram101_run32Rows.map Grid.ofRows
private theorem box30300_11_gram101_run32_eq : (box30300_11_gram101_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361)) = box30300_11_gram101_run32 := by decide +kernel

private def box30300_11_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram101_run32.bind (run row30300Orientation.signs 23 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a95471837083))).map Grid.toRows)
private def box30300_11_gram101_run64 : Option (Grid 12) := box30300_11_gram101_run64Rows.map Grid.ofRows
private theorem box30300_11_gram101_run64_eq : (box30300_11_gram101_run32.bind (run row30300Orientation.signs 23 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a95471837083)) = box30300_11_gram101_run64 := by decide +kernel

private theorem box30300_11_gram101_run : box30300_11_gram89_right.bind (run row30300Orientation.signs 87 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361906150619051316075ba96b8ba86b586548674b576a5a685b1946184b8649864815475ba93b853a885b68196b586a376b465b165ba648564a654965460525061) = box30300_11_gram101_run64 :=
  run_from_eq row30300Orientation.signs 32 55 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361906150619051316075ba96b8ba86b586548674b576a5a685b1946184b8649864815475ba93b853a885b68196b586a376b465b165ba648564a654965460525061 box30300_11_gram101_run0_eq (run_from_eq row30300Orientation.signs 32 23 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361 box30300_11_gram101_run32_eq (box30300_11_gram101_run64_eq))

def box30300_11_gram101 : Tree 12 := .close 87 0x93b7b3a7b385a3659763536276b1936132909760316093b797b531b576a571a5a195b36575a46184a954718370839063b561b3615360316075ba87b996b863a853a8539893b7819680967096a98697b574b5b36575a46184986485649654915481546052ba61b561b361a3619361906150619051316075ba96b8ba86b586548674b576a5a685b1946184b8649864815475ba93b853a885b68196b586a376b465b165ba648564a654965460525061
private theorem box30300_11_gram101_checked : box30300_11_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram101_run (by decide +kernel)

def box30300_11_gram89 : Tree 12 := .split 2 0x21949154 5 6 (118396241354056) box30300_11_gram90 box30300_11_gram101
private theorem box30300_11_gram89_checked : box30300_11_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram89_run box30300_11_gram89_left_eq box30300_11_gram89_right_eq box30300_11_gram90_checked box30300_11_gram101_checked

private def box30300_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram88_right.bind (run row30300Orientation.signs 32 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a853a88196ba8697b581b5746575a4b594b1946184b8646052506175baa6b896b893b88196ba86b5865486a376b865b46574659864b5648564a654965491548154))).map Grid.toRows)
private def box30300_11_gram102_run0 : Option (Grid 12) := box30300_11_gram102_run0Rows.map Grid.ofRows
private theorem box30300_11_gram102_run0_eq : (box30300_11_gram88_right.bind (run row30300Orientation.signs 32 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a853a88196ba8697b581b5746575a4b594b1946184b8646052506175baa6b896b893b88196ba86b5865486a376b865b46574659864b5648564a654965491548154)) = box30300_11_gram102_run0 := by decide +kernel

private def box30300_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram102_run0.bind (run row30300Orientation.signs 32 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a8))).map Grid.toRows)
private def box30300_11_gram102_run32 : Option (Grid 12) := box30300_11_gram102_run32Rows.map Grid.ofRows
private theorem box30300_11_gram102_run32_eq : (box30300_11_gram102_run0.bind (run row30300Orientation.signs 32 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a8)) = box30300_11_gram102_run32 := by decide +kernel

private def box30300_11_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram102_run32.bind (run row30300Orientation.signs 18 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b376))).map Grid.toRows)
private def box30300_11_gram102_run64 : Option (Grid 12) := box30300_11_gram102_run64Rows.map Grid.ofRows
private theorem box30300_11_gram102_run64_eq : (box30300_11_gram102_run32.bind (run row30300Orientation.signs 18 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b376)) = box30300_11_gram102_run64 := by decide +kernel

private theorem box30300_11_gram102_run : box30300_11_gram88_right.bind (run row30300Orientation.signs 82 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a853a88196ba8697b581b5746575a4b594b1946184b8646052506175baa6b896b893b88196ba86b5865486a376b865b46574659864b5648564a654965491548154) = box30300_11_gram102_run64 :=
  run_from_eq row30300Orientation.signs 32 50 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a853a88196ba8697b581b5746575a4b594b1946184b8646052506175baa6b896b893b88196ba86b5865486a376b865b46574659864b5648564a654965491548154 box30300_11_gram102_run0_eq (run_from_eq row30300Orientation.signs 32 18 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a8 box30300_11_gram102_run32_eq (box30300_11_gram102_run64_eq))

def box30300_11_gram102 : Tree 12 := .close 82 0x539893b7b376b385986476548593758353629361329087b974b996b8539893b73196b3769864965491549763906376a1b36193619061316096b863a893b7548697b5a1b5b38571b475a46184986485646052b36150619051316075ba74b9a6b896b863a853a88196ba8697b581b5746575a4b594b1946184b8646052506175baa6b896b893b88196ba86b5865486a376b865b46574659864b5648564a654965491548154
private theorem box30300_11_gram102_checked : box30300_11_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram102_run (by decide +kernel)

def box30300_11_gram88 : Tree 12 := .split 1 0x5486 4 5 (88724692157461) box30300_11_gram89 box30300_11_gram102
private theorem box30300_11_gram88_checked : box30300_11_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram88_run box30300_11_gram88_left_eq box30300_11_gram88_right_eq box30300_11_gram89_checked box30300_11_gram102_checked

private def box30300_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram87_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_11_gram103_run0 : Option (Grid 12) := box30300_11_gram103_run0Rows.map Grid.ofRows
private theorem box30300_11_gram103_run0_eq : (box30300_11_gram87_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_11_gram103_run0 := by decide +kernel

private theorem box30300_11_gram103_run : box30300_11_gram87_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_11_gram103_run0 :=
  box30300_11_gram103_run0_eq

def box30300_11_gram103 : Tree 12 := .close 1 0xb465
private theorem box30300_11_gram103_checked : box30300_11_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram103_run (by decide +kernel)

def box30300_11_gram87 : Tree 12 := .split 1 0xa654 5 6 (130184573133427) box30300_11_gram88 box30300_11_gram103
private theorem box30300_11_gram87_checked : box30300_11_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram87_run box30300_11_gram87_left_eq box30300_11_gram87_right_eq box30300_11_gram88_checked box30300_11_gram103_checked

def box30300_11_gram85 : Tree 12 := .split 2 0x85b6b165 4 5 (69646733060827) box30300_11_gram86 box30300_11_gram87
theorem box30300_11_gram85_checked : box30300_11_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram85_run box30300_11_gram85_left_eq box30300_11_gram85_right_eq box30300_11_gram86_checked box30300_11_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
