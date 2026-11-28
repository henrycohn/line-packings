module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061))).map Grid.toRows)
private def box30300_9_gram75_run0 : Option (Grid 12) := box30300_9_gram75_run0Rows.map Grid.ofRows
private theorem box30300_9_gram75_run0_eq : (box30300_9_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061)) = box30300_9_gram75_run0 := by decide +kernel

private theorem box30300_9_gram75_run : box30300_9_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061) = box30300_9_gram75_run0 :=
  box30300_9_gram75_run0_eq

private def box30300_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram75_run0 0 0 4 5 (68935965046019) false).map Grid.toRows)
private def box30300_9_gram75_left : Option (Grid 12) := box30300_9_gram75_leftRows.map Grid.ofRows
private theorem box30300_9_gram75_left_eq : splitChild? row30300Orientation.signs box30300_9_gram75_run0 0 0 4 5 (68935965046019) false = box30300_9_gram75_left := by decide +kernel

private def box30300_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram75_run0 0 0 4 5 (68935965046019) true).map Grid.toRows)
private def box30300_9_gram75_right : Option (Grid 12) := box30300_9_gram75_rightRows.map Grid.ofRows
private theorem box30300_9_gram75_right_eq : splitChild? row30300Orientation.signs box30300_9_gram75_run0 0 0 4 5 (68935965046019) true = box30300_9_gram75_right := by decide +kernel

private def box30300_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram75_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154))).map Grid.toRows)
private def box30300_9_gram76_run0 : Option (Grid 12) := box30300_9_gram76_run0Rows.map Grid.ofRows
private theorem box30300_9_gram76_run0_eq : (box30300_9_gram75_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154)) = box30300_9_gram76_run0 := by decide +kernel

private theorem box30300_9_gram76_run : box30300_9_gram75_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491915454919154) = box30300_9_gram76_run0 :=
  box30300_9_gram76_run0_eq

def box30300_9_gram76 : Tree 12 := .close 9 0x915454919154549191545491915454919154
private theorem box30300_9_gram76_checked : box30300_9_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram76_run (by decide +kernel)

private def box30300_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram75_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
private def box30300_9_gram77_run0 : Option (Grid 12) := box30300_9_gram77_run0Rows.map Grid.ofRows
private theorem box30300_9_gram77_run0_eq : (box30300_9_gram75_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_9_gram77_run0 := by decide +kernel

private theorem box30300_9_gram77_run : box30300_9_gram75_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_9_gram77_run0 :=
  box30300_9_gram77_run0_eq

private def box30300_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram77_run0 0 0 5 6 (132511453716001) false).map Grid.toRows)
private def box30300_9_gram77_left : Option (Grid 12) := box30300_9_gram77_leftRows.map Grid.ofRows
private theorem box30300_9_gram77_left_eq : splitChild? row30300Orientation.signs box30300_9_gram77_run0 0 0 5 6 (132511453716001) false = box30300_9_gram77_left := by decide +kernel

private def box30300_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram77_run0 0 0 5 6 (132511453716001) true).map Grid.toRows)
private def box30300_9_gram77_right : Option (Grid 12) := box30300_9_gram77_rightRows.map Grid.ofRows
private theorem box30300_9_gram77_right_eq : splitChild? row30300Orientation.signs box30300_9_gram77_run0 0 0 5 6 (132511453716001) true = box30300_9_gram77_right := by decide +kernel

private def box30300_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram77_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_9_gram78_run0 : Option (Grid 12) := box30300_9_gram78_run0Rows.map Grid.ofRows
private theorem box30300_9_gram78_run0_eq : (box30300_9_gram77_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_9_gram78_run0 := by decide +kernel

private theorem box30300_9_gram78_run : box30300_9_gram77_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_9_gram78_run0 :=
  box30300_9_gram78_run0_eq

private def box30300_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram78_run0 0 0 4 5 (90191048791596) false).map Grid.toRows)
private def box30300_9_gram78_left : Option (Grid 12) := box30300_9_gram78_leftRows.map Grid.ofRows
private theorem box30300_9_gram78_left_eq : splitChild? row30300Orientation.signs box30300_9_gram78_run0 0 0 4 5 (90191048791596) false = box30300_9_gram78_left := by decide +kernel

private def box30300_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram78_run0 0 0 4 5 (90191048791596) true).map Grid.toRows)
private def box30300_9_gram78_right : Option (Grid 12) := box30300_9_gram78_rightRows.map Grid.ofRows
private theorem box30300_9_gram78_right_eq : splitChild? row30300Orientation.signs box30300_9_gram78_run0 0 0 4 5 (90191048791596) true = box30300_9_gram78_right := by decide +kernel

private def box30300_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram78_left.bind (run row30300Orientation.signs 2 0x2194a254))).map Grid.toRows)
private def box30300_9_gram79_run0 : Option (Grid 12) := box30300_9_gram79_run0Rows.map Grid.ofRows
private theorem box30300_9_gram79_run0_eq : (box30300_9_gram78_left.bind (run row30300Orientation.signs 2 0x2194a254)) = box30300_9_gram79_run0 := by decide +kernel

private theorem box30300_9_gram79_run : box30300_9_gram78_left.bind (run row30300Orientation.signs 2 0x2194a254) = box30300_9_gram79_run0 :=
  box30300_9_gram79_run0_eq

private def box30300_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram79_run0 0 0 5 6 (119404938277621) false).map Grid.toRows)
private def box30300_9_gram79_left : Option (Grid 12) := box30300_9_gram79_leftRows.map Grid.ofRows
private theorem box30300_9_gram79_left_eq : splitChild? row30300Orientation.signs box30300_9_gram79_run0 0 0 5 6 (119404938277621) false = box30300_9_gram79_left := by decide +kernel

private def box30300_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram79_run0 0 0 5 6 (119404938277621) true).map Grid.toRows)
private def box30300_9_gram79_right : Option (Grid 12) := box30300_9_gram79_rightRows.map Grid.ofRows
private theorem box30300_9_gram79_right_eq : splitChild? row30300Orientation.signs box30300_9_gram79_run0 0 0 5 6 (119404938277621) true = box30300_9_gram79_right := by decide +kernel

private theorem box30300_9_gram80_run : box30300_9_gram79_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram79_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram79_left

private def box30300_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram79_left 0 0 4 5 (79563506918807) false).map Grid.toRows)
private def box30300_9_gram80_left : Option (Grid 12) := box30300_9_gram80_leftRows.map Grid.ofRows
private theorem box30300_9_gram80_left_eq : splitChild? row30300Orientation.signs box30300_9_gram79_left 0 0 4 5 (79563506918807) false = box30300_9_gram80_left := by decide +kernel

private def box30300_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram79_left 0 0 4 5 (79563506918807) true).map Grid.toRows)
private def box30300_9_gram80_right : Option (Grid 12) := box30300_9_gram80_rightRows.map Grid.ofRows
private theorem box30300_9_gram80_right_eq : splitChild? row30300Orientation.signs box30300_9_gram79_left 0 0 4 5 (79563506918807) true = box30300_9_gram80_right := by decide +kernel

private def box30300_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram80_left.bind (run row30300Orientation.signs 4 0xa195a954a9419154))).map Grid.toRows)
private def box30300_9_gram81_run0 : Option (Grid 12) := box30300_9_gram81_run0Rows.map Grid.ofRows
private theorem box30300_9_gram81_run0_eq : (box30300_9_gram80_left.bind (run row30300Orientation.signs 4 0xa195a954a9419154)) = box30300_9_gram81_run0 := by decide +kernel

private theorem box30300_9_gram81_run : box30300_9_gram80_left.bind (run row30300Orientation.signs 4 0xa195a954a9419154) = box30300_9_gram81_run0 :=
  box30300_9_gram81_run0_eq

private def box30300_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram81_run0 0 0 5 6 (112851680558431) false).map Grid.toRows)
private def box30300_9_gram81_left : Option (Grid 12) := box30300_9_gram81_leftRows.map Grid.ofRows
private theorem box30300_9_gram81_left_eq : splitChild? row30300Orientation.signs box30300_9_gram81_run0 0 0 5 6 (112851680558431) false = box30300_9_gram81_left := by decide +kernel

private def box30300_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram81_run0 0 0 5 6 (112851680558431) true).map Grid.toRows)
private def box30300_9_gram81_right : Option (Grid 12) := box30300_9_gram81_rightRows.map Grid.ofRows
private theorem box30300_9_gram81_right_eq : splitChild? row30300Orientation.signs box30300_9_gram81_run0 0 0 5 6 (112851680558431) true = box30300_9_gram81_right := by decide +kernel

private def box30300_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram81_left.bind (run row30300Orientation.signs 22 0x856353626352321063a8a36531655360531063a853a86052a36150615021316031a6a685216585646154a652))).map Grid.toRows)
private def box30300_9_gram82_run0 : Option (Grid 12) := box30300_9_gram82_run0Rows.map Grid.ofRows
private theorem box30300_9_gram82_run0_eq : (box30300_9_gram81_left.bind (run row30300Orientation.signs 22 0x856353626352321063a8a36531655360531063a853a86052a36150615021316031a6a685216585646154a652)) = box30300_9_gram82_run0 := by decide +kernel

private theorem box30300_9_gram82_run : box30300_9_gram81_left.bind (run row30300Orientation.signs 22 0x856353626352321063a8a36531655360531063a853a86052a36150615021316031a6a685216585646154a652) = box30300_9_gram82_run0 :=
  box30300_9_gram82_run0_eq

def box30300_9_gram82 : Tree 12 := .close 22 0x856353626352321063a8a36531655360531063a853a86052a36150615021316031a6a685216585646154a652
private theorem box30300_9_gram82_checked : box30300_9_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram81_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram82_run (by decide +kernel)

private def box30300_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram81_right.bind (run row30300Orientation.signs 32 0x60525061605250616052506163a853a86052a6b1b561a3615021316053982165b19461549361316093b8a685b465b1656194ba6498648564a654965460525061))).map Grid.toRows)
private def box30300_9_gram83_run0 : Option (Grid 12) := box30300_9_gram83_run0Rows.map Grid.ofRows
private theorem box30300_9_gram83_run0_eq : (box30300_9_gram81_right.bind (run row30300Orientation.signs 32 0x60525061605250616052506163a853a86052a6b1b561a3615021316053982165b19461549361316093b8a685b465b1656194ba6498648564a654965460525061)) = box30300_9_gram83_run0 := by decide +kernel

private theorem box30300_9_gram83_run : box30300_9_gram81_right.bind (run row30300Orientation.signs 32 0x60525061605250616052506163a853a86052a6b1b561a3615021316053982165b19461549361316093b8a685b465b1656194ba6498648564a654965460525061) = box30300_9_gram83_run0 :=
  box30300_9_gram83_run0_eq

private def box30300_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram83_run0 0 0 4 5 (74249735982413) false).map Grid.toRows)
private def box30300_9_gram83_left : Option (Grid 12) := box30300_9_gram83_leftRows.map Grid.ofRows
private theorem box30300_9_gram83_left_eq : splitChild? row30300Orientation.signs box30300_9_gram83_run0 0 0 4 5 (74249735982413) false = box30300_9_gram83_left := by decide +kernel

private def box30300_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram83_run0 0 0 4 5 (74249735982413) true).map Grid.toRows)
private def box30300_9_gram83_right : Option (Grid 12) := box30300_9_gram83_rightRows.map Grid.ofRows
private theorem box30300_9_gram83_right_eq : splitChild? row30300Orientation.signs box30300_9_gram83_run0 0 0 4 5 (74249735982413) true = box30300_9_gram83_right := by decide +kernel

private def box30300_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram83_left.bind (run row30300Orientation.signs 24 0x653263a132513120321053a832a8a3b731a6a195ba85a985a685b385a2858265216598648564a9549654615453613160))).map Grid.toRows)
private def box30300_9_gram84_run0 : Option (Grid 12) := box30300_9_gram84_run0Rows.map Grid.ofRows
private theorem box30300_9_gram84_run0_eq : (box30300_9_gram83_left.bind (run row30300Orientation.signs 24 0x653263a132513120321053a832a8a3b731a6a195ba85a985a685b385a2858265216598648564a9549654615453613160)) = box30300_9_gram84_run0 := by decide +kernel

private theorem box30300_9_gram84_run : box30300_9_gram83_left.bind (run row30300Orientation.signs 24 0x653263a132513120321053a832a8a3b731a6a195ba85a985a685b385a2858265216598648564a9549654615453613160) = box30300_9_gram84_run0 :=
  box30300_9_gram84_run0_eq

def box30300_9_gram84 : Tree 12 := .close 24 0x653263a132513120321053a832a8a3b731a6a195ba85a985a685b385a2858265216598648564a9549654615453613160
private theorem box30300_9_gram84_checked : box30300_9_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram84_run (by decide +kernel)

private def box30300_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram83_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a265316575a4b5949254a3619361536190619051316075ba63a853a8a195a6854385b4657465436582654265316521659864b5648564a954a654965491546154a3615361))).map Grid.toRows)
private def box30300_9_gram85_run0 : Option (Grid 12) := box30300_9_gram85_run0Rows.map Grid.ofRows
private theorem box30300_9_gram85_run0_eq : (box30300_9_gram83_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a265316575a4b5949254a3619361536190619051316075ba63a853a8a195a6854385b4657465436582654265316521659864b5648564a954a654965491546154a3615361)) = box30300_9_gram85_run0 := by decide +kernel

private def box30300_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram85_run0.bind (run row30300Orientation.signs 23 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a2653165))).map Grid.toRows)
private def box30300_9_gram85_run32 : Option (Grid 12) := box30300_9_gram85_run32Rows.map Grid.ofRows
private theorem box30300_9_gram85_run32_eq : (box30300_9_gram85_run0.bind (run row30300Orientation.signs 23 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a2653165)) = box30300_9_gram85_run32 := by decide +kernel

private theorem box30300_9_gram85_run : box30300_9_gram83_right.bind (run row30300Orientation.signs 55 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a265316575a4b5949254a3619361536190619051316075ba63a853a8a195a6854385b4657465436582654265316521659864b5648564a954a654965491546154a3615361) = box30300_9_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a265316575a4b5949254a3619361536190619051316075ba63a853a8a195a6854385b4657465436582654265316521659864b5648564a954a654965491546154a3615361 box30300_9_gram85_run0_eq (box30300_9_gram85_run32_eq)

def box30300_9_gram85 : Tree 12 := .close 55 0xa9739763a95353626352a342973276a193614351a6313290312072a86398329893b7b3a797b571a5b385a265316575a4b5949254a3619361536190619051316075ba63a853a8a195a6854385b4657465436582654265316521659864b5648564a954a654965491546154a3615361
private theorem box30300_9_gram85_checked : box30300_9_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram85_run (by decide +kernel)

def box30300_9_gram83 : Tree 12 := .split 32 0x60525061605250616052506163a853a86052a6b1b561a3615021316053982165b19461549361316093b8a685b465b1656194ba6498648564a654965460525061 4 5 (74249735982413) box30300_9_gram84 box30300_9_gram85
private theorem box30300_9_gram83_checked : box30300_9_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram83_run box30300_9_gram83_left_eq box30300_9_gram83_right_eq box30300_9_gram84_checked box30300_9_gram85_checked

def box30300_9_gram81 : Tree 12 := .split 4 0xa195a954a9419154 5 6 (112851680558431) box30300_9_gram82 box30300_9_gram83
private theorem box30300_9_gram81_checked : box30300_9_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram81_run box30300_9_gram81_left_eq box30300_9_gram81_right_eq box30300_9_gram82_checked box30300_9_gram83_checked

private def box30300_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram80_right.bind (run row30300Orientation.signs 18 0xa6b893b8b1946184b864986496b88196b586b286b4658265986485649654a25491548154))).map Grid.toRows)
private def box30300_9_gram86_run0 : Option (Grid 12) := box30300_9_gram86_run0Rows.map Grid.ofRows
private theorem box30300_9_gram86_run0_eq : (box30300_9_gram80_right.bind (run row30300Orientation.signs 18 0xa6b893b8b1946184b864986496b88196b586b286b4658265986485649654a25491548154)) = box30300_9_gram86_run0 := by decide +kernel

private theorem box30300_9_gram86_run : box30300_9_gram80_right.bind (run row30300Orientation.signs 18 0xa6b893b8b1946184b864986496b88196b586b286b4658265986485649654a25491548154) = box30300_9_gram86_run0 :=
  box30300_9_gram86_run0_eq

private def box30300_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram86_run0 0 0 5 6 (112851680558431) false).map Grid.toRows)
private def box30300_9_gram86_left : Option (Grid 12) := box30300_9_gram86_leftRows.map Grid.ofRows
private theorem box30300_9_gram86_left_eq : splitChild? row30300Orientation.signs box30300_9_gram86_run0 0 0 5 6 (112851680558431) false = box30300_9_gram86_left := by decide +kernel

private def box30300_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram86_run0 0 0 5 6 (112851680558431) true).map Grid.toRows)
private def box30300_9_gram86_right : Option (Grid 12) := box30300_9_gram86_rightRows.map Grid.ofRows
private theorem box30300_9_gram86_right_eq : splitChild? row30300Orientation.signs box30300_9_gram86_run0 0 0 5 6 (112851680558431) true = box30300_9_gram86_right := by decide +kernel

private def box30300_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram86_left.bind (run row30300Orientation.signs 13 0xa361936131606052a942506161849254815442b6b265a2658564))).map Grid.toRows)
private def box30300_9_gram87_run0 : Option (Grid 12) := box30300_9_gram87_run0Rows.map Grid.ofRows
private theorem box30300_9_gram87_run0_eq : (box30300_9_gram86_left.bind (run row30300Orientation.signs 13 0xa361936131606052a942506161849254815442b6b265a2658564)) = box30300_9_gram87_run0 := by decide +kernel

private theorem box30300_9_gram87_run : box30300_9_gram86_left.bind (run row30300Orientation.signs 13 0xa361936131606052a942506161849254815442b6b265a2658564) = box30300_9_gram87_run0 :=
  box30300_9_gram87_run0_eq

private def box30300_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram87_run0 0 0 4 5 (84877277855201) false).map Grid.toRows)
private def box30300_9_gram87_left : Option (Grid 12) := box30300_9_gram87_leftRows.map Grid.ofRows
private theorem box30300_9_gram87_left_eq : splitChild? row30300Orientation.signs box30300_9_gram87_run0 0 0 4 5 (84877277855201) false = box30300_9_gram87_left := by decide +kernel

private def box30300_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram87_run0 0 0 4 5 (84877277855201) true).map Grid.toRows)
private def box30300_9_gram87_right : Option (Grid 12) := box30300_9_gram87_rightRows.map Grid.ofRows
private theorem box30300_9_gram87_right_eq : splitChild? row30300Orientation.signs box30300_9_gram87_run0 0 0 4 5 (84877277855201) true = box30300_9_gram87_right := by decide +kernel

private def box30300_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram87_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b6b29697b5b385a2653165925481546052ba61a36153615061316053a85398a195a685826542652165b59498648564a954965491546154))).map Grid.toRows)
private def box30300_9_gram88_run0 : Option (Grid 12) := box30300_9_gram88_run0Rows.map Grid.ofRows
private theorem box30300_9_gram88_run0_eq : (box30300_9_gram87_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b6b29697b5b385a2653165925481546052ba61a36153615061316053a85398a195a685826542652165b59498648564a954965491546154)) = box30300_9_gram88_run0 := by decide +kernel

private def box30300_9_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram88_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a8))).map Grid.toRows)
private def box30300_9_gram88_run32 : Option (Grid 12) := box30300_9_gram88_run32Rows.map Grid.ofRows
private theorem box30300_9_gram88_run32_eq : (box30300_9_gram88_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a8)) = box30300_9_gram88_run32 := by decide +kernel

private theorem box30300_9_gram88_run : box30300_9_gram87_left.bind (run row30300Orientation.signs 46 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b6b29697b5b385a2653165925481546052ba61a36153615061316053a85398a195a685826542652165b59498648564a954965491546154) = box30300_9_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b6b29697b5b385a2653165925481546052ba61a36153615061316053a85398a195a685826542652165b59498648564a954965491546154 box30300_9_gram88_run0_eq (box30300_9_gram88_run32_eq)

def box30300_9_gram88 : Tree 12 := .close 46 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b6b29697b5b385a2653165925481546052ba61a36153615061316053a85398a195a685826542652165b59498648564a954965491546154
private theorem box30300_9_gram88_checked : box30300_9_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram88_run (by decide +kernel)

private def box30300_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a36193615361906150619051316075ba96b863a853a8539842b67465b26575a4b594b1946184b864985481546052a6b1ba61a36193615061a195b4657465b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_9_gram89_run0 : Option (Grid 12) := box30300_9_gram89_run0Rows.map Grid.ofRows
private theorem box30300_9_gram89_run0_eq : (box30300_9_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a36193615361906150619051316075ba96b863a853a8539842b67465b26575a4b594b1946184b864985481546052a6b1ba61a36193615061a195b4657465b19461848564a954a654965491548154)) = box30300_9_gram89_run0 := by decide +kernel

private def box30300_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram89_run0.bind (run row30300Orientation.signs 29 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a361936153619061506190513160))).map Grid.toRows)
private def box30300_9_gram89_run32 : Option (Grid 12) := box30300_9_gram89_run32Rows.map Grid.ofRows
private theorem box30300_9_gram89_run32_eq : (box30300_9_gram89_run0.bind (run row30300Orientation.signs 29 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a361936153619061506190513160)) = box30300_9_gram89_run32 := by decide +kernel

private theorem box30300_9_gram89_run : box30300_9_gram87_right.bind (run row30300Orientation.signs 61 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a36193615361906150619051316075ba96b863a853a8539842b67465b26575a4b594b1946184b864985481546052a6b1ba61a36193615061a195b4657465b19461848564a954a654965491548154) = box30300_9_gram89_run32 :=
  run_from_eq row30300Orientation.signs 32 29 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a36193615361906150619051316075ba96b863a853a8539842b67465b26575a4b594b1946184b864985481546052a6b1ba61a36193615061a195b4657465b19461848564a954a654965491548154 box30300_9_gram89_run0_eq (box30300_9_gram89_run32_eq)

def box30300_9_gram89 : Tree 12 := .close 61 0x93b7b3a7a395b3859763536276a193613290316063a8539893b7b3a797b571a5b385316575a492546052a6b1a36193615361906150619051316075ba96b863a853a8539842b67465b26575a4b594b1946184b864985481546052a6b1ba61a36193615061a195b4657465b19461848564a954a654965491548154
private theorem box30300_9_gram89_checked : box30300_9_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram89_run (by decide +kernel)

def box30300_9_gram87 : Tree 12 := .split 13 0xa361936131606052a942506161849254815442b6b265a2658564 4 5 (84877277855201) box30300_9_gram88 box30300_9_gram89
private theorem box30300_9_gram87_checked : box30300_9_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram87_run box30300_9_gram87_left_eq box30300_9_gram87_right_eq box30300_9_gram88_checked box30300_9_gram89_checked

private def box30300_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram86_right.bind (run row30300Orientation.signs 32 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4b1946184b8649864a9548154b361a36193619051316075baa6b896b853a885b6a986b586a376ba65b865b4657465b1659864b5648564a6549654506260525061))).map Grid.toRows)
private def box30300_9_gram90_run0 : Option (Grid 12) := box30300_9_gram90_run0Rows.map Grid.ofRows
private theorem box30300_9_gram90_run0_eq : (box30300_9_gram86_right.bind (run row30300Orientation.signs 32 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4b1946184b8649864a9548154b361a36193619051316075baa6b896b853a885b6a986b586a376ba65b865b4657465b1659864b5648564a6549654506260525061)) = box30300_9_gram90_run0 := by decide +kernel

private def box30300_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram90_run0.bind (run row30300Orientation.signs 32 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4))).map Grid.toRows)
private def box30300_9_gram90_run32 : Option (Grid 12) := box30300_9_gram90_run32Rows.map Grid.ofRows
private theorem box30300_9_gram90_run32_eq : (box30300_9_gram90_run0.bind (run row30300Orientation.signs 32 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4)) = box30300_9_gram90_run32 := by decide +kernel

private def box30300_9_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram90_run32.bind (run row30300Orientation.signs 20 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a265))).map Grid.toRows)
private def box30300_9_gram90_run64 : Option (Grid 12) := box30300_9_gram90_run64Rows.map Grid.ofRows
private theorem box30300_9_gram90_run64_eq : (box30300_9_gram90_run32.bind (run row30300Orientation.signs 20 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a265)) = box30300_9_gram90_run64 := by decide +kernel

private theorem box30300_9_gram90_run : box30300_9_gram86_right.bind (run row30300Orientation.signs 84 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4b1946184b8649864a9548154b361a36193619051316075baa6b896b853a885b6a986b586a376ba65b865b4657465b1659864b5648564a6549654506260525061) = box30300_9_gram90_run64 :=
  run_from_eq row30300Orientation.signs 32 52 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4b1946184b8649864a9548154b361a36193619051316075baa6b896b853a885b6a986b586a376ba65b865b4657465b1659864b5648564a6549654506260525061 box30300_9_gram90_run0_eq (run_from_eq row30300Orientation.signs 32 20 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4 box30300_9_gram90_run32_eq (box30300_9_gram90_run64_eq))

def box30300_9_gram90 : Tree 12 := .close 84 0x93a5a9739763a382536276b19361329071307120312063a8329893b7b3a73196709697b5b385a26575a49864925470839063605276a1a361536190615061316075ba87b996b863a8539893b772b642b68096ba8697b574b571a5a195a685b385b2658265216575a4b1946184b8649864a9548154b361a36193619051316075baa6b896b853a885b6a986b586a376ba65b865b4657465b1659864b5648564a6549654506260525061
private theorem box30300_9_gram90_checked : box30300_9_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram90_run (by decide +kernel)

def box30300_9_gram86 : Tree 12 := .split 18 0xa6b893b8b1946184b864986496b88196b586b286b4658265986485649654a25491548154 5 6 (112851680558431) box30300_9_gram87 box30300_9_gram90
private theorem box30300_9_gram86_checked : box30300_9_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram86_run box30300_9_gram86_left_eq box30300_9_gram86_right_eq box30300_9_gram87_checked box30300_9_gram90_checked

def box30300_9_gram80 : Tree 12 := .split 0 0x0 4 5 (79563506918807) box30300_9_gram81 box30300_9_gram86
private theorem box30300_9_gram80_checked : box30300_9_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram80_run box30300_9_gram80_left_eq box30300_9_gram80_right_eq box30300_9_gram81_checked box30300_9_gram86_checked

private def box30300_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram79_right.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a36193615061316075ba96b853a88196ba86b586548674b5a685b1946184b8649864815475ba96b893b885b68196b586a376b865b465b165ba6498648564a65496546052b5615061))).map Grid.toRows)
private def box30300_9_gram91_run0 : Option (Grid 12) := box30300_9_gram91_run0Rows.map Grid.ofRows
private theorem box30300_9_gram91_run0_eq : (box30300_9_gram79_right.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a36193615061316075ba96b853a88196ba86b586548674b5a685b1946184b8649864815475ba96b893b885b68196b586a376b865b465b165ba6498648564a65496546052b5615061)) = box30300_9_gram91_run0 := by decide +kernel

private def box30300_9_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram91_run0.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a361936150613160))).map Grid.toRows)
private def box30300_9_gram91_run32 : Option (Grid 12) := box30300_9_gram91_run32Rows.map Grid.ofRows
private theorem box30300_9_gram91_run32_eq : (box30300_9_gram91_run0.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a361936150613160)) = box30300_9_gram91_run32 := by decide +kernel

private def box30300_9_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram91_run32.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361))).map Grid.toRows)
private def box30300_9_gram91_run64 : Option (Grid 12) := box30300_9_gram91_run64Rows.map Grid.ofRows
private theorem box30300_9_gram91_run64_eq : (box30300_9_gram91_run32.bind (run row30300Orientation.signs 32 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361)) = box30300_9_gram91_run64 := by decide +kernel

private def box30300_9_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram91_run64.bind (run row30300Orientation.signs 8 0x63b7b385769353626352973293613290))).map Grid.toRows)
private def box30300_9_gram91_run96 : Option (Grid 12) := box30300_9_gram91_run96Rows.map Grid.ofRows
private theorem box30300_9_gram91_run96_eq : (box30300_9_gram91_run64.bind (run row30300Orientation.signs 8 0x63b7b385769353626352973293613290)) = box30300_9_gram91_run96 := by decide +kernel

private theorem box30300_9_gram91_run : box30300_9_gram79_right.bind (run row30300Orientation.signs 104 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a36193615061316075ba96b853a88196ba86b586548674b5a685b1946184b8649864815475ba96b893b885b68196b586a376b865b465b165ba6498648564a65496546052b5615061) = box30300_9_gram91_run96 :=
  run_from_eq row30300Orientation.signs 32 72 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a36193615061316075ba96b853a88196ba86b586548674b5a685b1946184b8649864815475ba96b893b885b68196b586a376b865b465b165ba6498648564a65496546052b5615061 box30300_9_gram91_run0_eq (run_from_eq row30300Orientation.signs 32 40 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a361936150613160 box30300_9_gram91_run32_eq (run_from_eq row30300Orientation.signs 32 8 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361 box30300_9_gram91_run64_eq (box30300_9_gram91_run96_eq)))

def box30300_9_gram91 : Tree 12 := .close 104 0x63b7b385769353626352973293613290316072a893b7b3a7319697b5a365326575a4906353626052b561b36190613290316093b7b3a797b574b531b5b36575a46184906350636052b561b361a3615361906150619051316075ba87b996b863a853a8539893b7819697b574b5a685b365826575a46184986485649654915481546052ba61b561b361a36193615061316075ba96b853a88196ba86b586548674b5a685b1946184b8649864815475ba96b893b885b68196b586a376b865b465b165ba6498648564a65496546052b5615061
private theorem box30300_9_gram91_checked : box30300_9_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram91_run (by decide +kernel)

def box30300_9_gram79 : Tree 12 := .split 2 0x2194a254 5 6 (119404938277621) box30300_9_gram80 box30300_9_gram91
private theorem box30300_9_gram79_checked : box30300_9_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram79_run box30300_9_gram79_left_eq box30300_9_gram79_right_eq box30300_9_gram80_checked box30300_9_gram91_checked

private def box30300_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram78_right.bind (run row30300Orientation.signs 32 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5a1b581b5746575a471a4b594b1946184b86498648564965491548154a6b1ba61905175ba8196ba86b5865486a376b865b4657465b194b5648564a65496549154))).map Grid.toRows)
private def box30300_9_gram92_run0 : Option (Grid 12) := box30300_9_gram92_run0Rows.map Grid.ofRows
private theorem box30300_9_gram92_run0_eq : (box30300_9_gram78_right.bind (run row30300Orientation.signs 32 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5a1b581b5746575a471a4b594b1946184b86498648564965491548154a6b1ba61905175ba8196ba86b5865486a376b865b4657465b194b5648564a65496549154)) = box30300_9_gram92_run0 := by decide +kernel

private def box30300_9_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram92_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5))).map Grid.toRows)
private def box30300_9_gram92_run32 : Option (Grid 12) := box30300_9_gram92_run32Rows.map Grid.ofRows
private theorem box30300_9_gram92_run32_eq : (box30300_9_gram92_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5)) = box30300_9_gram92_run32 := by decide +kernel

private def box30300_9_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram92_run32.bind (run row30300Orientation.signs 30 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b37671956184))).map Grid.toRows)
private def box30300_9_gram92_run64 : Option (Grid 12) := box30300_9_gram92_run64Rows.map Grid.ofRows
private theorem box30300_9_gram92_run64_eq : (box30300_9_gram92_run32.bind (run row30300Orientation.signs 30 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b37671956184)) = box30300_9_gram92_run64 := by decide +kernel

private theorem box30300_9_gram92_run : box30300_9_gram78_right.bind (run row30300Orientation.signs 94 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5a1b581b5746575a471a4b594b1946184b86498648564965491548154a6b1ba61905175ba8196ba86b5865486a376b865b4657465b194b5648564a65496549154) = box30300_9_gram92_run64 :=
  run_from_eq row30300Orientation.signs 32 62 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5a1b581b5746575a471a4b594b1946184b86498648564965491548154a6b1ba61905175ba8196ba86b5865486a376b865b4657465b194b5648564a65496549154 box30300_9_gram92_run0_eq (run_from_eq row30300Orientation.signs 32 30 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5 box30300_9_gram92_run32_eq (box30300_9_gram92_run64_eq))

def box30300_9_gram92 : Tree 12 := .close 94 0x3210329893b731b721b67196b376b385618498647654758397637163536276a13290316087b974b996b85398b29893b7819671963196b3767195618498649763906376a1b36193619061316063a893b797b5a1b5b385b285826571b475a46052ba61b361a3615061316075ba74b9a6b896b893b863a853a8ba8697b5a1b581b5746575a471a4b594b1946184b86498648564965491548154a6b1ba61905175ba8196ba86b5865486a376b865b4657465b194b5648564a65496549154
private theorem box30300_9_gram92_checked : box30300_9_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram92_run (by decide +kernel)

def box30300_9_gram78 : Tree 12 := .split 1 0x5486 4 5 (90191048791596) box30300_9_gram79 box30300_9_gram92
private theorem box30300_9_gram78_checked : box30300_9_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram78_run box30300_9_gram78_left_eq box30300_9_gram78_right_eq box30300_9_gram79_checked box30300_9_gram92_checked

private def box30300_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram77_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_9_gram93_run0 : Option (Grid 12) := box30300_9_gram93_run0Rows.map Grid.ofRows
private theorem box30300_9_gram93_run0_eq : (box30300_9_gram77_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_9_gram93_run0 := by decide +kernel

private theorem box30300_9_gram93_run : box30300_9_gram77_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_9_gram93_run0 :=
  box30300_9_gram93_run0_eq

def box30300_9_gram93 : Tree 12 := .close 1 0xb465
private theorem box30300_9_gram93_checked : box30300_9_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram93_run (by decide +kernel)

def box30300_9_gram77 : Tree 12 := .split 3 0xb194b4659154 5 6 (132511453716001) box30300_9_gram78 box30300_9_gram93
private theorem box30300_9_gram77_checked : box30300_9_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram77_run box30300_9_gram77_left_eq box30300_9_gram77_right_eq box30300_9_gram78_checked box30300_9_gram93_checked

def box30300_9_gram75 : Tree 12 := .split 4 0x85b6b16560525061 4 5 (68935965046019) box30300_9_gram76 box30300_9_gram77
theorem box30300_9_gram75_checked : box30300_9_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram75_run box30300_9_gram75_left_eq box30300_9_gram75_right_eq box30300_9_gram76_checked box30300_9_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
