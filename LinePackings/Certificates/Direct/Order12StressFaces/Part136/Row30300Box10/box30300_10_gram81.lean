module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram1_right.bind (run row30300Orientation.signs 3 0x85b6b1655061))).map Grid.toRows)
private def box30300_10_gram81_run0 : Option (Grid 12) := box30300_10_gram81_run0Rows.map Grid.ofRows
private theorem box30300_10_gram81_run0_eq : (box30300_10_gram1_right.bind (run row30300Orientation.signs 3 0x85b6b1655061)) = box30300_10_gram81_run0 := by decide +kernel

private theorem box30300_10_gram81_run : box30300_10_gram1_right.bind (run row30300Orientation.signs 3 0x85b6b1655061) = box30300_10_gram81_run0 :=
  box30300_10_gram81_run0_eq

private def box30300_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram81_run0 0 0 4 5 (69292513228318) false).map Grid.toRows)
private def box30300_10_gram81_left : Option (Grid 12) := box30300_10_gram81_leftRows.map Grid.ofRows
private theorem box30300_10_gram81_left_eq : splitChild? row30300Orientation.signs box30300_10_gram81_run0 0 0 4 5 (69292513228318) false = box30300_10_gram81_left := by decide +kernel

private def box30300_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram81_run0 0 0 4 5 (69292513228318) true).map Grid.toRows)
private def box30300_10_gram81_right : Option (Grid 12) := box30300_10_gram81_rightRows.map Grid.ofRows
private theorem box30300_10_gram81_right_eq : splitChild? row30300Orientation.signs box30300_10_gram81_run0 0 0 4 5 (69292513228318) true = box30300_10_gram81_right := by decide +kernel

private def box30300_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram81_left.bind (run row30300Orientation.signs 5 0x91545491915454919154))).map Grid.toRows)
private def box30300_10_gram82_run0 : Option (Grid 12) := box30300_10_gram82_run0Rows.map Grid.ofRows
private theorem box30300_10_gram82_run0_eq : (box30300_10_gram81_left.bind (run row30300Orientation.signs 5 0x91545491915454919154)) = box30300_10_gram82_run0 := by decide +kernel

private theorem box30300_10_gram82_run : box30300_10_gram81_left.bind (run row30300Orientation.signs 5 0x91545491915454919154) = box30300_10_gram82_run0 :=
  box30300_10_gram82_run0_eq

def box30300_10_gram82 : Tree 12 := .close 5 0x91545491915454919154
private theorem box30300_10_gram82_checked : box30300_10_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram82_run (by decide +kernel)

private def box30300_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram81_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_10_gram83_run0 : Option (Grid 12) := box30300_10_gram83_run0Rows.map Grid.ofRows
private theorem box30300_10_gram83_run0_eq : (box30300_10_gram81_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_10_gram83_run0 := by decide +kernel

private theorem box30300_10_gram83_run : box30300_10_gram81_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_10_gram83_run0 :=
  box30300_10_gram83_run0_eq

private def box30300_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram83_run0 0 0 5 6 (131369603229039) false).map Grid.toRows)
private def box30300_10_gram83_left : Option (Grid 12) := box30300_10_gram83_leftRows.map Grid.ofRows
private theorem box30300_10_gram83_left_eq : splitChild? row30300Orientation.signs box30300_10_gram83_run0 0 0 5 6 (131369603229039) false = box30300_10_gram83_left := by decide +kernel

private def box30300_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram83_run0 0 0 5 6 (131369603229039) true).map Grid.toRows)
private def box30300_10_gram83_right : Option (Grid 12) := box30300_10_gram83_rightRows.map Grid.ofRows
private theorem box30300_10_gram83_right_eq : splitChild? row30300Orientation.signs box30300_10_gram83_run0 0 0 5 6 (131369603229039) true = box30300_10_gram83_right := by decide +kernel

private def box30300_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram83_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_10_gram84_run0 : Option (Grid 12) := box30300_10_gram84_run0Rows.map Grid.ofRows
private theorem box30300_10_gram84_run0_eq : (box30300_10_gram83_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_10_gram84_run0 := by decide +kernel

private theorem box30300_10_gram84_run : box30300_10_gram83_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_10_gram84_run0 :=
  box30300_10_gram84_run0_eq

private def box30300_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram84_run0 0 0 4 5 (89463443058547) false).map Grid.toRows)
private def box30300_10_gram84_left : Option (Grid 12) := box30300_10_gram84_leftRows.map Grid.ofRows
private theorem box30300_10_gram84_left_eq : splitChild? row30300Orientation.signs box30300_10_gram84_run0 0 0 4 5 (89463443058547) false = box30300_10_gram84_left := by decide +kernel

private def box30300_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram84_run0 0 0 4 5 (89463443058547) true).map Grid.toRows)
private def box30300_10_gram84_right : Option (Grid 12) := box30300_10_gram84_rightRows.map Grid.ofRows
private theorem box30300_10_gram84_right_eq : splitChild? row30300Orientation.signs box30300_10_gram84_run0 0 0 4 5 (89463443058547) true = box30300_10_gram84_right := by decide +kernel

private def box30300_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram84_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_10_gram85_run0 : Option (Grid 12) := box30300_10_gram85_run0Rows.map Grid.ofRows
private theorem box30300_10_gram85_run0_eq : (box30300_10_gram84_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_10_gram85_run0 := by decide +kernel

private theorem box30300_10_gram85_run : box30300_10_gram84_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_10_gram85_run0 :=
  box30300_10_gram85_run0_eq

private def box30300_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram85_run0 0 0 5 6 (118912762749456) false).map Grid.toRows)
private def box30300_10_gram85_left : Option (Grid 12) := box30300_10_gram85_leftRows.map Grid.ofRows
private theorem box30300_10_gram85_left_eq : splitChild? row30300Orientation.signs box30300_10_gram85_run0 0 0 5 6 (118912762749456) false = box30300_10_gram85_left := by decide +kernel

private def box30300_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram85_run0 0 0 5 6 (118912762749456) true).map Grid.toRows)
private def box30300_10_gram85_right : Option (Grid 12) := box30300_10_gram85_rightRows.map Grid.ofRows
private theorem box30300_10_gram85_right_eq : splitChild? row30300Orientation.signs box30300_10_gram85_run0 0 0 5 6 (118912762749456) true = box30300_10_gram85_right := by decide +kernel

private theorem box30300_10_gram86_run : box30300_10_gram85_left.bind (run row30300Orientation.signs 0 0x0) = box30300_10_gram85_left :=
  run_from_zero row30300Orientation.signs 0 box30300_10_gram85_left

private def box30300_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram85_left 0 0 4 5 (79377978143432) false).map Grid.toRows)
private def box30300_10_gram86_left : Option (Grid 12) := box30300_10_gram86_leftRows.map Grid.ofRows
private theorem box30300_10_gram86_left_eq : splitChild? row30300Orientation.signs box30300_10_gram85_left 0 0 4 5 (79377978143432) false = box30300_10_gram86_left := by decide +kernel

private def box30300_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram85_left 0 0 4 5 (79377978143432) true).map Grid.toRows)
private def box30300_10_gram86_right : Option (Grid 12) := box30300_10_gram86_rightRows.map Grid.ofRows
private theorem box30300_10_gram86_right_eq : splitChild? row30300Orientation.signs box30300_10_gram85_left 0 0 4 5 (79377978143432) true = box30300_10_gram86_right := by decide +kernel

private def box30300_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram86_left.bind (run row30300Orientation.signs 6 0x618481969654a25491548154))).map Grid.toRows)
private def box30300_10_gram87_run0 : Option (Grid 12) := box30300_10_gram87_run0Rows.map Grid.ofRows
private theorem box30300_10_gram87_run0_eq : (box30300_10_gram86_left.bind (run row30300Orientation.signs 6 0x618481969654a25491548154)) = box30300_10_gram87_run0 := by decide +kernel

private theorem box30300_10_gram87_run : box30300_10_gram86_left.bind (run row30300Orientation.signs 6 0x618481969654a25491548154) = box30300_10_gram87_run0 :=
  box30300_10_gram87_run0_eq

private def box30300_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram87_run0 0 0 5 6 (112684342509664) false).map Grid.toRows)
private def box30300_10_gram87_left : Option (Grid 12) := box30300_10_gram87_leftRows.map Grid.ofRows
private theorem box30300_10_gram87_left_eq : splitChild? row30300Orientation.signs box30300_10_gram87_run0 0 0 5 6 (112684342509664) false = box30300_10_gram87_left := by decide +kernel

private def box30300_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram87_run0 0 0 5 6 (112684342509664) true).map Grid.toRows)
private def box30300_10_gram87_right : Option (Grid 12) := box30300_10_gram87_rightRows.map Grid.ofRows
private theorem box30300_10_gram87_right_eq : splitChild? row30300Orientation.signs box30300_10_gram87_run0 0 0 5 6 (112684342509664) true = box30300_10_gram87_right := by decide +kernel

private def box30300_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram87_left.bind (run row30300Orientation.signs 24 0x63a5a685856353626352321063a8a365316553615320312053a832a8a265a36150213120a6858265216585646154a652))).map Grid.toRows)
private def box30300_10_gram88_run0 : Option (Grid 12) := box30300_10_gram88_run0Rows.map Grid.ofRows
private theorem box30300_10_gram88_run0_eq : (box30300_10_gram87_left.bind (run row30300Orientation.signs 24 0x63a5a685856353626352321063a8a365316553615320312053a832a8a265a36150213120a6858265216585646154a652)) = box30300_10_gram88_run0 := by decide +kernel

private theorem box30300_10_gram88_run : box30300_10_gram87_left.bind (run row30300Orientation.signs 24 0x63a5a685856353626352321063a8a365316553615320312053a832a8a265a36150213120a6858265216585646154a652) = box30300_10_gram88_run0 :=
  box30300_10_gram88_run0_eq

def box30300_10_gram88 : Tree 12 := .close 24 0x63a5a685856353626352321063a8a365316553615320312053a832a8a265a36150213120a6858265216585646154a652
private theorem box30300_10_gram88_checked : box30300_10_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram88_run (by decide +kernel)

private def box30300_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram87_right.bind (run row30300Orientation.signs 20 0x6052a6b1ba6150615398a195b194a95461549361316093b8a986b16561949864a654965460525061))).map Grid.toRows)
private def box30300_10_gram89_run0 : Option (Grid 12) := box30300_10_gram89_run0Rows.map Grid.ofRows
private theorem box30300_10_gram89_run0_eq : (box30300_10_gram87_right.bind (run row30300Orientation.signs 20 0x6052a6b1ba6150615398a195b194a95461549361316093b8a986b16561949864a654965460525061)) = box30300_10_gram89_run0 := by decide +kernel

private theorem box30300_10_gram89_run : box30300_10_gram87_right.bind (run row30300Orientation.signs 20 0x6052a6b1ba6150615398a195b194a95461549361316093b8a986b16561949864a654965460525061) = box30300_10_gram89_run0 :=
  box30300_10_gram89_run0_eq

private def box30300_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram89_run0 0 0 4 5 (74335245685875) false).map Grid.toRows)
private def box30300_10_gram89_left : Option (Grid 12) := box30300_10_gram89_leftRows.map Grid.ofRows
private theorem box30300_10_gram89_left_eq : splitChild? row30300Orientation.signs box30300_10_gram89_run0 0 0 4 5 (74335245685875) false = box30300_10_gram89_left := by decide +kernel

private def box30300_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram89_run0 0 0 4 5 (74335245685875) true).map Grid.toRows)
private def box30300_10_gram89_right : Option (Grid 12) := box30300_10_gram89_rightRows.map Grid.ofRows
private theorem box30300_10_gram89_right_eq : splitChild? row30300Orientation.signs box30300_10_gram89_run0 0 0 4 5 (74335245685875) true = box30300_10_gram89_right := by decide +kernel

private def box30300_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram89_left.bind (run row30300Orientation.signs 24 0xa685a6838563635263a1a36153613120321053a832a831a6a195a985a685a2858265216598648564a95496546154a361))).map Grid.toRows)
private def box30300_10_gram90_run0 : Option (Grid 12) := box30300_10_gram90_run0Rows.map Grid.ofRows
private theorem box30300_10_gram90_run0_eq : (box30300_10_gram89_left.bind (run row30300Orientation.signs 24 0xa685a6838563635263a1a36153613120321053a832a831a6a195a985a685a2858265216598648564a95496546154a361)) = box30300_10_gram90_run0 := by decide +kernel

private theorem box30300_10_gram90_run : box30300_10_gram89_left.bind (run row30300Orientation.signs 24 0xa685a6838563635263a1a36153613120321053a832a831a6a195a985a685a2858265216598648564a95496546154a361) = box30300_10_gram90_run0 :=
  box30300_10_gram90_run0_eq

def box30300_10_gram90 : Tree 12 := .close 24 0xa685a6838563635263a1a36153613120321053a832a831a6a195a985a685a2858265216598648564a95496546154a361
private theorem box30300_10_gram90_checked : box30300_10_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram89_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram90_run (by decide +kernel)

private def box30300_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram89_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b1949254815476a19361536190619051316075ba63a853a8b586a195a685b865b46574658265426521659864b5648564a954a6549654915461546052a36150613160))).map Grid.toRows)
private def box30300_10_gram91_run0 : Option (Grid 12) := box30300_10_gram91_run0Rows.map Grid.ofRows
private theorem box30300_10_gram91_run0_eq : (box30300_10_gram89_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b1949254815476a19361536190619051316075ba63a853a8b586a195a685b865b46574658265426521659864b5648564a954a6549654915461546052a36150613160)) = box30300_10_gram91_run0 := by decide +kernel

private def box30300_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram91_run0.bind (run row30300Orientation.signs 26 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b194))).map Grid.toRows)
private def box30300_10_gram91_run32 : Option (Grid 12) := box30300_10_gram91_run32Rows.map Grid.ofRows
private theorem box30300_10_gram91_run32_eq : (box30300_10_gram91_run0.bind (run row30300Orientation.signs 26 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b194)) = box30300_10_gram91_run32 := by decide +kernel

private theorem box30300_10_gram91_run : box30300_10_gram89_right.bind (run row30300Orientation.signs 58 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b1949254815476a19361536190619051316075ba63a853a8b586a195a685b865b46574658265426521659864b5648564a954a6549654915461546052a36150613160) = box30300_10_gram91_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b1949254815476a19361536190619051316075ba63a853a8b586a195a685b865b46574658265426521659864b5648564a954a6549654915461546052a36150613160 box30300_10_gram91_run0_eq (box30300_10_gram91_run32_eq)

def box30300_10_gram91 : Tree 12 := .close 58 0xa9739763a95353626352973276b1a361936132907130312072a863983298319893b7b3a7709697b571a5b385a36575a4b594b1949254815476a19361536190619051316075ba63a853a8b586a195a685b865b46574658265426521659864b5648564a954a6549654915461546052a36150613160
private theorem box30300_10_gram91_checked : box30300_10_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram91_run (by decide +kernel)

def box30300_10_gram89 : Tree 12 := .split 20 0x6052a6b1ba6150615398a195b194a95461549361316093b8a986b16561949864a654965460525061 4 5 (74335245685875) box30300_10_gram90 box30300_10_gram91
private theorem box30300_10_gram89_checked : box30300_10_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram89_run box30300_10_gram89_left_eq box30300_10_gram89_right_eq box30300_10_gram90_checked box30300_10_gram91_checked

def box30300_10_gram87 : Tree 12 := .split 6 0x618481969654a25491548154 5 6 (112684342509664) box30300_10_gram88 box30300_10_gram89
private theorem box30300_10_gram87_checked : box30300_10_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram87_run box30300_10_gram87_left_eq box30300_10_gram87_right_eq box30300_10_gram88_checked box30300_10_gram89_checked

private def box30300_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram86_right.bind (run row30300Orientation.signs 23 0x6184a6b196b893b88196746575a4b594b1946184b86496b88196b286b46574658265986485649654a25491548154))).map Grid.toRows)
private def box30300_10_gram92_run0 : Option (Grid 12) := box30300_10_gram92_run0Rows.map Grid.ofRows
private theorem box30300_10_gram92_run0_eq : (box30300_10_gram86_right.bind (run row30300Orientation.signs 23 0x6184a6b196b893b88196746575a4b594b1946184b86496b88196b286b46574658265986485649654a25491548154)) = box30300_10_gram92_run0 := by decide +kernel

private theorem box30300_10_gram92_run : box30300_10_gram86_right.bind (run row30300Orientation.signs 23 0x6184a6b196b893b88196746575a4b594b1946184b86496b88196b286b46574658265986485649654a25491548154) = box30300_10_gram92_run0 :=
  box30300_10_gram92_run0_eq

private def box30300_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram92_run0 0 0 5 6 (112684342509664) false).map Grid.toRows)
private def box30300_10_gram92_left : Option (Grid 12) := box30300_10_gram92_leftRows.map Grid.ofRows
private theorem box30300_10_gram92_left_eq : splitChild? row30300Orientation.signs box30300_10_gram92_run0 0 0 5 6 (112684342509664) false = box30300_10_gram92_left := by decide +kernel

private def box30300_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram92_run0 0 0 5 6 (112684342509664) true).map Grid.toRows)
private def box30300_10_gram92_right : Option (Grid 12) := box30300_10_gram92_rightRows.map Grid.ofRows
private theorem box30300_10_gram92_right_eq : splitChild? row30300Orientation.signs box30300_10_gram92_run0 0 0 5 6 (112684342509664) true = box30300_10_gram92_right := by decide +kernel

private def box30300_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram92_left.bind (run row30300Orientation.signs 12 0xa361936131606052a9426184815442b6b265a26585645061))).map Grid.toRows)
private def box30300_10_gram93_run0 : Option (Grid 12) := box30300_10_gram93_run0Rows.map Grid.ofRows
private theorem box30300_10_gram93_run0_eq : (box30300_10_gram92_left.bind (run row30300Orientation.signs 12 0xa361936131606052a9426184815442b6b265a26585645061)) = box30300_10_gram93_run0 := by decide +kernel

private theorem box30300_10_gram93_run : box30300_10_gram92_left.bind (run row30300Orientation.signs 12 0xa361936131606052a9426184815442b6b265a26585645061) = box30300_10_gram93_run0 :=
  box30300_10_gram93_run0_eq

private def box30300_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram93_run0 0 0 4 5 (84420710600989) false).map Grid.toRows)
private def box30300_10_gram93_left : Option (Grid 12) := box30300_10_gram93_leftRows.map Grid.ofRows
private theorem box30300_10_gram93_left_eq : splitChild? row30300Orientation.signs box30300_10_gram93_run0 0 0 4 5 (84420710600989) false = box30300_10_gram93_left := by decide +kernel

private def box30300_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram93_run0 0 0 4 5 (84420710600989) true).map Grid.toRows)
private def box30300_10_gram93_right : Option (Grid 12) := box30300_10_gram93_rightRows.map Grid.ofRows
private theorem box30300_10_gram93_right_eq : splitChild? row30300Orientation.signs box30300_10_gram93_run0 0 0 4 5 (84420710600989) true = box30300_10_gram93_right := by decide +kernel

private def box30300_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram93_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5b385a2653165925481546052ba61a36153615061316087b953a85398a195a685826542652165b59498648564a954965491546154))).map Grid.toRows)
private def box30300_10_gram94_run0 : Option (Grid 12) := box30300_10_gram94_run0Rows.map Grid.ofRows
private theorem box30300_10_gram94_run0_eq : (box30300_10_gram93_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5b385a2653165925481546052ba61a36153615061316087b953a85398a195a685826542652165b59498648564a954965491546154)) = box30300_10_gram94_run0 := by decide +kernel

private def box30300_10_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram94_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a8))).map Grid.toRows)
private def box30300_10_gram94_run32 : Option (Grid 12) := box30300_10_gram94_run32Rows.map Grid.ofRows
private theorem box30300_10_gram94_run32_eq : (box30300_10_gram94_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a8)) = box30300_10_gram94_run32 := by decide +kernel

private theorem box30300_10_gram94_run : box30300_10_gram93_left.bind (run row30300Orientation.signs 46 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5b385a2653165925481546052ba61a36153615061316087b953a85398a195a685826542652165b59498648564a954965491546154) = box30300_10_gram94_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5b385a2653165925481546052ba61a36153615061316087b953a85398a195a685826542652165b59498648564a954965491546154 box30300_10_gram94_run0_eq (box30300_10_gram94_run32_eq)

def box30300_10_gram94 : Tree 12 := .close 46 0x32103298319893b7b3a7b385a3655362973293613160321063a853a872a832a893b7b3a772b697b5b385a2653165925481546052ba61a36153615061316087b953a85398a195a685826542652165b59498648564a954965491546154
private theorem box30300_10_gram94_checked : box30300_10_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram94_run (by decide +kernel)

private def box30300_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram93_right.bind (run row30300Orientation.signs 32 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265216575a4b594b19461849864965481546052a6b1ba61a361936190615061905196b8a195b865b4657465826575a4b594b194618498648564a954a65491548154))).map Grid.toRows)
private def box30300_10_gram95_run0 : Option (Grid 12) := box30300_10_gram95_run0Rows.map Grid.ofRows
private theorem box30300_10_gram95_run0_eq : (box30300_10_gram93_right.bind (run row30300Orientation.signs 32 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265216575a4b594b19461849864965481546052a6b1ba61a361936190615061905196b8a195b865b4657465826575a4b594b194618498648564a954a65491548154)) = box30300_10_gram95_run0 := by decide +kernel

private def box30300_10_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram95_run0.bind (run row30300Orientation.signs 32 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265))).map Grid.toRows)
private def box30300_10_gram95_run32 : Option (Grid 12) := box30300_10_gram95_run32Rows.map Grid.ofRows
private theorem box30300_10_gram95_run32_eq : (box30300_10_gram95_run0.bind (run row30300Orientation.signs 32 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265)) = box30300_10_gram95_run32 := by decide +kernel

private def box30300_10_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram95_run32.bind (run row30300Orientation.signs 8 0x31a771b6719676939763716376b19361))).map Grid.toRows)
private def box30300_10_gram95_run64 : Option (Grid 12) := box30300_10_gram95_run64Rows.map Grid.ofRows
private theorem box30300_10_gram95_run64_eq : (box30300_10_gram95_run32.bind (run row30300Orientation.signs 8 0x31a771b6719676939763716376b19361)) = box30300_10_gram95_run64 := by decide +kernel

private theorem box30300_10_gram95_run : box30300_10_gram93_right.bind (run row30300Orientation.signs 72 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265216575a4b594b19461849864965481546052a6b1ba61a361936190615061905196b8a195b865b4657465826575a4b594b194618498648564a954a65491548154) = box30300_10_gram95_run64 :=
  run_from_eq row30300Orientation.signs 32 40 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265216575a4b594b19461849864965481546052a6b1ba61a361936190615061905196b8a195b865b4657465826575a4b594b194618498648564a954a65491548154 box30300_10_gram95_run0_eq (run_from_eq row30300Orientation.signs 32 8 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265 box30300_10_gram95_run32_eq (box30300_10_gram95_run64_eq))

def box30300_10_gram95 : Tree 12 := .close 72 0x31a771b6719676939763716376b193617130312063a83298319893b7b3a7709697b571a5b385316575a492547083a6b176a1a36193615361316075ba87b963a853a8539842b6809697b571a57465b265216575a4b594b19461849864965481546052a6b1ba61a361936190615061905196b8a195b865b4657465826575a4b594b194618498648564a954a65491548154
private theorem box30300_10_gram95_checked : box30300_10_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram95_run (by decide +kernel)

def box30300_10_gram93 : Tree 12 := .split 12 0xa361936131606052a9426184815442b6b265a26585645061 4 5 (84420710600989) box30300_10_gram94 box30300_10_gram95
private theorem box30300_10_gram93_checked : box30300_10_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram93_run box30300_10_gram93_left_eq box30300_10_gram93_right_eq box30300_10_gram94_checked box30300_10_gram95_checked

private def box30300_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram92_right.bind (run row30300Orientation.signs 32 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b8649864ba54a9548154b361a361936190619051316075baa6b896b863a853a885b6a986b586a376ba65b865b4657465b16575a49864b5648564a654965460525061))).map Grid.toRows)
private def box30300_10_gram96_run0 : Option (Grid 12) := box30300_10_gram96_run0Rows.map Grid.ofRows
private theorem box30300_10_gram96_run0_eq : (box30300_10_gram92_right.bind (run row30300Orientation.signs 32 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b8649864ba54a9548154b361a361936190619051316075baa6b896b863a853a885b6a986b586a376ba65b865b4657465b16575a49864b5648564a654965460525061)) = box30300_10_gram96_run0 := by decide +kernel

private def box30300_10_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram96_run0.bind (run row30300Orientation.signs 32 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b864))).map Grid.toRows)
private def box30300_10_gram96_run32 : Option (Grid 12) := box30300_10_gram96_run32Rows.map Grid.ofRows
private theorem box30300_10_gram96_run32_eq : (box30300_10_gram96_run0.bind (run row30300Orientation.signs 32 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b864)) = box30300_10_gram96_run32 := by decide +kernel

private def box30300_10_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram96_run32.bind (run row30300Orientation.signs 22 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a498649254))).map Grid.toRows)
private def box30300_10_gram96_run64 : Option (Grid 12) := box30300_10_gram96_run64Rows.map Grid.ofRows
private theorem box30300_10_gram96_run64_eq : (box30300_10_gram96_run32.bind (run row30300Orientation.signs 22 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a498649254)) = box30300_10_gram96_run64 := by decide +kernel

private theorem box30300_10_gram96_run : box30300_10_gram92_right.bind (run row30300Orientation.signs 86 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b8649864ba54a9548154b361a361936190619051316075baa6b896b863a853a885b6a986b586a376ba65b865b4657465b16575a49864b5648564a654965460525061) = box30300_10_gram96_run64 :=
  run_from_eq row30300Orientation.signs 32 54 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b8649864ba54a9548154b361a361936190619051316075baa6b896b863a853a885b6a986b586a376ba65b865b4657465b16575a49864b5648564a654965460525061 box30300_10_gram96_run0_eq (run_from_eq row30300Orientation.signs 32 22 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b864 box30300_10_gram96_run32_eq (box30300_10_gram96_run64_eq))

def box30300_10_gram96 : Tree 12 := .close 86 0x619396736352973276b19361329071307120312063a853a872a8329893b73196709697b5b38575a49864925470839063605276a1a361536190615061316075ba87b996b863a853a8539893b772b642b6809697b574b571a5a195a685b385b2658265216575a4b1946184b8649864ba54a9548154b361a361936190619051316075baa6b896b863a853a885b6a986b586a376ba65b865b4657465b16575a49864b5648564a654965460525061
private theorem box30300_10_gram96_checked : box30300_10_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram96_run (by decide +kernel)

def box30300_10_gram92 : Tree 12 := .split 23 0x6184a6b196b893b88196746575a4b594b1946184b86496b88196b286b46574658265986485649654a25491548154 5 6 (112684342509664) box30300_10_gram93 box30300_10_gram96
private theorem box30300_10_gram92_checked : box30300_10_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram92_run box30300_10_gram92_left_eq box30300_10_gram92_right_eq box30300_10_gram93_checked box30300_10_gram96_checked

def box30300_10_gram86 : Tree 12 := .split 0 0x0 4 5 (79377978143432) box30300_10_gram87 box30300_10_gram92
private theorem box30300_10_gram86_checked : box30300_10_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram86_run box30300_10_gram86_left_eq box30300_10_gram86_right_eq box30300_10_gram87_checked box30300_10_gram92_checked

private def box30300_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram85_right.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052ba61b561b361a361936150619051316075ba96b853a8ba86b5865486a685b1946184b86498648154a361316085b693b68196b46574658564a654965460525061))).map Grid.toRows)
private def box30300_10_gram97_run0 : Option (Grid 12) := box30300_10_gram97_run0Rows.map Grid.ofRows
private theorem box30300_10_gram97_run0_eq : (box30300_10_gram85_right.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052ba61b561b361a361936150619051316075ba96b853a8ba86b5865486a685b1946184b86498648154a361316085b693b68196b46574658564a654965460525061)) = box30300_10_gram97_run0 := by decide +kernel

private def box30300_10_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram97_run0.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052))).map Grid.toRows)
private def box30300_10_gram97_run32 : Option (Grid 12) := box30300_10_gram97_run32Rows.map Grid.ofRows
private theorem box30300_10_gram97_run32_eq : (box30300_10_gram97_run0.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052)) = box30300_10_gram97_run32 := by decide +kernel

private def box30300_10_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram97_run32.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b78196))).map Grid.toRows)
private def box30300_10_gram97_run64 : Option (Grid 12) := box30300_10_gram97_run64Rows.map Grid.ofRows
private theorem box30300_10_gram97_run64_eq : (box30300_10_gram97_run32.bind (run row30300Orientation.signs 32 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b78196)) = box30300_10_gram97_run64 := by decide +kernel

private def box30300_10_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram97_run64.bind (run row30300Orientation.signs 2 0x90639653))).map Grid.toRows)
private def box30300_10_gram97_run96 : Option (Grid 12) := box30300_10_gram97_run96Rows.map Grid.ofRows
private theorem box30300_10_gram97_run96_eq : (box30300_10_gram97_run64.bind (run row30300Orientation.signs 2 0x90639653)) = box30300_10_gram97_run96 := by decide +kernel

private theorem box30300_10_gram97_run : box30300_10_gram85_right.bind (run row30300Orientation.signs 98 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052ba61b561b361a361936150619051316075ba96b853a8ba86b5865486a685b1946184b86498648154a361316085b693b68196b46574658564a654965460525061) = box30300_10_gram97_run96 :=
  run_from_eq row30300Orientation.signs 32 66 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052ba61b561b361a361936150619051316075ba96b853a8ba86b5865486a685b1946184b86498648154a361316085b693b68196b46574658564a654965460525061 box30300_10_gram97_run0_eq (run_from_eq row30300Orientation.signs 32 34 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052 box30300_10_gram97_run32_eq (run_from_eq row30300Orientation.signs 32 2 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b78196 box30300_10_gram97_run64_eq (box30300_10_gram97_run96_eq)))

def box30300_10_gram97 : Tree 12 := .close 98 0x9063965353626352605265325032936190619631639032903160923093b7b3a797b53195b385a365326575a461849063506353626052b5619061329075ba96b893b7819697b574b5b36575a46184986490635063b561b36153619061316075ba96b863a853a8539893b7819697b574b5a685b36575a46184986485649654915481546052ba61b561b361a361936150619051316075ba96b853a8ba86b5865486a685b1946184b86498648154a361316085b693b68196b46574658564a654965460525061
private theorem box30300_10_gram97_checked : box30300_10_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram97_run (by decide +kernel)

def box30300_10_gram85 : Tree 12 := .split 2 0x21949154 5 6 (118912762749456) box30300_10_gram86 box30300_10_gram97
private theorem box30300_10_gram85_checked : box30300_10_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram85_run box30300_10_gram85_left_eq box30300_10_gram85_right_eq box30300_10_gram86_checked box30300_10_gram97_checked

private def box30300_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram84_right.bind (run row30300Orientation.signs 32 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b896b893b863a853a88196ba8697b581b5746575a4b594b1946184b864986481546052a6b1905175ba8196ba86b5865486a376b4657465b1948564a65496549154))).map Grid.toRows)
private def box30300_10_gram98_run0 : Option (Grid 12) := box30300_10_gram98_run0Rows.map Grid.ofRows
private theorem box30300_10_gram98_run0_eq : (box30300_10_gram84_right.bind (run row30300Orientation.signs 32 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b896b893b863a853a88196ba8697b581b5746575a4b594b1946184b864986481546052a6b1905175ba8196ba86b5865486a376b4657465b1948564a65496549154)) = box30300_10_gram98_run0 := by decide +kernel

private def box30300_10_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram98_run0.bind (run row30300Orientation.signs 32 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b8))).map Grid.toRows)
private def box30300_10_gram98_run32 : Option (Grid 12) := box30300_10_gram98_run32Rows.map Grid.ofRows
private theorem box30300_10_gram98_run32_eq : (box30300_10_gram98_run0.bind (run row30300Orientation.signs 32 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b8)) = box30300_10_gram98_run32 := by decide +kernel

private def box30300_10_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram98_run32.bind (run row30300Orientation.signs 11 0x539893b7b376b3859864765475835362329087b974b9))).map Grid.toRows)
private def box30300_10_gram98_run64 : Option (Grid 12) := box30300_10_gram98_run64Rows.map Grid.ofRows
private theorem box30300_10_gram98_run64_eq : (box30300_10_gram98_run32.bind (run row30300Orientation.signs 11 0x539893b7b376b3859864765475835362329087b974b9)) = box30300_10_gram98_run64 := by decide +kernel

private theorem box30300_10_gram98_run : box30300_10_gram84_right.bind (run row30300Orientation.signs 75 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b896b893b863a853a88196ba8697b581b5746575a4b594b1946184b864986481546052a6b1905175ba8196ba86b5865486a376b4657465b1948564a65496549154) = box30300_10_gram98_run64 :=
  run_from_eq row30300Orientation.signs 32 43 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b896b893b863a853a88196ba8697b581b5746575a4b594b1946184b864986481546052a6b1905175ba8196ba86b5865486a376b4657465b1948564a65496549154 box30300_10_gram98_run0_eq (run_from_eq row30300Orientation.signs 32 11 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b8 box30300_10_gram98_run32_eq (box30300_10_gram98_run64_eq))

def box30300_10_gram98 : Tree 12 := .close 75 0x539893b7b376b3859864765475835362329087b974b9539893b7b37697639063605276a1b361936190615061316096b863a893b797b5a1b5b38571b475a4b194618498648564965491546052b3615061316074b9a6b896b893b863a853a88196ba8697b581b5746575a4b594b1946184b864986481546052a6b1905175ba8196ba86b5865486a376b4657465b1948564a65496549154
private theorem box30300_10_gram98_checked : box30300_10_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram98_run (by decide +kernel)

def box30300_10_gram84 : Tree 12 := .split 1 0x5486 4 5 (89463443058547) box30300_10_gram85 box30300_10_gram98
private theorem box30300_10_gram84_checked : box30300_10_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram84_run box30300_10_gram84_left_eq box30300_10_gram84_right_eq box30300_10_gram85_checked box30300_10_gram98_checked

private def box30300_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram83_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_10_gram99_run0 : Option (Grid 12) := box30300_10_gram99_run0Rows.map Grid.ofRows
private theorem box30300_10_gram99_run0_eq : (box30300_10_gram83_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_10_gram99_run0 := by decide +kernel

private theorem box30300_10_gram99_run : box30300_10_gram83_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_10_gram99_run0 :=
  box30300_10_gram99_run0_eq

def box30300_10_gram99 : Tree 12 := .close 1 0xb465
private theorem box30300_10_gram99_checked : box30300_10_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram99_run (by decide +kernel)

def box30300_10_gram83 : Tree 12 := .split 1 0xb465 5 6 (131369603229039) box30300_10_gram84 box30300_10_gram99
private theorem box30300_10_gram83_checked : box30300_10_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram83_run box30300_10_gram83_left_eq box30300_10_gram83_right_eq box30300_10_gram84_checked box30300_10_gram99_checked

def box30300_10_gram81 : Tree 12 := .split 3 0x85b6b1655061 4 5 (69292513228318) box30300_10_gram82 box30300_10_gram83
theorem box30300_10_gram81_checked : box30300_10_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram81_run box30300_10_gram81_left_eq box30300_10_gram81_right_eq box30300_10_gram82_checked box30300_10_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
