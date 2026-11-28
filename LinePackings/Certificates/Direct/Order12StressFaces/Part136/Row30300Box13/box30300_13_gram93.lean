module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

/-! # Gram checks for row 30300 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram1_right.bind (run row30300Orientation.signs 1 0x85b6))).map Grid.toRows)
private def box30300_13_gram93_run0 : Option (Grid 12) := box30300_13_gram93_run0Rows.map Grid.ofRows
private theorem box30300_13_gram93_run0_eq : (box30300_13_gram1_right.bind (run row30300Orientation.signs 1 0x85b6)) = box30300_13_gram93_run0 := by decide +kernel

private theorem box30300_13_gram93_run : box30300_13_gram1_right.bind (run row30300Orientation.signs 1 0x85b6) = box30300_13_gram93_run0 :=
  box30300_13_gram93_run0_eq

private def box30300_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram93_run0 0 0 4 5 (70348035339972) false).map Grid.toRows)
private def box30300_13_gram93_left : Option (Grid 12) := box30300_13_gram93_leftRows.map Grid.ofRows
private theorem box30300_13_gram93_left_eq : splitChild? row30300Orientation.signs box30300_13_gram93_run0 0 0 4 5 (70348035339972) false = box30300_13_gram93_left := by decide +kernel

private def box30300_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram93_run0 0 0 4 5 (70348035339972) true).map Grid.toRows)
private def box30300_13_gram93_right : Option (Grid 12) := box30300_13_gram93_rightRows.map Grid.ofRows
private theorem box30300_13_gram93_right_eq : splitChild? row30300Orientation.signs box30300_13_gram93_run0 0 0 4 5 (70348035339972) true = box30300_13_gram93_right := by decide +kernel

private def box30300_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram93_left.bind (run row30300Orientation.signs 2 0x95419154))).map Grid.toRows)
private def box30300_13_gram94_run0 : Option (Grid 12) := box30300_13_gram94_run0Rows.map Grid.ofRows
private theorem box30300_13_gram94_run0_eq : (box30300_13_gram93_left.bind (run row30300Orientation.signs 2 0x95419154)) = box30300_13_gram94_run0 := by decide +kernel

private theorem box30300_13_gram94_run : box30300_13_gram93_left.bind (run row30300Orientation.signs 2 0x95419154) = box30300_13_gram94_run0 :=
  box30300_13_gram94_run0_eq

def box30300_13_gram94 : Tree 12 := .close 2 0x95419154
private theorem box30300_13_gram94_checked : box30300_13_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram94_run (by decide +kernel)

private def box30300_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram93_right.bind (run row30300Orientation.signs 6 0xa6b8b194b864b465a6549154))).map Grid.toRows)
private def box30300_13_gram95_run0 : Option (Grid 12) := box30300_13_gram95_run0Rows.map Grid.ofRows
private theorem box30300_13_gram95_run0_eq : (box30300_13_gram93_right.bind (run row30300Orientation.signs 6 0xa6b8b194b864b465a6549154)) = box30300_13_gram95_run0 := by decide +kernel

private theorem box30300_13_gram95_run : box30300_13_gram93_right.bind (run row30300Orientation.signs 6 0xa6b8b194b864b465a6549154) = box30300_13_gram95_run0 :=
  box30300_13_gram95_run0_eq

private def box30300_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram95_run0 0 0 5 6 (127684987198793) false).map Grid.toRows)
private def box30300_13_gram95_left : Option (Grid 12) := box30300_13_gram95_leftRows.map Grid.ofRows
private theorem box30300_13_gram95_left_eq : splitChild? row30300Orientation.signs box30300_13_gram95_run0 0 0 5 6 (127684987198793) false = box30300_13_gram95_left := by decide +kernel

private def box30300_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram95_run0 0 0 5 6 (127684987198793) true).map Grid.toRows)
private def box30300_13_gram95_right : Option (Grid 12) := box30300_13_gram95_rightRows.map Grid.ofRows
private theorem box30300_13_gram95_right_eq : splitChild? row30300Orientation.signs box30300_13_gram95_run0 0 0 5 6 (127684987198793) true = box30300_13_gram95_right := by decide +kernel

private def box30300_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram95_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_13_gram96_run0 : Option (Grid 12) := box30300_13_gram96_run0Rows.map Grid.ofRows
private theorem box30300_13_gram96_run0_eq : (box30300_13_gram95_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_13_gram96_run0 := by decide +kernel

private theorem box30300_13_gram96_run : box30300_13_gram95_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_13_gram96_run0 :=
  box30300_13_gram96_run0_eq

private def box30300_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram96_run0 0 0 4 5 (87213485244437) false).map Grid.toRows)
private def box30300_13_gram96_left : Option (Grid 12) := box30300_13_gram96_leftRows.map Grid.ofRows
private theorem box30300_13_gram96_left_eq : splitChild? row30300Orientation.signs box30300_13_gram96_run0 0 0 4 5 (87213485244437) false = box30300_13_gram96_left := by decide +kernel

private def box30300_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram96_run0 0 0 4 5 (87213485244437) true).map Grid.toRows)
private def box30300_13_gram96_right : Option (Grid 12) := box30300_13_gram96_rightRows.map Grid.ofRows
private theorem box30300_13_gram96_right_eq : splitChild? row30300Orientation.signs box30300_13_gram96_run0 0 0 4 5 (87213485244437) true = box30300_13_gram96_right := by decide +kernel

private def box30300_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram96_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154))).map Grid.toRows)
private def box30300_13_gram97_run0 : Option (Grid 12) := box30300_13_gram97_run0Rows.map Grid.ofRows
private theorem box30300_13_gram97_run0_eq : (box30300_13_gram96_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154)) = box30300_13_gram97_run0 := by decide +kernel

private theorem box30300_13_gram97_run : box30300_13_gram96_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154) = box30300_13_gram97_run0 :=
  box30300_13_gram97_run0_eq

private def box30300_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram97_run0 0 0 5 6 (117289848130968) false).map Grid.toRows)
private def box30300_13_gram97_left : Option (Grid 12) := box30300_13_gram97_leftRows.map Grid.ofRows
private theorem box30300_13_gram97_left_eq : splitChild? row30300Orientation.signs box30300_13_gram97_run0 0 0 5 6 (117289848130968) false = box30300_13_gram97_left := by decide +kernel

private def box30300_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram97_run0 0 0 5 6 (117289848130968) true).map Grid.toRows)
private def box30300_13_gram97_right : Option (Grid 12) := box30300_13_gram97_rightRows.map Grid.ofRows
private theorem box30300_13_gram97_right_eq : splitChild? row30300Orientation.signs box30300_13_gram97_run0 0 0 5 6 (117289848130968) true = box30300_13_gram97_right := by decide +kernel

private theorem box30300_13_gram98_run : box30300_13_gram97_left.bind (run row30300Orientation.signs 0 0x0) = box30300_13_gram97_left :=
  run_from_zero row30300Orientation.signs 0 box30300_13_gram97_left

private def box30300_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram97_left 0 0 4 5 (78780760292204) false).map Grid.toRows)
private def box30300_13_gram98_left : Option (Grid 12) := box30300_13_gram98_leftRows.map Grid.ofRows
private theorem box30300_13_gram98_left_eq : splitChild? row30300Orientation.signs box30300_13_gram97_left 0 0 4 5 (78780760292204) false = box30300_13_gram98_left := by decide +kernel

private def box30300_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram97_left 0 0 4 5 (78780760292204) true).map Grid.toRows)
private def box30300_13_gram98_right : Option (Grid 12) := box30300_13_gram98_rightRows.map Grid.ofRows
private theorem box30300_13_gram98_right_eq : splitChild? row30300Orientation.signs box30300_13_gram97_left 0 0 4 5 (78780760292204) true = box30300_13_gram98_right := by decide +kernel

private def box30300_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram98_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194986496549154))).map Grid.toRows)
private def box30300_13_gram99_run0 : Option (Grid 12) := box30300_13_gram99_run0Rows.map Grid.ofRows
private theorem box30300_13_gram99_run0_eq : (box30300_13_gram98_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194986496549154)) = box30300_13_gram99_run0 := by decide +kernel

private theorem box30300_13_gram99_run : box30300_13_gram98_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194986496549154) = box30300_13_gram99_run0 :=
  box30300_13_gram99_run0_eq

private def box30300_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram99_run0 0 0 5 6 (112092278597055) false).map Grid.toRows)
private def box30300_13_gram99_left : Option (Grid 12) := box30300_13_gram99_leftRows.map Grid.ofRows
private theorem box30300_13_gram99_left_eq : splitChild? row30300Orientation.signs box30300_13_gram99_run0 0 0 5 6 (112092278597055) false = box30300_13_gram99_left := by decide +kernel

private def box30300_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram99_run0 0 0 5 6 (112092278597055) true).map Grid.toRows)
private def box30300_13_gram99_right : Option (Grid 12) := box30300_13_gram99_rightRows.map Grid.ofRows
private theorem box30300_13_gram99_right_eq : splitChild? row30300Orientation.signs box30300_13_gram99_run0 0 0 5 6 (112092278597055) true = box30300_13_gram99_right := by decide +kernel

private def box30300_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram99_left.bind (run row30300Orientation.signs 32 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7b3a772b697b5b385a3653265316587a35362321075ba63a853a8a3653165a954a254ba61b56153619251316053a8a986b286a685826521659864856496546154))).map Grid.toRows)
private def box30300_13_gram100_run0 : Option (Grid 12) := box30300_13_gram100_run0Rows.map Grid.ofRows
private theorem box30300_13_gram100_run0_eq : (box30300_13_gram99_left.bind (run row30300Orientation.signs 32 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7b3a772b697b5b385a3653265316587a35362321075ba63a853a8a3653165a954a254ba61b56153619251316053a8a986b286a685826521659864856496546154)) = box30300_13_gram100_run0 := by decide +kernel

private def box30300_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram100_run0.bind (run row30300Orientation.signs 22 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7))).map Grid.toRows)
private def box30300_13_gram100_run32 : Option (Grid 12) := box30300_13_gram100_run32Rows.map Grid.ofRows
private theorem box30300_13_gram100_run32_eq : (box30300_13_gram100_run0.bind (run row30300Orientation.signs 22 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7)) = box30300_13_gram100_run32 := by decide +kernel

private theorem box30300_13_gram100_run : box30300_13_gram99_left.bind (run row30300Orientation.signs 54 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7b3a772b697b5b385a3653265316587a35362321075ba63a853a8a3653165a954a254ba61b56153619251316053a8a986b286a685826521659864856496546154) = box30300_13_gram100_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7b3a772b697b5b385a3653265316587a35362321075ba63a853a8a3653165a954a254ba61b56153619251316053a8a986b286a685826521659864856496546154 box30300_13_gram100_run0_eq (box30300_13_gram100_run32_eq)

def box30300_13_gram100 : Tree 12 := .close 54 0x95313120329893b7b3a797a3ba739732b3619361312093b7b3a7b385a365326553629732321063a872a893b7b3a772b697b5b385a3653265316587a35362321075ba63a853a8a3653165a954a254ba61b56153619251316053a8a986b286a685826521659864856496546154
private theorem box30300_13_gram100_checked : box30300_13_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram100_run (by decide +kernel)

private def box30300_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram99_right.bind (run row30300Orientation.signs 24 0x87b975ba63a87465a36575a46052ba61b561536150615360316053a8b896a986a68574658564a6549654615460525061))).map Grid.toRows)
private def box30300_13_gram101_run0 : Option (Grid 12) := box30300_13_gram101_run0Rows.map Grid.ofRows
private theorem box30300_13_gram101_run0_eq : (box30300_13_gram99_right.bind (run row30300Orientation.signs 24 0x87b975ba63a87465a36575a46052ba61b561536150615360316053a8b896a986a68574658564a6549654615460525061)) = box30300_13_gram101_run0 := by decide +kernel

private theorem box30300_13_gram101_run : box30300_13_gram99_right.bind (run row30300Orientation.signs 24 0x87b975ba63a87465a36575a46052ba61b561536150615360316053a8b896a986a68574658564a6549654615460525061) = box30300_13_gram101_run0 :=
  box30300_13_gram101_run0_eq

private def box30300_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram101_run0 0 0 4 5 (74564397816088) false).map Grid.toRows)
private def box30300_13_gram101_left : Option (Grid 12) := box30300_13_gram101_leftRows.map Grid.ofRows
private theorem box30300_13_gram101_left_eq : splitChild? row30300Orientation.signs box30300_13_gram101_run0 0 0 4 5 (74564397816088) false = box30300_13_gram101_left := by decide +kernel

private def box30300_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram101_run0 0 0 4 5 (74564397816088) true).map Grid.toRows)
private def box30300_13_gram101_right : Option (Grid 12) := box30300_13_gram101_rightRows.map Grid.ofRows
private theorem box30300_13_gram101_right_eq : splitChild? row30300Orientation.signs box30300_13_gram101_run0 0 0 4 5 (74564397816088) true = box30300_13_gram101_right := by decide +kernel

private def box30300_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram101_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b38597a39732b561a3619361536192513120321063a872a832a893b7b3a731a697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160))).map Grid.toRows)
private def box30300_13_gram102_run0 : Option (Grid 12) := box30300_13_gram102_run0Rows.map Grid.ofRows
private theorem box30300_13_gram102_run0_eq : (box30300_13_gram101_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b38597a39732b561a3619361536192513120321063a872a832a893b7b3a731a697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160)) = box30300_13_gram102_run0 := by decide +kernel

private def box30300_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram102_run0.bind (run row30300Orientation.signs 7 0x93b7b3a7ba85b38597a39732b561))).map Grid.toRows)
private def box30300_13_gram102_run32 : Option (Grid 12) := box30300_13_gram102_run32Rows.map Grid.ofRows
private theorem box30300_13_gram102_run32_eq : (box30300_13_gram102_run0.bind (run row30300Orientation.signs 7 0x93b7b3a7ba85b38597a39732b561)) = box30300_13_gram102_run32 := by decide +kernel

private theorem box30300_13_gram102_run : box30300_13_gram101_left.bind (run row30300Orientation.signs 39 0x93b7b3a7ba85b38597a39732b561a3619361536192513120321063a872a832a893b7b3a731a697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160) = box30300_13_gram102_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x93b7b3a7ba85b38597a39732b561a3619361536192513120321063a872a832a893b7b3a731a697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160 box30300_13_gram102_run0_eq (box30300_13_gram102_run32_eq)

def box30300_13_gram102 : Tree 12 := .close 39 0x93b7b3a7ba85b38597a39732b561a3619361536192513120321063a872a832a893b7b3a731a697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160
private theorem box30300_13_gram102_checked : box30300_13_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram102_run (by decide +kernel)

private def box30300_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram101_right.bind (run row30300Orientation.signs 32 0x95315321329031203298319893b7b3a797b5b385a36575a49254536190619360316075ba63a853a88196b586a685ba65b865746582654265216575a498648564a6549654815461546052906150619051))).map Grid.toRows)
private def box30300_13_gram103_run0 : Option (Grid 12) := box30300_13_gram103_run0Rows.map Grid.ofRows
private theorem box30300_13_gram103_run0_eq : (box30300_13_gram101_right.bind (run row30300Orientation.signs 32 0x95315321329031203298319893b7b3a797b5b385a36575a49254536190619360316075ba63a853a88196b586a685ba65b865746582654265216575a498648564a6549654815461546052906150619051)) = box30300_13_gram103_run0 := by decide +kernel

private def box30300_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram103_run0.bind (run row30300Orientation.signs 8 0x95315321329031203298319893b7b3a7))).map Grid.toRows)
private def box30300_13_gram103_run32 : Option (Grid 12) := box30300_13_gram103_run32Rows.map Grid.ofRows
private theorem box30300_13_gram103_run32_eq : (box30300_13_gram103_run0.bind (run row30300Orientation.signs 8 0x95315321329031203298319893b7b3a7)) = box30300_13_gram103_run32 := by decide +kernel

private theorem box30300_13_gram103_run : box30300_13_gram101_right.bind (run row30300Orientation.signs 40 0x95315321329031203298319893b7b3a797b5b385a36575a49254536190619360316075ba63a853a88196b586a685ba65b865746582654265216575a498648564a6549654815461546052906150619051) = box30300_13_gram103_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x95315321329031203298319893b7b3a797b5b385a36575a49254536190619360316075ba63a853a88196b586a685ba65b865746582654265216575a498648564a6549654815461546052906150619051 box30300_13_gram103_run0_eq (box30300_13_gram103_run32_eq)

def box30300_13_gram103 : Tree 12 := .close 40 0x95315321329031203298319893b7b3a797b5b385a36575a49254536190619360316075ba63a853a88196b586a685ba65b865746582654265216575a498648564a6549654815461546052906150619051
private theorem box30300_13_gram103_checked : box30300_13_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram103_run (by decide +kernel)

def box30300_13_gram101 : Tree 12 := .split 24 0x87b975ba63a87465a36575a46052ba61b561536150615360316053a8b896a986a68574658564a6549654615460525061 4 5 (74564397816088) box30300_13_gram102 box30300_13_gram103
private theorem box30300_13_gram101_checked : box30300_13_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram101_run box30300_13_gram101_left_eq box30300_13_gram101_right_eq box30300_13_gram102_checked box30300_13_gram103_checked

def box30300_13_gram99 : Tree 12 := .split 12 0x5398a3619361316061546052506193b86194986496549154 5 6 (112092278597055) box30300_13_gram100 box30300_13_gram101
private theorem box30300_13_gram99_checked : box30300_13_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram99_run box30300_13_gram99_left_eq box30300_13_gram99_right_eq box30300_13_gram100_checked box30300_13_gram101_checked

private def box30300_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram98_right.bind (run row30300Orientation.signs 32 0x536063a85398a3619361316063a8746575a49864a361316063a8a361316063a8a36150613160a1957465a95460525061a6b8a9b5b5946184b864815493b6b4658564a65496549154))).map Grid.toRows)
private def box30300_13_gram104_run0 : Option (Grid 12) := box30300_13_gram104_run0Rows.map Grid.ofRows
private theorem box30300_13_gram104_run0_eq : (box30300_13_gram98_right.bind (run row30300Orientation.signs 32 0x536063a85398a3619361316063a8746575a49864a361316063a8a361316063a8a36150613160a1957465a95460525061a6b8a9b5b5946184b864815493b6b4658564a65496549154)) = box30300_13_gram104_run0 := by decide +kernel

private def box30300_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram104_run0.bind (run row30300Orientation.signs 4 0x536063a85398a361))).map Grid.toRows)
private def box30300_13_gram104_run32 : Option (Grid 12) := box30300_13_gram104_run32Rows.map Grid.ofRows
private theorem box30300_13_gram104_run32_eq : (box30300_13_gram104_run0.bind (run row30300Orientation.signs 4 0x536063a85398a361)) = box30300_13_gram104_run32 := by decide +kernel

private theorem box30300_13_gram104_run : box30300_13_gram98_right.bind (run row30300Orientation.signs 36 0x536063a85398a3619361316063a8746575a49864a361316063a8a361316063a8a36150613160a1957465a95460525061a6b8a9b5b5946184b864815493b6b4658564a65496549154) = box30300_13_gram104_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x536063a85398a3619361316063a8746575a49864a361316063a8a361316063a8a36150613160a1957465a95460525061a6b8a9b5b5946184b864815493b6b4658564a65496549154 box30300_13_gram104_run0_eq (box30300_13_gram104_run32_eq)

private def box30300_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram104_run32 0 0 5 6 (112092278597055) false).map Grid.toRows)
private def box30300_13_gram104_left : Option (Grid 12) := box30300_13_gram104_leftRows.map Grid.ofRows
private theorem box30300_13_gram104_left_eq : splitChild? row30300Orientation.signs box30300_13_gram104_run32 0 0 5 6 (112092278597055) false = box30300_13_gram104_left := by decide +kernel

private def box30300_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram104_run32 0 0 5 6 (112092278597055) true).map Grid.toRows)
private def box30300_13_gram104_right : Option (Grid 12) := box30300_13_gram104_rightRows.map Grid.ofRows
private theorem box30300_13_gram104_right_eq : splitChild? row30300Orientation.signs box30300_13_gram104_run32 0 0 5 6 (112092278597055) true = box30300_13_gram104_right := by decide +kernel

private def box30300_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram104_left.bind (run row30300Orientation.signs 12 0xa36131606052506163a86052ba61a3615021316021656154))).map Grid.toRows)
private def box30300_13_gram105_run0 : Option (Grid 12) := box30300_13_gram105_run0Rows.map Grid.ofRows
private theorem box30300_13_gram105_run0_eq : (box30300_13_gram104_left.bind (run row30300Orientation.signs 12 0xa36131606052506163a86052ba61a3615021316021656154)) = box30300_13_gram105_run0 := by decide +kernel

private theorem box30300_13_gram105_run : box30300_13_gram104_left.bind (run row30300Orientation.signs 12 0xa36131606052506163a86052ba61a3615021316021656154) = box30300_13_gram105_run0 :=
  box30300_13_gram105_run0_eq

private def box30300_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram105_run0 0 0 4 5 (82997122768320) false).map Grid.toRows)
private def box30300_13_gram105_left : Option (Grid 12) := box30300_13_gram105_leftRows.map Grid.ofRows
private theorem box30300_13_gram105_left_eq : splitChild? row30300Orientation.signs box30300_13_gram105_run0 0 0 4 5 (82997122768320) false = box30300_13_gram105_left := by decide +kernel

private def box30300_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram105_run0 0 0 4 5 (82997122768320) true).map Grid.toRows)
private def box30300_13_gram105_right : Option (Grid 12) := box30300_13_gram105_rightRows.map Grid.ofRows
private theorem box30300_13_gram105_right_eq : splitChild? row30300Orientation.signs box30300_13_gram105_run0 0 0 4 5 (82997122768320) true = box30300_13_gram105_right := by decide +kernel

private def box30300_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram105_left.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a7709697b5b385a365316575a49254605276a15361906150619051316075ba63a853a871a5a195a985a685746582654265216575a4b59498648564a954965491546154))).map Grid.toRows)
private def box30300_13_gram106_run0 : Option (Grid 12) := box30300_13_gram106_run0Rows.map Grid.ofRows
private theorem box30300_13_gram106_run0_eq : (box30300_13_gram105_left.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a7709697b5b385a365316575a49254605276a15361906150619051316075ba63a853a871a5a195a985a685746582654265216575a4b59498648564a954965491546154)) = box30300_13_gram106_run0 := by decide +kernel

private def box30300_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram106_run0.bind (run row30300Orientation.signs 16 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a77096))).map Grid.toRows)
private def box30300_13_gram106_run32 : Option (Grid 12) := box30300_13_gram106_run32Rows.map Grid.ofRows
private theorem box30300_13_gram106_run32_eq : (box30300_13_gram106_run0.bind (run row30300Orientation.signs 16 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a77096)) = box30300_13_gram106_run32 := by decide +kernel

private theorem box30300_13_gram106_run : box30300_13_gram105_left.bind (run row30300Orientation.signs 48 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a7709697b5b385a365316575a49254605276a15361906150619051316075ba63a853a871a5a195a985a685746582654265216575a4b59498648564a954965491546154) = box30300_13_gram106_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a7709697b5b385a365316575a49254605276a15361906150619051316075ba63a853a871a5a195a985a685746582654265216575a4b59498648564a954965491546154 box30300_13_gram106_run0_eq (box30300_13_gram106_run32_eq)

def box30300_13_gram106 : Tree 12 := .close 48 0x93b7b3a7b385a3659763536276a1936171203120321063a8329893b7b3a7709697b5b385a365316575a49254605276a15361906150619051316075ba63a853a871a5a195a985a685746582654265216575a4b59498648564a954965491546154
private theorem box30300_13_gram106_checked : box30300_13_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram106_run (by decide +kernel)

private def box30300_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram105_right.bind (run row30300Orientation.signs 32 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298319893b797b571a5b38575a4b594b194b8649254815493615361316075ba63a853a842b6b286b4657465b2658265216575a49864b5648564a654965491546154))).map Grid.toRows)
private def box30300_13_gram107_run0 : Option (Grid 12) := box30300_13_gram107_run0Rows.map Grid.ofRows
private theorem box30300_13_gram107_run0_eq : (box30300_13_gram105_right.bind (run row30300Orientation.signs 32 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298319893b797b571a5b38575a4b594b194b8649254815493615361316075ba63a853a842b6b286b4657465b2658265216575a49864b5648564a654965491546154)) = box30300_13_gram107_run0 := by decide +kernel

private def box30300_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram107_run0.bind (run row30300Orientation.signs 17 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298))).map Grid.toRows)
private def box30300_13_gram107_run32 : Option (Grid 12) := box30300_13_gram107_run32Rows.map Grid.ofRows
private theorem box30300_13_gram107_run32_eq : (box30300_13_gram107_run0.bind (run row30300Orientation.signs 17 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298)) = box30300_13_gram107_run32 := by decide +kernel

private theorem box30300_13_gram107_run : box30300_13_gram105_right.bind (run row30300Orientation.signs 49 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298319893b797b571a5b38575a4b594b194b8649254815493615361316075ba63a853a842b6b286b4657465b2658265216575a49864b5648564a654965491546154) = box30300_13_gram107_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298319893b797b571a5b38575a4b594b194b8649254815493615361316075ba63a853a842b6b286b4657465b2658265216575a49864b5648564a654965491546154 box30300_13_gram107_run0_eq (box30300_13_gram107_run32_eq)

def box30300_13_gram107 : Tree 12 := .close 49 0x71b6719576939783758371838753536276a193613120321075ba87b9639853983298319893b797b571a5b38575a4b594b194b8649254815493615361316075ba63a853a842b6b286b4657465b2658265216575a49864b5648564a654965491546154
private theorem box30300_13_gram107_checked : box30300_13_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram107_run (by decide +kernel)

def box30300_13_gram105 : Tree 12 := .split 12 0xa36131606052506163a86052ba61a3615021316021656154 4 5 (82997122768320) box30300_13_gram106 box30300_13_gram107
private theorem box30300_13_gram105_checked : box30300_13_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram105_run box30300_13_gram105_left_eq box30300_13_gram105_right_eq box30300_13_gram106_checked box30300_13_gram107_checked

private def box30300_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram104_right.bind (run row30300Orientation.signs 32 0x9683639193619631312063a83298319893b797b531b5a685b3858265216575a46184b8649854925481545361316075ba63a853a885b642b6b586b286a376a6b5ba65b4657465b265826575a4b5648564a654965460525061))).map Grid.toRows)
private def box30300_13_gram108_run0 : Option (Grid 12) := box30300_13_gram108_run0Rows.map Grid.ofRows
private theorem box30300_13_gram108_run0_eq : (box30300_13_gram104_right.bind (run row30300Orientation.signs 32 0x9683639193619631312063a83298319893b797b531b5a685b3858265216575a46184b8649854925481545361316075ba63a853a885b642b6b586b286a376a6b5ba65b4657465b265826575a4b5648564a654965460525061)) = box30300_13_gram108_run0 := by decide +kernel

private def box30300_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram108_run0.bind (run row30300Orientation.signs 12 0x9683639193619631312063a83298319893b797b531b5a685))).map Grid.toRows)
private def box30300_13_gram108_run32 : Option (Grid 12) := box30300_13_gram108_run32Rows.map Grid.ofRows
private theorem box30300_13_gram108_run32_eq : (box30300_13_gram108_run0.bind (run row30300Orientation.signs 12 0x9683639193619631312063a83298319893b797b531b5a685)) = box30300_13_gram108_run32 := by decide +kernel

private theorem box30300_13_gram108_run : box30300_13_gram104_right.bind (run row30300Orientation.signs 44 0x9683639193619631312063a83298319893b797b531b5a685b3858265216575a46184b8649854925481545361316075ba63a853a885b642b6b586b286a376a6b5ba65b4657465b265826575a4b5648564a654965460525061) = box30300_13_gram108_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x9683639193619631312063a83298319893b797b531b5a685b3858265216575a46184b8649854925481545361316075ba63a853a885b642b6b586b286a376a6b5ba65b4657465b265826575a4b5648564a654965460525061 box30300_13_gram108_run0_eq (box30300_13_gram108_run32_eq)

def box30300_13_gram108 : Tree 12 := .close 44 0x9683639193619631312063a83298319893b797b531b5a685b3858265216575a46184b8649854925481545361316075ba63a853a885b642b6b586b286a376a6b5ba65b4657465b265826575a4b5648564a654965460525061
private theorem box30300_13_gram108_checked : box30300_13_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram108_run (by decide +kernel)

def box30300_13_gram104 : Tree 12 := .split 36 0x536063a85398a3619361316063a8746575a49864a361316063a8a361316063a8a36150613160a1957465a95460525061a6b8a9b5b5946184b864815493b6b4658564a65496549154 5 6 (112092278597055) box30300_13_gram105 box30300_13_gram108
private theorem box30300_13_gram104_checked : box30300_13_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram104_run box30300_13_gram104_left_eq box30300_13_gram104_right_eq box30300_13_gram105_checked box30300_13_gram108_checked

def box30300_13_gram98 : Tree 12 := .split 0 0x0 4 5 (78780760292204) box30300_13_gram99 box30300_13_gram104
private theorem box30300_13_gram98_checked : box30300_13_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram98_run box30300_13_gram98_left_eq box30300_13_gram98_right_eq box30300_13_gram99_checked box30300_13_gram104_checked

private def box30300_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram97_right.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b574b561b5a68575a4b194b86498646052a36193615061316075baa6b896b893b863a885b6b586a37674b561b5b865b465b1658564ba54a65496546052b5615061))).map Grid.toRows)
private def box30300_13_gram109_run0 : Option (Grid 12) := box30300_13_gram109_run0Rows.map Grid.ofRows
private theorem box30300_13_gram109_run0_eq : (box30300_13_gram97_right.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b574b561b5a68575a4b194b86498646052a36193615061316075baa6b896b893b863a885b6b586a37674b561b5b865b465b1658564ba54a65496546052b5615061)) = box30300_13_gram109_run0 := by decide +kernel

private def box30300_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram109_run0.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b5))).map Grid.toRows)
private def box30300_13_gram109_run32 : Option (Grid 12) := box30300_13_gram109_run32Rows.map Grid.ofRows
private theorem box30300_13_gram109_run32_eq : (box30300_13_gram109_run0.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b5)) = box30300_13_gram109_run32 := by decide +kernel

private def box30300_13_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram109_run32.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5))).map Grid.toRows)
private def box30300_13_gram109_run64 : Option (Grid 12) := box30300_13_gram109_run64Rows.map Grid.ofRows
private theorem box30300_13_gram109_run64_eq : (box30300_13_gram109_run32.bind (run row30300Orientation.signs 32 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5)) = box30300_13_gram109_run64 := by decide +kernel

private def box30300_13_gram109_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram109_run64.bind (run row30300Orientation.signs 2 0x96316390))).map Grid.toRows)
private def box30300_13_gram109_run96 : Option (Grid 12) := box30300_13_gram109_run96Rows.map Grid.ofRows
private theorem box30300_13_gram109_run96_eq : (box30300_13_gram109_run64.bind (run row30300Orientation.signs 2 0x96316390)) = box30300_13_gram109_run96 := by decide +kernel

private theorem box30300_13_gram109_run : box30300_13_gram97_right.bind (run row30300Orientation.signs 98 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b574b561b5a68575a4b194b86498646052a36193615061316075baa6b896b893b863a885b6b586a37674b561b5b865b465b1658564ba54a65496546052b5615061) = box30300_13_gram109_run96 :=
  run_from_eq row30300Orientation.signs 32 66 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b574b561b5a68575a4b194b86498646052a36193615061316075baa6b896b893b863a885b6b586a37674b561b5b865b465b1658564ba54a65496546052b5615061 box30300_13_gram109_run0_eq (run_from_eq row30300Orientation.signs 32 34 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b5 box30300_13_gram109_run32_eq (run_from_eq row30300Orientation.signs 32 2 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5 box30300_13_gram109_run64_eq (box30300_13_gram109_run96_eq)))

def box30300_13_gram109 : Tree 12 := .close 98 0x963163903160639893b7b3a73196b385a3656184986497839763906387535362605276a1ba61b5619361906150613290316087b996b863a853a893b7819697b561b531b5a195a985a685b36571b475a498648564a9549654915481546052b561b361a3615361906150619051316075ba74b996b863a853a85398ba86b5865486a9b597b574b561b5a68575a4b194b86498646052a36193615061316075baa6b896b893b863a885b6b586a37674b561b5b865b465b1658564ba54a65496546052b5615061
private theorem box30300_13_gram109_checked : box30300_13_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram109_run (by decide +kernel)

def box30300_13_gram97 : Tree 12 := .split 6 0x618481962194965491548154 5 6 (117289848130968) box30300_13_gram98 box30300_13_gram109
private theorem box30300_13_gram97_checked : box30300_13_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram97_run box30300_13_gram97_left_eq box30300_13_gram97_right_eq box30300_13_gram98_checked box30300_13_gram109_checked

private def box30300_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram96_right.bind (run row30300Orientation.signs 32 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5a1b571b5746571b475a4b594b1946184b86498646052ba61506175b974b9a6b896b893b88196a37697b561b5b865b4657465b194b5648564a654965491548154))).map Grid.toRows)
private def box30300_13_gram110_run0 : Option (Grid 12) := box30300_13_gram110_run0Rows.map Grid.ofRows
private theorem box30300_13_gram110_run0_eq : (box30300_13_gram96_right.bind (run row30300Orientation.signs 32 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5a1b571b5746571b475a4b594b1946184b86498646052ba61506175b974b9a6b896b893b88196a37697b561b5b865b4657465b194b5648564a654965491548154)) = box30300_13_gram110_run0 := by decide +kernel

private def box30300_13_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram110_run0.bind (run row30300Orientation.signs 32 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5))).map Grid.toRows)
private def box30300_13_gram110_run32 : Option (Grid 12) := box30300_13_gram110_run32Rows.map Grid.ofRows
private theorem box30300_13_gram110_run32_eq : (box30300_13_gram110_run0.bind (run row30300Orientation.signs 32 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5)) = box30300_13_gram110_run32 := by decide +kernel

private def box30300_13_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram110_run32.bind (run row30300Orientation.signs 24 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a8))).map Grid.toRows)
private def box30300_13_gram110_run64 : Option (Grid 12) := box30300_13_gram110_run64Rows.map Grid.ofRows
private theorem box30300_13_gram110_run64_eq : (box30300_13_gram110_run32.bind (run row30300Orientation.signs 24 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a8)) = box30300_13_gram110_run64 := by decide +kernel

private theorem box30300_13_gram110_run : box30300_13_gram96_right.bind (run row30300Orientation.signs 88 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5a1b571b5746571b475a4b594b1946184b86498646052ba61506175b974b9a6b896b893b88196a37697b561b5b865b4657465b194b5648564a654965491548154) = box30300_13_gram110_run64 :=
  run_from_eq row30300Orientation.signs 32 56 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5a1b571b5746571b475a4b594b1946184b86498646052ba61506175b974b9a6b896b893b88196a37697b561b5b865b4657465b194b5648564a654965491548154 box30300_13_gram110_run0_eq (run_from_eq row30300Orientation.signs 32 24 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5 box30300_13_gram110_run32_eq (box30300_13_gram110_run64_eq))

def box30300_13_gram110 : Tree 12 := .close 88 0x653232105398329893b731a721b67196b376b385b28561849864815497637163536276a1936132909360316096b863a893b78196719697b5a1b5b3859285826571b475a4b594b194986496549154605276a1b3619361906150619051316075ba74b9a6b896b863a853a8ba86548697b5a1b571b5746571b475a4b594b1946184b86498646052ba61506175b974b9a6b896b893b88196a37697b561b5b865b4657465b194b5648564a654965491548154
private theorem box30300_13_gram110_checked : box30300_13_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram110_run (by decide +kernel)

def box30300_13_gram96 : Tree 12 := .split 1 0x5486 4 5 (87213485244437) box30300_13_gram97 box30300_13_gram110
private theorem box30300_13_gram96_checked : box30300_13_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram96_run box30300_13_gram96_left_eq box30300_13_gram96_right_eq box30300_13_gram97_checked box30300_13_gram110_checked

private def box30300_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram95_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_13_gram111_run0 : Option (Grid 12) := box30300_13_gram111_run0Rows.map Grid.ofRows
private theorem box30300_13_gram111_run0_eq : (box30300_13_gram95_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_13_gram111_run0 := by decide +kernel

private theorem box30300_13_gram111_run : box30300_13_gram95_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_13_gram111_run0 :=
  box30300_13_gram111_run0_eq

def box30300_13_gram111 : Tree 12 := .close 1 0xb465
private theorem box30300_13_gram111_checked : box30300_13_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram111_run (by decide +kernel)

def box30300_13_gram95 : Tree 12 := .split 6 0xa6b8b194b864b465a6549154 5 6 (127684987198793) box30300_13_gram96 box30300_13_gram111
private theorem box30300_13_gram95_checked : box30300_13_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram93_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram95_run box30300_13_gram95_left_eq box30300_13_gram95_right_eq box30300_13_gram96_checked box30300_13_gram111_checked

def box30300_13_gram93 : Tree 12 := .split 1 0x85b6 4 5 (70348035339972) box30300_13_gram94 box30300_13_gram95
theorem box30300_13_gram93_checked : box30300_13_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram93_run box30300_13_gram93_left_eq box30300_13_gram93_right_eq box30300_13_gram94_checked box30300_13_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
