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
private def box30300_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram1_right.bind (run row30300Orientation.signs 1 0x85b6))).map Grid.toRows)
private def box30300_12_gram89_run0 : Option (Grid 12) := box30300_12_gram89_run0Rows.map Grid.ofRows
private theorem box30300_12_gram89_run0_eq : (box30300_12_gram1_right.bind (run row30300Orientation.signs 1 0x85b6)) = box30300_12_gram89_run0 := by decide +kernel

private theorem box30300_12_gram89_run : box30300_12_gram1_right.bind (run row30300Orientation.signs 1 0x85b6) = box30300_12_gram89_run0 :=
  box30300_12_gram89_run0_eq

private def box30300_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram89_run0 0 0 4 5 (69998586817056) false).map Grid.toRows)
private def box30300_12_gram89_left : Option (Grid 12) := box30300_12_gram89_leftRows.map Grid.ofRows
private theorem box30300_12_gram89_left_eq : splitChild? row30300Orientation.signs box30300_12_gram89_run0 0 0 4 5 (69998586817056) false = box30300_12_gram89_left := by decide +kernel

private def box30300_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram89_run0 0 0 4 5 (69998586817056) true).map Grid.toRows)
private def box30300_12_gram89_right : Option (Grid 12) := box30300_12_gram89_rightRows.map Grid.ofRows
private theorem box30300_12_gram89_right_eq : splitChild? row30300Orientation.signs box30300_12_gram89_run0 0 0 4 5 (69998586817056) true = box30300_12_gram89_right := by decide +kernel

private def box30300_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram89_left.bind (run row30300Orientation.signs 3 0x915454919154))).map Grid.toRows)
private def box30300_12_gram90_run0 : Option (Grid 12) := box30300_12_gram90_run0Rows.map Grid.ofRows
private theorem box30300_12_gram90_run0_eq : (box30300_12_gram89_left.bind (run row30300Orientation.signs 3 0x915454919154)) = box30300_12_gram90_run0 := by decide +kernel

private theorem box30300_12_gram90_run : box30300_12_gram89_left.bind (run row30300Orientation.signs 3 0x915454919154) = box30300_12_gram90_run0 :=
  box30300_12_gram90_run0_eq

def box30300_12_gram90 : Tree 12 := .close 3 0x915454919154
private theorem box30300_12_gram90_checked : box30300_12_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram90_run (by decide +kernel)

private def box30300_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram89_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154))).map Grid.toRows)
private def box30300_12_gram91_run0 : Option (Grid 12) := box30300_12_gram91_run0Rows.map Grid.ofRows
private theorem box30300_12_gram91_run0_eq : (box30300_12_gram89_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154)) = box30300_12_gram91_run0 := by decide +kernel

private theorem box30300_12_gram91_run : box30300_12_gram89_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154) = box30300_12_gram91_run0 :=
  box30300_12_gram91_run0_eq

private def box30300_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram91_run0 0 0 5 6 (128956357562392) false).map Grid.toRows)
private def box30300_12_gram91_left : Option (Grid 12) := box30300_12_gram91_leftRows.map Grid.ofRows
private theorem box30300_12_gram91_left_eq : splitChild? row30300Orientation.signs box30300_12_gram91_run0 0 0 5 6 (128956357562392) false = box30300_12_gram91_left := by decide +kernel

private def box30300_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram91_run0 0 0 5 6 (128956357562392) true).map Grid.toRows)
private def box30300_12_gram91_right : Option (Grid 12) := box30300_12_gram91_rightRows.map Grid.ofRows
private theorem box30300_12_gram91_right_eq : splitChild? row30300Orientation.signs box30300_12_gram91_run0 0 0 5 6 (128956357562392) true = box30300_12_gram91_right := by decide +kernel

private def box30300_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram91_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_12_gram92_run0 : Option (Grid 12) := box30300_12_gram92_run0Rows.map Grid.ofRows
private theorem box30300_12_gram92_run0_eq : (box30300_12_gram91_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_12_gram92_run0 := by decide +kernel

private theorem box30300_12_gram92_run : box30300_12_gram91_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_12_gram92_run0 :=
  box30300_12_gram92_run0_eq

private def box30300_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram92_run0 0 0 4 5 (87974727433669) false).map Grid.toRows)
private def box30300_12_gram92_left : Option (Grid 12) := box30300_12_gram92_leftRows.map Grid.ofRows
private theorem box30300_12_gram92_left_eq : splitChild? row30300Orientation.signs box30300_12_gram92_run0 0 0 4 5 (87974727433669) false = box30300_12_gram92_left := by decide +kernel

private def box30300_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram92_run0 0 0 4 5 (87974727433669) true).map Grid.toRows)
private def box30300_12_gram92_right : Option (Grid 12) := box30300_12_gram92_rightRows.map Grid.ofRows
private theorem box30300_12_gram92_right_eq : splitChild? row30300Orientation.signs box30300_12_gram92_run0 0 0 4 5 (87974727433669) true = box30300_12_gram92_right := by decide +kernel

private def box30300_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram92_left.bind (run row30300Orientation.signs 3 0x96b898649654))).map Grid.toRows)
private def box30300_12_gram93_run0 : Option (Grid 12) := box30300_12_gram93_run0Rows.map Grid.ofRows
private theorem box30300_12_gram93_run0_eq : (box30300_12_gram92_left.bind (run row30300Orientation.signs 3 0x96b898649654)) = box30300_12_gram93_run0 := by decide +kernel

private theorem box30300_12_gram93_run : box30300_12_gram92_left.bind (run row30300Orientation.signs 3 0x96b898649654) = box30300_12_gram93_run0 :=
  box30300_12_gram93_run0_eq

private def box30300_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram93_run0 0 0 5 6 (117855292195111) false).map Grid.toRows)
private def box30300_12_gram93_left : Option (Grid 12) := box30300_12_gram93_leftRows.map Grid.ofRows
private theorem box30300_12_gram93_left_eq : splitChild? row30300Orientation.signs box30300_12_gram93_run0 0 0 5 6 (117855292195111) false = box30300_12_gram93_left := by decide +kernel

private def box30300_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram93_run0 0 0 5 6 (117855292195111) true).map Grid.toRows)
private def box30300_12_gram93_right : Option (Grid 12) := box30300_12_gram93_rightRows.map Grid.ofRows
private theorem box30300_12_gram93_right_eq : splitChild? row30300Orientation.signs box30300_12_gram93_run0 0 0 5 6 (117855292195111) true = box30300_12_gram93_right := by decide +kernel

private def box30300_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram93_left.bind (run row30300Orientation.signs 4 0x21b6b28682658564))).map Grid.toRows)
private def box30300_12_gram94_run0 : Option (Grid 12) := box30300_12_gram94_run0Rows.map Grid.ofRows
private theorem box30300_12_gram94_run0_eq : (box30300_12_gram93_left.bind (run row30300Orientation.signs 4 0x21b6b28682658564)) = box30300_12_gram94_run0 := by decide +kernel

private theorem box30300_12_gram94_run : box30300_12_gram93_left.bind (run row30300Orientation.signs 4 0x21b6b28682658564) = box30300_12_gram94_run0 :=
  box30300_12_gram94_run0_eq

private def box30300_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram94_run0 0 0 4 5 (78986657125362) false).map Grid.toRows)
private def box30300_12_gram94_left : Option (Grid 12) := box30300_12_gram94_leftRows.map Grid.ofRows
private theorem box30300_12_gram94_left_eq : splitChild? row30300Orientation.signs box30300_12_gram94_run0 0 0 4 5 (78986657125362) false = box30300_12_gram94_left := by decide +kernel

private def box30300_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram94_run0 0 0 4 5 (78986657125362) true).map Grid.toRows)
private def box30300_12_gram94_right : Option (Grid 12) := box30300_12_gram94_rightRows.map Grid.ofRows
private theorem box30300_12_gram94_right_eq : splitChild? row30300Orientation.signs box30300_12_gram94_run0 0 0 4 5 (78986657125362) true = box30300_12_gram94_right := by decide +kernel

private def box30300_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram94_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194856496549154))).map Grid.toRows)
private def box30300_12_gram95_run0 : Option (Grid 12) := box30300_12_gram95_run0Rows.map Grid.ofRows
private theorem box30300_12_gram95_run0_eq : (box30300_12_gram94_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194856496549154)) = box30300_12_gram95_run0 := by decide +kernel

private theorem box30300_12_gram95_run : box30300_12_gram94_left.bind (run row30300Orientation.signs 12 0x5398a3619361316061546052506193b86194856496549154) = box30300_12_gram95_run0 :=
  box30300_12_gram95_run0_eq

private def box30300_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram95_run0 0 0 5 6 (112304759511470) false).map Grid.toRows)
private def box30300_12_gram95_left : Option (Grid 12) := box30300_12_gram95_leftRows.map Grid.ofRows
private theorem box30300_12_gram95_left_eq : splitChild? row30300Orientation.signs box30300_12_gram95_run0 0 0 5 6 (112304759511470) false = box30300_12_gram95_left := by decide +kernel

private def box30300_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram95_run0 0 0 5 6 (112304759511470) true).map Grid.toRows)
private def box30300_12_gram95_right : Option (Grid 12) := box30300_12_gram95_rightRows.map Grid.ofRows
private theorem box30300_12_gram95_right_eq : splitChild? row30300Orientation.signs box30300_12_gram95_run0 0 0 5 6 (112304759511470) true = box30300_12_gram95_right := by decide +kernel

private def box30300_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram95_left.bind (run row30300Orientation.signs 32 0x93b7b3a797a575b3ba735362b36193613120321063a8b3a7a36532653165a65353626352321063a8a36531655362321063a853a8a3653165a954ba61b5615361316053a8a986a685216598648564615460525061))).map Grid.toRows)
private def box30300_12_gram96_run0 : Option (Grid 12) := box30300_12_gram96_run0Rows.map Grid.ofRows
private theorem box30300_12_gram96_run0_eq : (box30300_12_gram95_left.bind (run row30300Orientation.signs 32 0x93b7b3a797a575b3ba735362b36193613120321063a8b3a7a36532653165a65353626352321063a8a36531655362321063a853a8a3653165a954ba61b5615361316053a8a986a685216598648564615460525061)) = box30300_12_gram96_run0 := by decide +kernel

private def box30300_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram96_run0.bind (run row30300Orientation.signs 10 0x93b7b3a797a575b3ba735362b361936131203210))).map Grid.toRows)
private def box30300_12_gram96_run32 : Option (Grid 12) := box30300_12_gram96_run32Rows.map Grid.ofRows
private theorem box30300_12_gram96_run32_eq : (box30300_12_gram96_run0.bind (run row30300Orientation.signs 10 0x93b7b3a797a575b3ba735362b361936131203210)) = box30300_12_gram96_run32 := by decide +kernel

private theorem box30300_12_gram96_run : box30300_12_gram95_left.bind (run row30300Orientation.signs 42 0x93b7b3a797a575b3ba735362b36193613120321063a8b3a7a36532653165a65353626352321063a8a36531655362321063a853a8a3653165a954ba61b5615361316053a8a986a685216598648564615460525061) = box30300_12_gram96_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x93b7b3a797a575b3ba735362b36193613120321063a8b3a7a36532653165a65353626352321063a8a36531655362321063a853a8a3653165a954ba61b5615361316053a8a986a685216598648564615460525061 box30300_12_gram96_run0_eq (box30300_12_gram96_run32_eq)

def box30300_12_gram96 : Tree 12 := .close 42 0x93b7b3a797a575b3ba735362b36193613120321063a8b3a7a36532653165a65353626352321063a8a36531655362321063a853a8a3653165a954ba61b5615361316053a8a986a685216598648564615460525061
private theorem box30300_12_gram96_checked : box30300_12_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram96_run (by decide +kernel)

private def box30300_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram95_right.bind (run row30300Orientation.signs 28 0x6052506160525061605250616052506187b96052506163a8b561a361316053a8a98697b5a685746598648564a654965461546052b5615061))).map Grid.toRows)
private def box30300_12_gram97_run0 : Option (Grid 12) := box30300_12_gram97_run0Rows.map Grid.ofRows
private theorem box30300_12_gram97_run0_eq : (box30300_12_gram95_right.bind (run row30300Orientation.signs 28 0x6052506160525061605250616052506187b96052506163a8b561a361316053a8a98697b5a685746598648564a654965461546052b5615061)) = box30300_12_gram97_run0 := by decide +kernel

private theorem box30300_12_gram97_run : box30300_12_gram95_right.bind (run row30300Orientation.signs 28 0x6052506160525061605250616052506187b96052506163a8b561a361316053a8a98697b5a685746598648564a654965461546052b5615061) = box30300_12_gram97_run0 :=
  box30300_12_gram97_run0_eq

private def box30300_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram97_run0 0 0 4 5 (74492621971209) false).map Grid.toRows)
private def box30300_12_gram97_left : Option (Grid 12) := box30300_12_gram97_leftRows.map Grid.ofRows
private theorem box30300_12_gram97_left_eq : splitChild? row30300Orientation.signs box30300_12_gram97_run0 0 0 4 5 (74492621971209) false = box30300_12_gram97_left := by decide +kernel

private def box30300_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram97_run0 0 0 4 5 (74492621971209) true).map Grid.toRows)
private def box30300_12_gram97_right : Option (Grid 12) := box30300_12_gram97_rightRows.map Grid.ofRows
private theorem box30300_12_gram97_right_eq : splitChild? row30300Orientation.signs box30300_12_gram97_run0 0 0 4 5 (74492621971209) true = box30300_12_gram97_right := by decide +kernel

private def box30300_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram97_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b385a3659732ba61b5619361536192513120321063a853a872a832a893b7b3a772b631a6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160))).map Grid.toRows)
private def box30300_12_gram98_run0 : Option (Grid 12) := box30300_12_gram98_run0Rows.map Grid.ofRows
private theorem box30300_12_gram98_run0_eq : (box30300_12_gram97_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b385a3659732ba61b5619361536192513120321063a853a872a832a893b7b3a772b631a6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160)) = box30300_12_gram98_run0 := by decide +kernel

private def box30300_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram98_run0.bind (run row30300Orientation.signs 10 0x93b7b3a7ba85b385a3659732ba61b56193615361))).map Grid.toRows)
private def box30300_12_gram98_run32 : Option (Grid 12) := box30300_12_gram98_run32Rows.map Grid.ofRows
private theorem box30300_12_gram98_run32_eq : (box30300_12_gram98_run0.bind (run row30300Orientation.signs 10 0x93b7b3a7ba85b385a3659732ba61b56193615361)) = box30300_12_gram98_run32 := by decide +kernel

private theorem box30300_12_gram98_run : box30300_12_gram97_left.bind (run row30300Orientation.signs 42 0x93b7b3a7ba85b385a3659732ba61b5619361536192513120321063a853a872a832a893b7b3a772b631a6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160) = box30300_12_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x93b7b3a7ba85b385a3659732ba61b5619361536192513120321063a853a872a832a893b7b3a772b631a6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160 box30300_12_gram98_run0_eq (box30300_12_gram98_run32_eq)

def box30300_12_gram98 : Tree 12 := .close 42 0x93b7b3a7ba85b385a3659732ba61b5619361536192513120321063a853a872a832a893b7b3a772b631a6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a9549654a2549154615453613160
private theorem box30300_12_gram98_checked : box30300_12_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram98_run (by decide +kernel)

private def box30300_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram97_right.bind (run row30300Orientation.signs 32 0x953131203298319893b7b3a797b5b385a36575a4b5949254815493615361316075ba63a853a88196b586a685ba65b865b4657465a36582654265216575a49864b5648564a6549654915461546052536150613160))).map Grid.toRows)
private def box30300_12_gram99_run0 : Option (Grid 12) := box30300_12_gram99_run0Rows.map Grid.ofRows
private theorem box30300_12_gram99_run0_eq : (box30300_12_gram97_right.bind (run row30300Orientation.signs 32 0x953131203298319893b7b3a797b5b385a36575a4b5949254815493615361316075ba63a853a88196b586a685ba65b865b4657465a36582654265216575a49864b5648564a6549654915461546052536150613160)) = box30300_12_gram99_run0 := by decide +kernel

private def box30300_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram99_run0.bind (run row30300Orientation.signs 10 0x953131203298319893b7b3a797b5b385a36575a4))).map Grid.toRows)
private def box30300_12_gram99_run32 : Option (Grid 12) := box30300_12_gram99_run32Rows.map Grid.ofRows
private theorem box30300_12_gram99_run32_eq : (box30300_12_gram99_run0.bind (run row30300Orientation.signs 10 0x953131203298319893b7b3a797b5b385a36575a4)) = box30300_12_gram99_run32 := by decide +kernel

private theorem box30300_12_gram99_run : box30300_12_gram97_right.bind (run row30300Orientation.signs 42 0x953131203298319893b7b3a797b5b385a36575a4b5949254815493615361316075ba63a853a88196b586a685ba65b865b4657465a36582654265216575a49864b5648564a6549654915461546052536150613160) = box30300_12_gram99_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x953131203298319893b7b3a797b5b385a36575a4b5949254815493615361316075ba63a853a88196b586a685ba65b865b4657465a36582654265216575a49864b5648564a6549654915461546052536150613160 box30300_12_gram99_run0_eq (box30300_12_gram99_run32_eq)

def box30300_12_gram99 : Tree 12 := .close 42 0x953131203298319893b7b3a797b5b385a36575a4b5949254815493615361316075ba63a853a88196b586a685ba65b865b4657465a36582654265216575a49864b5648564a6549654915461546052536150613160
private theorem box30300_12_gram99_checked : box30300_12_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram99_run (by decide +kernel)

def box30300_12_gram97 : Tree 12 := .split 28 0x6052506160525061605250616052506187b96052506163a8b561a361316053a8a98697b5a685746598648564a654965461546052b5615061 4 5 (74492621971209) box30300_12_gram98 box30300_12_gram99
private theorem box30300_12_gram97_checked : box30300_12_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram97_run box30300_12_gram97_left_eq box30300_12_gram97_right_eq box30300_12_gram98_checked box30300_12_gram99_checked

def box30300_12_gram95 : Tree 12 := .split 12 0x5398a3619361316061546052506193b86194856496549154 5 6 (112304759511470) box30300_12_gram96 box30300_12_gram97
private theorem box30300_12_gram95_checked : box30300_12_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram95_run box30300_12_gram95_left_eq box30300_12_gram95_right_eq box30300_12_gram96_checked box30300_12_gram97_checked

private def box30300_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram94_right.bind (run row30300Orientation.signs 16 0x93613160a6b896b893b86184b8648154605250618196b46574658564a6549154))).map Grid.toRows)
private def box30300_12_gram100_run0 : Option (Grid 12) := box30300_12_gram100_run0Rows.map Grid.ofRows
private theorem box30300_12_gram100_run0_eq : (box30300_12_gram94_right.bind (run row30300Orientation.signs 16 0x93613160a6b896b893b86184b8648154605250618196b46574658564a6549154)) = box30300_12_gram100_run0 := by decide +kernel

private theorem box30300_12_gram100_run : box30300_12_gram94_right.bind (run row30300Orientation.signs 16 0x93613160a6b896b893b86184b8648154605250618196b46574658564a6549154) = box30300_12_gram100_run0 :=
  box30300_12_gram100_run0_eq

private def box30300_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram100_run0 0 0 5 6 (112304759511470) false).map Grid.toRows)
private def box30300_12_gram100_left : Option (Grid 12) := box30300_12_gram100_leftRows.map Grid.ofRows
private theorem box30300_12_gram100_left_eq : splitChild? row30300Orientation.signs box30300_12_gram100_run0 0 0 5 6 (112304759511470) false = box30300_12_gram100_left := by decide +kernel

private def box30300_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram100_run0 0 0 5 6 (112304759511470) true).map Grid.toRows)
private def box30300_12_gram100_right : Option (Grid 12) := box30300_12_gram100_rightRows.map Grid.ofRows
private theorem box30300_12_gram100_right_eq : splitChild? row30300Orientation.signs box30300_12_gram100_run0 0 0 5 6 (112304759511470) true = box30300_12_gram100_right := by decide +kernel

private def box30300_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram100_left.bind (run row30300Orientation.signs 19 0x5360746575a46052a36150613160539860529361506150213160a98674652165986496546154))).map Grid.toRows)
private def box30300_12_gram101_run0 : Option (Grid 12) := box30300_12_gram101_run0Rows.map Grid.ofRows
private theorem box30300_12_gram101_run0_eq : (box30300_12_gram100_left.bind (run row30300Orientation.signs 19 0x5360746575a46052a36150613160539860529361506150213160a98674652165986496546154)) = box30300_12_gram101_run0 := by decide +kernel

private theorem box30300_12_gram101_run : box30300_12_gram100_left.bind (run row30300Orientation.signs 19 0x5360746575a46052a36150613160539860529361506150213160a98674652165986496546154) = box30300_12_gram101_run0 :=
  box30300_12_gram101_run0_eq

private def box30300_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram101_run0 0 0 4 5 (83480692279515) false).map Grid.toRows)
private def box30300_12_gram101_left : Option (Grid 12) := box30300_12_gram101_leftRows.map Grid.ofRows
private theorem box30300_12_gram101_left_eq : splitChild? row30300Orientation.signs box30300_12_gram101_run0 0 0 4 5 (83480692279515) false = box30300_12_gram101_left := by decide +kernel

private def box30300_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram101_run0 0 0 4 5 (83480692279515) true).map Grid.toRows)
private def box30300_12_gram101_right : Option (Grid 12) := box30300_12_gram101_rightRows.map Grid.ofRows
private theorem box30300_12_gram101_right_eq : splitChild? row30300Orientation.signs box30300_12_gram101_run0 0 0 4 5 (83480692279515) true = box30300_12_gram101_right := by decide +kernel

private def box30300_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram101_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a893b7316572a4a25492548154ba61b361a361316074b953a872b697b5a195a6857465b26582654265216575a4b594b19498648564a954965491546154))).map Grid.toRows)
private def box30300_12_gram102_run0 : Option (Grid 12) := box30300_12_gram102_run0Rows.map Grid.ofRows
private theorem box30300_12_gram102_run0_eq : (box30300_12_gram101_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a893b7316572a4a25492548154ba61b361a361316074b953a872b697b5a195a6857465b26582654265216575a4b594b19498648564a954965491546154)) = box30300_12_gram102_run0 := by decide +kernel

private def box30300_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram102_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b385a3655362973293613160))).map Grid.toRows)
private def box30300_12_gram102_run32 : Option (Grid 12) := box30300_12_gram102_run32Rows.map Grid.ofRows
private theorem box30300_12_gram102_run32_eq : (box30300_12_gram102_run0.bind (run row30300Orientation.signs 11 0x32103298319893b7b3a7b385a3655362973293613160)) = box30300_12_gram102_run32 := by decide +kernel

private theorem box30300_12_gram102_run : box30300_12_gram101_left.bind (run row30300Orientation.signs 43 0x32103298319893b7b3a7b385a3655362973293613160321063a893b7316572a4a25492548154ba61b361a361316074b953a872b697b5a195a6857465b26582654265216575a4b594b19498648564a954965491546154) = box30300_12_gram102_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x32103298319893b7b3a7b385a3655362973293613160321063a893b7316572a4a25492548154ba61b361a361316074b953a872b697b5a195a6857465b26582654265216575a4b594b19498648564a954965491546154 box30300_12_gram102_run0_eq (box30300_12_gram102_run32_eq)

def box30300_12_gram102 : Tree 12 := .close 43 0x32103298319893b7b3a7b385a3655362973293613160321063a893b7316572a4a25492548154ba61b361a361316074b953a872b697b5a195a6857465b26582654265216575a4b594b19498648564a954965491546154
private theorem box30300_12_gram102_checked : box30300_12_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram102_run (by decide +kernel)

private def box30300_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram101_right.bind (run row30300Orientation.signs 32 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b86481546052a6b176a1a361936153619061506190515021316075ba63a853a8b58671a5a195ba65b46574658265216575a4b594b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_12_gram103_run0 : Option (Grid 12) := box30300_12_gram103_run0Rows.map Grid.ofRows
private theorem box30300_12_gram103_run0_eq : (box30300_12_gram101_right.bind (run row30300Orientation.signs 32 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b86481546052a6b176a1a361936153619061506190515021316075ba63a853a8b58671a5a195ba65b46574658265216575a4b594b19498648564a954a654965491546154)) = box30300_12_gram103_run0 := by decide +kernel

private def box30300_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram103_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b8648154))).map Grid.toRows)
private def box30300_12_gram103_run32 : Option (Grid 12) := box30300_12_gram103_run32Rows.map Grid.ofRows
private theorem box30300_12_gram103_run32_eq : (box30300_12_gram103_run0.bind (run row30300Orientation.signs 32 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b8648154)) = box30300_12_gram103_run32 := by decide +kernel

private def box30300_12_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram103_run32.bind (run row30300Orientation.signs 6 0x3210329893b731b7b3a77196))).map Grid.toRows)
private def box30300_12_gram103_run64 : Option (Grid 12) := box30300_12_gram103_run64Rows.map Grid.ofRows
private theorem box30300_12_gram103_run64_eq : (box30300_12_gram103_run32.bind (run row30300Orientation.signs 6 0x3210329893b731b7b3a77196)) = box30300_12_gram103_run64 := by decide +kernel

private theorem box30300_12_gram103_run : box30300_12_gram101_right.bind (run row30300Orientation.signs 70 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b86481546052a6b176a1a361936153619061506190515021316075ba63a853a8b58671a5a195ba65b46574658265216575a4b594b19498648564a954a654965491546154) = box30300_12_gram103_run64 :=
  run_from_eq row30300Orientation.signs 32 38 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b86481546052a6b176a1a361936153619061506190515021316075ba63a853a8b58671a5a195ba65b46574658265216575a4b594b19498648564a954a654965491546154 box30300_12_gram103_run0_eq (run_from_eq row30300Orientation.signs 32 6 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b8648154 box30300_12_gram103_run32_eq (box30300_12_gram103_run64_eq))

def box30300_12_gram103 : Tree 12 := .close 70 0x3210329893b731b7b3a77196b385a36592547183976387535362a6b176a193617120321075ba87b963a85398319893b772b642b6709697b5b385b2653165216575a4b594b1946184b86481546052a6b176a1a361936153619061506190515021316075ba63a853a8b58671a5a195ba65b46574658265216575a4b594b19498648564a954a654965491546154
private theorem box30300_12_gram103_checked : box30300_12_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram103_run (by decide +kernel)

def box30300_12_gram101 : Tree 12 := .split 19 0x5360746575a46052a36150613160539860529361506150213160a98674652165986496546154 4 5 (83480692279515) box30300_12_gram102 box30300_12_gram103
private theorem box30300_12_gram101_checked : box30300_12_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram101_run box30300_12_gram101_left_eq box30300_12_gram101_right_eq box30300_12_gram102_checked box30300_12_gram103_checked

private def box30300_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram100_right.bind (run row30300Orientation.signs 32 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b86498549254815493615361906190515360316075ba96b863a853a8539885b642b6b586b286a376a6b5ba65b865b4657465b2658265b16575a49864b5648564a654965460525061))).map Grid.toRows)
private def box30300_12_gram104_run0 : Option (Grid 12) := box30300_12_gram104_run0Rows.map Grid.ofRows
private theorem box30300_12_gram104_run0_eq : (box30300_12_gram100_right.bind (run row30300Orientation.signs 32 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b86498549254815493615361906190515360316075ba96b863a853a8539885b642b6b586b286a376a6b5ba65b865b4657465b2658265b16575a49864b5648564a654965460525061)) = box30300_12_gram104_run0 := by decide +kernel

private def box30300_12_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram104_run0.bind (run row30300Orientation.signs 32 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b864985492548154))).map Grid.toRows)
private def box30300_12_gram104_run32 : Option (Grid 12) := box30300_12_gram104_run32Rows.map Grid.ofRows
private theorem box30300_12_gram104_run32_eq : (box30300_12_gram104_run0.bind (run row30300Orientation.signs 32 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b864985492548154)) = box30300_12_gram104_run32 := by decide +kernel

private def box30300_12_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram104_run32.bind (run row30300Orientation.signs 4 0x31b7b3a771b67196))).map Grid.toRows)
private def box30300_12_gram104_run64 : Option (Grid 12) := box30300_12_gram104_run64Rows.map Grid.ofRows
private theorem box30300_12_gram104_run64_eq : (box30300_12_gram104_run32.bind (run row30300Orientation.signs 4 0x31b7b3a771b67196)) = box30300_12_gram104_run64 := by decide +kernel

private theorem box30300_12_gram104_run : box30300_12_gram100_right.bind (run row30300Orientation.signs 68 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b86498549254815493615361906190515360316075ba96b863a853a8539885b642b6b586b286a376a6b5ba65b865b4657465b2658265b16575a49864b5648564a654965460525061) = box30300_12_gram104_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b86498549254815493615361906190515360316075ba96b863a853a8539885b642b6b586b286a376a6b5ba65b865b4657465b2658265b16575a49864b5648564a654965460525061 box30300_12_gram104_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b864985492548154 box30300_12_gram104_run32_eq (box30300_12_gram104_run64_eq))

def box30300_12_gram104 : Tree 12 := .close 68 0x31b7b3a771b6719676a57195b385a36576939783758371838753536293613290312087b996b863a83298319893b797b5a685b385a3658265216575a4b1946184b86498549254815493615361906190515360316075ba96b863a853a8539885b642b6b586b286a376a6b5ba65b865b4657465b2658265b16575a49864b5648564a654965460525061
private theorem box30300_12_gram104_checked : box30300_12_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram104_run (by decide +kernel)

def box30300_12_gram100 : Tree 12 := .split 16 0x93613160a6b896b893b86184b8648154605250618196b46574658564a6549154 5 6 (112304759511470) box30300_12_gram101 box30300_12_gram104
private theorem box30300_12_gram100_checked : box30300_12_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram100_run box30300_12_gram100_left_eq box30300_12_gram100_right_eq box30300_12_gram101_checked box30300_12_gram104_checked

def box30300_12_gram94 : Tree 12 := .split 4 0x21b6b28682658564 4 5 (78986657125362) box30300_12_gram95 box30300_12_gram100
private theorem box30300_12_gram94_checked : box30300_12_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram94_run box30300_12_gram94_left_eq box30300_12_gram94_right_eq box30300_12_gram95_checked box30300_12_gram100_checked

private def box30300_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram93_right.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486a9b574b561b5a68575a4b194b8649864ba54605293615061316075ba96b893b853a885b6b586a37661b5ba65b865b4657465b1658564a65496546052b5615061))).map Grid.toRows)
private def box30300_12_gram105_run0 : Option (Grid 12) := box30300_12_gram105_run0Rows.map Grid.ofRows
private theorem box30300_12_gram105_run0_eq : (box30300_12_gram93_right.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486a9b574b561b5a68575a4b194b8649864ba54605293615061316075ba96b893b853a885b6b586a37661b5ba65b865b4657465b1658564a65496546052b5615061)) = box30300_12_gram105_run0 := by decide +kernel

private def box30300_12_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram105_run0.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486))).map Grid.toRows)
private def box30300_12_gram105_run32 : Option (Grid 12) := box30300_12_gram105_run32Rows.map Grid.ofRows
private theorem box30300_12_gram105_run32_eq : (box30300_12_gram105_run0.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486)) = box30300_12_gram105_run32 := by decide +kernel

private def box30300_12_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram105_run32.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b6))).map Grid.toRows)
private def box30300_12_gram105_run64 : Option (Grid 12) := box30300_12_gram105_run64Rows.map Grid.ofRows
private theorem box30300_12_gram105_run64_eq : (box30300_12_gram105_run32.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b6)) = box30300_12_gram105_run64 := by decide +kernel

private def box30300_12_gram105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram105_run64.bind (run row30300Orientation.signs 15 0xb18771b6719687937693976371638753536276b193613290716031607130))).map Grid.toRows)
private def box30300_12_gram105_run96 : Option (Grid 12) := box30300_12_gram105_run96Rows.map Grid.ofRows
private theorem box30300_12_gram105_run96_eq : (box30300_12_gram105_run64.bind (run row30300Orientation.signs 15 0xb18771b6719687937693976371638753536276b193613290716031607130)) = box30300_12_gram105_run96 := by decide +kernel

private theorem box30300_12_gram105_run : box30300_12_gram93_right.bind (run row30300Orientation.signs 111 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486a9b574b561b5a68575a4b194b8649864ba54605293615061316075ba96b893b853a885b6b586a37661b5ba65b865b4657465b1658564a65496546052b5615061) = box30300_12_gram105_run96 :=
  run_from_eq row30300Orientation.signs 32 79 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486a9b574b561b5a68575a4b194b8649864ba54605293615061316075ba96b893b853a885b6b586a37661b5ba65b865b4657465b1658564a65496546052b5615061 box30300_12_gram105_run0_eq (run_from_eq row30300Orientation.signs 32 47 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486 box30300_12_gram105_run32_eq (run_from_eq row30300Orientation.signs 32 15 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b6 box30300_12_gram105_run64_eq (box30300_12_gram105_run96_eq)))

def box30300_12_gram105 : Tree 12 := .close 111 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a893b73196709697b5b365a36571b475a461849864925470839063605253b176a1ba61b561b36190615061316075ba87b974b996b863a853a893b742b681968096b28697b574b561b531b5a195a985a685b365b265826575a498648564a9549654915481546052b561b361a361906150619051316096b863a853985486a9b574b561b5a68575a4b194b8649864ba54605293615061316075ba96b893b853a885b6b586a37661b5ba65b865b4657465b1658564a65496546052b5615061
private theorem box30300_12_gram105_checked : box30300_12_gram105.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram105_run (by decide +kernel)

def box30300_12_gram93 : Tree 12 := .split 3 0x96b898649654 5 6 (117855292195111) box30300_12_gram94 box30300_12_gram105
private theorem box30300_12_gram93_checked : box30300_12_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram93_run box30300_12_gram93_left_eq box30300_12_gram93_right_eq box30300_12_gram94_checked box30300_12_gram105_checked

private def box30300_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram92_right.bind (run row30300Orientation.signs 32 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465826596b475a4b594b1946184b8649864915481546052506175baa6b896b893b88196ba86b5865486a37661b5b865b4657465b1949864b5648564a65496549154))).map Grid.toRows)
private def box30300_12_gram106_run0 : Option (Grid 12) := box30300_12_gram106_run0Rows.map Grid.ofRows
private theorem box30300_12_gram106_run0_eq : (box30300_12_gram92_right.bind (run row30300Orientation.signs 32 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465826596b475a4b594b1946184b8649864915481546052506175baa6b896b893b88196ba86b5865486a37661b5b865b4657465b1949864b5648564a65496549154)) = box30300_12_gram106_run0 := by decide +kernel

private def box30300_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram106_run0.bind (run row30300Orientation.signs 32 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465))).map Grid.toRows)
private def box30300_12_gram106_run32 : Option (Grid 12) := box30300_12_gram106_run32Rows.map Grid.ofRows
private theorem box30300_12_gram106_run32_eq : (box30300_12_gram106_run0.bind (run row30300Orientation.signs 32 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465)) = box30300_12_gram106_run32 := by decide +kernel

private def box30300_12_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram106_run32.bind (run row30300Orientation.signs 31 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a193619061))).map Grid.toRows)
private def box30300_12_gram106_run64 : Option (Grid 12) := box30300_12_gram106_run64Rows.map Grid.ofRows
private theorem box30300_12_gram106_run64_eq : (box30300_12_gram106_run32.bind (run row30300Orientation.signs 31 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a193619061)) = box30300_12_gram106_run64 := by decide +kernel

private theorem box30300_12_gram106_run : box30300_12_gram92_right.bind (run row30300Orientation.signs 95 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465826596b475a4b594b1946184b8649864915481546052506175baa6b896b893b88196ba86b5865486a37661b5b865b4657465b1949864b5648564a65496549154) = box30300_12_gram106_run64 :=
  run_from_eq row30300Orientation.signs 32 63 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465826596b475a4b594b1946184b8649864915481546052506175baa6b896b893b88196ba86b5865486a37661b5b865b4657465b1949864b5648564a65496549154 box30300_12_gram106_run0_eq (run_from_eq row30300Orientation.signs 32 31 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465 box30300_12_gram106_run32_eq (box30300_12_gram106_run64_eq))

def box30300_12_gram106 : Tree 12 := .close 95 0xb397b37697a5a985b3859385986476548593758353629361329087b974b996b8539893b73196a986b376b38592859864965497639063536276a19361906132909360316096b863a893b797b5a1b5b385928571b475a46184986485646052b3619361906150619051316075ba74b9a6b896b863a853a88196ba8697b57465826596b475a4b594b1946184b8649864915481546052506175baa6b896b893b88196ba86b5865486a37661b5b865b4657465b1949864b5648564a65496549154
private theorem box30300_12_gram106_checked : box30300_12_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram106_run (by decide +kernel)

def box30300_12_gram92 : Tree 12 := .split 1 0x5486 4 5 (87974727433669) box30300_12_gram93 box30300_12_gram106
private theorem box30300_12_gram92_checked : box30300_12_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram92_run box30300_12_gram92_left_eq box30300_12_gram92_right_eq box30300_12_gram93_checked box30300_12_gram106_checked

private def box30300_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram91_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_12_gram107_run0 : Option (Grid 12) := box30300_12_gram107_run0Rows.map Grid.ofRows
private theorem box30300_12_gram107_run0_eq : (box30300_12_gram91_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_12_gram107_run0 := by decide +kernel

private theorem box30300_12_gram107_run : box30300_12_gram91_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_12_gram107_run0 :=
  box30300_12_gram107_run0_eq

def box30300_12_gram107 : Tree 12 := .close 1 0xb465
private theorem box30300_12_gram107_checked : box30300_12_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram107_run (by decide +kernel)

def box30300_12_gram91 : Tree 12 := .split 4 0xb194b465a6549154 5 6 (128956357562392) box30300_12_gram92 box30300_12_gram107
private theorem box30300_12_gram91_checked : box30300_12_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram89_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram91_run box30300_12_gram91_left_eq box30300_12_gram91_right_eq box30300_12_gram92_checked box30300_12_gram107_checked

def box30300_12_gram89 : Tree 12 := .split 1 0x85b6 4 5 (69998586817056) box30300_12_gram90 box30300_12_gram91
theorem box30300_12_gram89_checked : box30300_12_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram89_run box30300_12_gram89_left_eq box30300_12_gram89_right_eq box30300_12_gram90_checked box30300_12_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
