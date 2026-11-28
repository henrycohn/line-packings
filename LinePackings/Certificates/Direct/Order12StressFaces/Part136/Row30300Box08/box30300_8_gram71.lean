module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061))).map Grid.toRows)
private def box30300_8_gram71_run0 : Option (Grid 12) := box30300_8_gram71_run0Rows.map Grid.ofRows
private theorem box30300_8_gram71_run0_eq : (box30300_8_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061)) = box30300_8_gram71_run0 := by decide +kernel

private theorem box30300_8_gram71_run : box30300_8_gram1_right.bind (run row30300Orientation.signs 4 0x85b6b16560525061) = box30300_8_gram71_run0 :=
  box30300_8_gram71_run0_eq

private def box30300_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram71_run0 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box30300_8_gram71_left : Option (Grid 12) := box30300_8_gram71_leftRows.map Grid.ofRows
private theorem box30300_8_gram71_left_eq : splitChild? row30300Orientation.signs box30300_8_gram71_run0 0 0 4 5 (68451477373796) false = box30300_8_gram71_left := by decide +kernel

private def box30300_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram71_run0 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box30300_8_gram71_right : Option (Grid 12) := box30300_8_gram71_rightRows.map Grid.ofRows
private theorem box30300_8_gram71_right_eq : splitChild? row30300Orientation.signs box30300_8_gram71_run0 0 0 4 5 (68451477373796) true = box30300_8_gram71_right := by decide +kernel

private def box30300_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram71_left.bind (run row30300Orientation.signs 18 0x96b891545491986496549154549191545491915454919154549191545491a94121949154))).map Grid.toRows)
private def box30300_8_gram72_run0 : Option (Grid 12) := box30300_8_gram72_run0Rows.map Grid.ofRows
private theorem box30300_8_gram72_run0_eq : (box30300_8_gram71_left.bind (run row30300Orientation.signs 18 0x96b891545491986496549154549191545491915454919154549191545491a94121949154)) = box30300_8_gram72_run0 := by decide +kernel

private theorem box30300_8_gram72_run : box30300_8_gram71_left.bind (run row30300Orientation.signs 18 0x96b891545491986496549154549191545491915454919154549191545491a94121949154) = box30300_8_gram72_run0 :=
  box30300_8_gram72_run0_eq

private def box30300_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram72_run0 0 0 5 6 (130431417946597) false).map Grid.toRows)
private def box30300_8_gram72_left : Option (Grid 12) := box30300_8_gram72_leftRows.map Grid.ofRows
private theorem box30300_8_gram72_left_eq : splitChild? row30300Orientation.signs box30300_8_gram72_run0 0 0 5 6 (130431417946597) false = box30300_8_gram72_left := by decide +kernel

private def box30300_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram72_run0 0 0 5 6 (130431417946597) true).map Grid.toRows)
private def box30300_8_gram72_right : Option (Grid 12) := box30300_8_gram72_rightRows.map Grid.ofRows
private theorem box30300_8_gram72_right_eq : splitChild? row30300Orientation.signs box30300_8_gram72_run0 0 0 5 6 (130431417946597) true = box30300_8_gram72_right := by decide +kernel

private def box30300_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram72_left.bind (run row30300Orientation.signs 17 0x6154a6b1549193613160a195b194a954a25491546154549193b8b496619498649654))).map Grid.toRows)
private def box30300_8_gram73_run0 : Option (Grid 12) := box30300_8_gram73_run0Rows.map Grid.ofRows
private theorem box30300_8_gram73_run0_eq : (box30300_8_gram72_left.bind (run row30300Orientation.signs 17 0x6154a6b1549193613160a195b194a954a25491546154549193b8b496619498649654)) = box30300_8_gram73_run0 := by decide +kernel

private theorem box30300_8_gram73_run : box30300_8_gram72_left.bind (run row30300Orientation.signs 17 0x6154a6b1549193613160a195b194a954a25491546154549193b8b496619498649654) = box30300_8_gram73_run0 :=
  box30300_8_gram73_run0_eq

private def box30300_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram73_run0 0 0 5 6 (118283490281535) false).map Grid.toRows)
private def box30300_8_gram73_left : Option (Grid 12) := box30300_8_gram73_leftRows.map Grid.ofRows
private theorem box30300_8_gram73_left_eq : splitChild? row30300Orientation.signs box30300_8_gram73_run0 0 0 5 6 (118283490281535) false = box30300_8_gram73_left := by decide +kernel

private def box30300_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram73_run0 0 0 5 6 (118283490281535) true).map Grid.toRows)
private def box30300_8_gram73_right : Option (Grid 12) := box30300_8_gram73_rightRows.map Grid.ofRows
private theorem box30300_8_gram73_right_eq : splitChild? row30300Orientation.signs box30300_8_gram73_run0 0 0 5 6 (118283490281535) true = box30300_8_gram73_right := by decide +kernel

private def box30300_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram73_left.bind (run row30300Orientation.signs 14 0x532121303120321053a832a831a6a685a2858265216585646154a361))).map Grid.toRows)
private def box30300_8_gram74_run0 : Option (Grid 12) := box30300_8_gram74_run0Rows.map Grid.ofRows
private theorem box30300_8_gram74_run0_eq : (box30300_8_gram73_left.bind (run row30300Orientation.signs 14 0x532121303120321053a832a831a6a685a2858265216585646154a361)) = box30300_8_gram74_run0 := by decide +kernel

private theorem box30300_8_gram74_run : box30300_8_gram73_left.bind (run row30300Orientation.signs 14 0x532121303120321053a832a831a6a685a2858265216585646154a361) = box30300_8_gram74_run0 :=
  box30300_8_gram74_run0_eq

def box30300_8_gram74 : Tree 12 := .close 14 0x532121303120321053a832a831a6a685a2858265216585646154a361
private theorem box30300_8_gram74_checked : box30300_8_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram74_run (by decide +kernel)

private def box30300_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram73_right.bind (run row30300Orientation.signs 32 0x953131606398319893b7b3a797b5b385b59481546052ba61a361936153615061316075ba63a853a85398b4968196a685b1659864b5648564a654965461546052ba61a3615061a651))).map Grid.toRows)
private def box30300_8_gram75_run0 : Option (Grid 12) := box30300_8_gram75_run0Rows.map Grid.ofRows
private theorem box30300_8_gram75_run0_eq : (box30300_8_gram73_right.bind (run row30300Orientation.signs 32 0x953131606398319893b7b3a797b5b385b59481546052ba61a361936153615061316075ba63a853a85398b4968196a685b1659864b5648564a654965461546052ba61a3615061a651)) = box30300_8_gram75_run0 := by decide +kernel

private def box30300_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram75_run0.bind (run row30300Orientation.signs 4 0x9531316063983198))).map Grid.toRows)
private def box30300_8_gram75_run32 : Option (Grid 12) := box30300_8_gram75_run32Rows.map Grid.ofRows
private theorem box30300_8_gram75_run32_eq : (box30300_8_gram75_run0.bind (run row30300Orientation.signs 4 0x9531316063983198)) = box30300_8_gram75_run32 := by decide +kernel

private theorem box30300_8_gram75_run : box30300_8_gram73_right.bind (run row30300Orientation.signs 36 0x953131606398319893b7b3a797b5b385b59481546052ba61a361936153615061316075ba63a853a85398b4968196a685b1659864b5648564a654965461546052ba61a3615061a651) = box30300_8_gram75_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x953131606398319893b7b3a797b5b385b59481546052ba61a361936153615061316075ba63a853a85398b4968196a685b1659864b5648564a654965461546052ba61a3615061a651 box30300_8_gram75_run0_eq (box30300_8_gram75_run32_eq)

def box30300_8_gram75 : Tree 12 := .close 36 0x953131606398319893b7b3a797b5b385b59481546052ba61a361936153615061316075ba63a853a85398b4968196a685b1659864b5648564a654965461546052ba61a3615061a651
private theorem box30300_8_gram75_checked : box30300_8_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram73_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram75_run (by decide +kernel)

def box30300_8_gram73 : Tree 12 := .split 17 0x6154a6b1549193613160a195b194a954a25491546154549193b8b496619498649654 5 6 (118283490281535) box30300_8_gram74 box30300_8_gram75
private theorem box30300_8_gram73_checked : box30300_8_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram73_run box30300_8_gram73_left_eq box30300_8_gram73_right_eq box30300_8_gram74_checked box30300_8_gram75_checked

private def box30300_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram72_right.bind (run row30300Orientation.signs 2 0xb5645491))).map Grid.toRows)
private def box30300_8_gram76_run0 : Option (Grid 12) := box30300_8_gram76_run0Rows.map Grid.ofRows
private theorem box30300_8_gram76_run0_eq : (box30300_8_gram72_right.bind (run row30300Orientation.signs 2 0xb5645491)) = box30300_8_gram76_run0 := by decide +kernel

private theorem box30300_8_gram76_run : box30300_8_gram72_right.bind (run row30300Orientation.signs 2 0xb5645491) = box30300_8_gram76_run0 :=
  box30300_8_gram76_run0_eq

def box30300_8_gram76 : Tree 12 := .close 2 0xb5645491
private theorem box30300_8_gram76_checked : box30300_8_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram76_run (by decide +kernel)

def box30300_8_gram72 : Tree 12 := .split 18 0x96b891545491986496549154549191545491915454919154549191545491a94121949154 5 6 (130431417946597) box30300_8_gram73 box30300_8_gram76
private theorem box30300_8_gram72_checked : box30300_8_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram72_run box30300_8_gram72_left_eq box30300_8_gram72_right_eq box30300_8_gram73_checked box30300_8_gram76_checked

private def box30300_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram71_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_8_gram77_run0 : Option (Grid 12) := box30300_8_gram77_run0Rows.map Grid.ofRows
private theorem box30300_8_gram77_run0_eq : (box30300_8_gram71_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_8_gram77_run0 := by decide +kernel

private theorem box30300_8_gram77_run : box30300_8_gram71_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_8_gram77_run0 :=
  box30300_8_gram77_run0_eq

private def box30300_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram77_run0 0 0 5 6 (133636691275364) false).map Grid.toRows)
private def box30300_8_gram77_left : Option (Grid 12) := box30300_8_gram77_leftRows.map Grid.ofRows
private theorem box30300_8_gram77_left_eq : splitChild? row30300Orientation.signs box30300_8_gram77_run0 0 0 5 6 (133636691275364) false = box30300_8_gram77_left := by decide +kernel

private def box30300_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram77_run0 0 0 5 6 (133636691275364) true).map Grid.toRows)
private def box30300_8_gram77_right : Option (Grid 12) := box30300_8_gram77_rightRows.map Grid.ofRows
private theorem box30300_8_gram77_right_eq : splitChild? row30300Orientation.signs box30300_8_gram77_run0 0 0 5 6 (133636691275364) true = box30300_8_gram77_right := by decide +kernel

private def box30300_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram77_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_8_gram78_run0 : Option (Grid 12) := box30300_8_gram78_run0Rows.map Grid.ofRows
private theorem box30300_8_gram78_run0_eq : (box30300_8_gram77_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_8_gram78_run0 := by decide +kernel

private theorem box30300_8_gram78_run : box30300_8_gram77_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_8_gram78_run0 :=
  box30300_8_gram78_run0_eq

private def box30300_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram78_run0 0 0 4 5 (90848936921025) false).map Grid.toRows)
private def box30300_8_gram78_left : Option (Grid 12) := box30300_8_gram78_leftRows.map Grid.ofRows
private theorem box30300_8_gram78_left_eq : splitChild? row30300Orientation.signs box30300_8_gram78_run0 0 0 4 5 (90848936921025) false = box30300_8_gram78_left := by decide +kernel

private def box30300_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram78_run0 0 0 4 5 (90848936921025) true).map Grid.toRows)
private def box30300_8_gram78_right : Option (Grid 12) := box30300_8_gram78_rightRows.map Grid.ofRows
private theorem box30300_8_gram78_right_eq : splitChild? row30300Orientation.signs box30300_8_gram78_run0 0 0 4 5 (90848936921025) true = box30300_8_gram78_right := by decide +kernel

private def box30300_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram78_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_8_gram79_run0 : Option (Grid 12) := box30300_8_gram79_run0Rows.map Grid.ofRows
private theorem box30300_8_gram79_run0_eq : (box30300_8_gram78_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_8_gram79_run0 := by decide +kernel

private theorem box30300_8_gram79_run : box30300_8_gram78_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_8_gram79_run0 :=
  box30300_8_gram79_run0_eq

private def box30300_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram79_run0 0 0 5 6 (119886126945918) false).map Grid.toRows)
private def box30300_8_gram79_left : Option (Grid 12) := box30300_8_gram79_leftRows.map Grid.ofRows
private theorem box30300_8_gram79_left_eq : splitChild? row30300Orientation.signs box30300_8_gram79_run0 0 0 5 6 (119886126945918) false = box30300_8_gram79_left := by decide +kernel

private def box30300_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram79_run0 0 0 5 6 (119886126945918) true).map Grid.toRows)
private def box30300_8_gram79_right : Option (Grid 12) := box30300_8_gram79_rightRows.map Grid.ofRows
private theorem box30300_8_gram79_right_eq : splitChild? row30300Orientation.signs box30300_8_gram79_run0 0 0 5 6 (119886126945918) true = box30300_8_gram79_right := by decide +kernel

private theorem box30300_8_gram80_run : box30300_8_gram79_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram79_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram79_left

private def box30300_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram79_left 0 0 4 5 (79650207147410) false).map Grid.toRows)
private def box30300_8_gram80_left : Option (Grid 12) := box30300_8_gram80_leftRows.map Grid.ofRows
private theorem box30300_8_gram80_left_eq : splitChild? row30300Orientation.signs box30300_8_gram79_left 0 0 4 5 (79650207147410) false = box30300_8_gram80_left := by decide +kernel

private def box30300_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram79_left 0 0 4 5 (79650207147410) true).map Grid.toRows)
private def box30300_8_gram80_right : Option (Grid 12) := box30300_8_gram80_rightRows.map Grid.ofRows
private theorem box30300_8_gram80_right_eq : splitChild? row30300Orientation.signs box30300_8_gram79_left 0 0 4 5 (79650207147410) true = box30300_8_gram80_right := by decide +kernel

private def box30300_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram80_left.bind (run row30300Orientation.signs 13 0x6052506196b8a19561849864a9548154a9418196856496549154))).map Grid.toRows)
private def box30300_8_gram81_run0 : Option (Grid 12) := box30300_8_gram81_run0Rows.map Grid.ofRows
private theorem box30300_8_gram81_run0_eq : (box30300_8_gram80_left.bind (run row30300Orientation.signs 13 0x6052506196b8a19561849864a9548154a9418196856496549154)) = box30300_8_gram81_run0 := by decide +kernel

private theorem box30300_8_gram81_run : box30300_8_gram80_left.bind (run row30300Orientation.signs 13 0x6052506196b8a19561849864a9548154a9418196856496549154) = box30300_8_gram81_run0 :=
  box30300_8_gram81_run0_eq

private def box30300_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram81_run0 0 0 5 6 (113010844781195) false).map Grid.toRows)
private def box30300_8_gram81_left : Option (Grid 12) := box30300_8_gram81_leftRows.map Grid.ofRows
private theorem box30300_8_gram81_left_eq : splitChild? row30300Orientation.signs box30300_8_gram81_run0 0 0 5 6 (113010844781195) false = box30300_8_gram81_left := by decide +kernel

private def box30300_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram81_run0 0 0 5 6 (113010844781195) true).map Grid.toRows)
private def box30300_8_gram81_right : Option (Grid 12) := box30300_8_gram81_rightRows.map Grid.ofRows
private theorem box30300_8_gram81_right_eq : splitChild? row30300Orientation.signs box30300_8_gram81_run0 0 0 5 6 (113010844781195) true = box30300_8_gram81_right := by decide +kernel

private def box30300_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram81_left.bind (run row30300Orientation.signs 23 0xa4324351312032104365326531655361312063a853a832a8a265a254a361316031a6a68582654265216585646154))).map Grid.toRows)
private def box30300_8_gram82_run0 : Option (Grid 12) := box30300_8_gram82_run0Rows.map Grid.ofRows
private theorem box30300_8_gram82_run0_eq : (box30300_8_gram81_left.bind (run row30300Orientation.signs 23 0xa4324351312032104365326531655361312063a853a832a8a265a254a361316031a6a68582654265216585646154)) = box30300_8_gram82_run0 := by decide +kernel

private theorem box30300_8_gram82_run : box30300_8_gram81_left.bind (run row30300Orientation.signs 23 0xa4324351312032104365326531655361312063a853a832a8a265a254a361316031a6a68582654265216585646154) = box30300_8_gram82_run0 :=
  box30300_8_gram82_run0_eq

def box30300_8_gram82 : Tree 12 := .close 23 0xa4324351312032104365326531655361312063a853a832a8a265a254a361316031a6a68582654265216585646154
private theorem box30300_8_gram82_checked : box30300_8_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram81_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram82_run (by decide +kernel)

private def box30300_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram81_right.bind (run row30300Orientation.signs 27 0x60525061605250616052ba61b5615061615453a85398b19461848154a3619361316093b88196b465619498648564a654965460525061))).map Grid.toRows)
private def box30300_8_gram83_run0 : Option (Grid 12) := box30300_8_gram83_run0Rows.map Grid.ofRows
private theorem box30300_8_gram83_run0_eq : (box30300_8_gram81_right.bind (run row30300Orientation.signs 27 0x60525061605250616052ba61b5615061615453a85398b19461848154a3619361316093b88196b465619498648564a654965460525061)) = box30300_8_gram83_run0 := by decide +kernel

private theorem box30300_8_gram83_run : box30300_8_gram81_right.bind (run row30300Orientation.signs 27 0x60525061605250616052ba61b5615061615453a85398b19461848154a3619361316093b88196b465619498648564a654965460525061) = box30300_8_gram83_run0 :=
  box30300_8_gram83_run0_eq

private def box30300_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram83_run0 0 0 4 5 (74050842260603) false).map Grid.toRows)
private def box30300_8_gram83_left : Option (Grid 12) := box30300_8_gram83_leftRows.map Grid.ofRows
private theorem box30300_8_gram83_left_eq : splitChild? row30300Orientation.signs box30300_8_gram83_run0 0 0 4 5 (74050842260603) false = box30300_8_gram83_left := by decide +kernel

private def box30300_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram83_run0 0 0 4 5 (74050842260603) true).map Grid.toRows)
private def box30300_8_gram83_right : Option (Grid 12) := box30300_8_gram83_rightRows.map Grid.ofRows
private theorem box30300_8_gram83_right_eq : splitChild? row30300Orientation.signs box30300_8_gram83_run0 0 0 4 5 (74050842260603) true = box30300_8_gram83_right := by decide +kernel

private def box30300_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram83_left.bind (run row30300Orientation.signs 23 0x2051503153213120321053a832a8a3b731a6a195ba85a685b385a285826521658564a954a2546154a36153613160))).map Grid.toRows)
private def box30300_8_gram84_run0 : Option (Grid 12) := box30300_8_gram84_run0Rows.map Grid.ofRows
private theorem box30300_8_gram84_run0_eq : (box30300_8_gram83_left.bind (run row30300Orientation.signs 23 0x2051503153213120321053a832a8a3b731a6a195ba85a685b385a285826521658564a954a2546154a36153613160)) = box30300_8_gram84_run0 := by decide +kernel

private theorem box30300_8_gram84_run : box30300_8_gram83_left.bind (run row30300Orientation.signs 23 0x2051503153213120321053a832a8a3b731a6a195ba85a685b385a285826521658564a954a2546154a36153613160) = box30300_8_gram84_run0 :=
  box30300_8_gram84_run0_eq

def box30300_8_gram84 : Tree 12 := .close 23 0x2051503153213120321053a832a8a3b731a6a195ba85a685b385a285826521658564a954a2546154a36153613160
private theorem box30300_8_gram84_checked : box30300_8_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram84_run (by decide +kernel)

private def box30300_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram83_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5b3853165b5949254a3619361536190619051316075ba63a853a872a8a195a685b46582654265316521659864b5648564a954a6549654a25491546154a3613160))).map Grid.toRows)
private def box30300_8_gram85_run0 : Option (Grid 12) := box30300_8_gram85_run0Rows.map Grid.ofRows
private theorem box30300_8_gram85_run0_eq : (box30300_8_gram83_right.bind (run row30300Orientation.signs 32 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5b3853165b5949254a3619361536190619051316075ba63a853a872a8a195a685b46582654265316521659864b5648564a954a6549654a25491546154a3613160)) = box30300_8_gram85_run0 := by decide +kernel

private def box30300_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram85_run0.bind (run row30300Orientation.signs 18 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5))).map Grid.toRows)
private def box30300_8_gram85_run32 : Option (Grid 12) := box30300_8_gram85_run32Rows.map Grid.ofRows
private theorem box30300_8_gram85_run32_eq : (box30300_8_gram85_run0.bind (run row30300Orientation.signs 18 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5)) = box30300_8_gram85_run32 := by decide +kernel

private theorem box30300_8_gram85_run : box30300_8_gram83_right.bind (run row30300Orientation.signs 50 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5b3853165b5949254a3619361536190619051316075ba63a853a872a8a195a685b46582654265316521659864b5648564a954a6549654a25491546154a3613160) = box30300_8_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5b3853165b5949254a3619361536190619051316075ba63a853a872a8a195a685b46582654265316521659864b5648564a954a6549654a25491546154a3613160 box30300_8_gram85_run0_eq (box30300_8_gram85_run32_eq)

def box30300_8_gram85 : Tree 12 := .close 50 0xa9739763a95353626352973276a1a3619361a631329031206398329893b7b3a797b571a5b3853165b5949254a3619361536190619051316075ba63a853a872a8a195a685b46582654265316521659864b5648564a954a6549654a25491546154a3613160
private theorem box30300_8_gram85_checked : box30300_8_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram85_run (by decide +kernel)

def box30300_8_gram83 : Tree 12 := .split 27 0x60525061605250616052ba61b5615061615453a85398b19461848154a3619361316093b88196b465619498648564a654965460525061 4 5 (74050842260603) box30300_8_gram84 box30300_8_gram85
private theorem box30300_8_gram83_checked : box30300_8_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram83_run box30300_8_gram83_left_eq box30300_8_gram83_right_eq box30300_8_gram84_checked box30300_8_gram85_checked

def box30300_8_gram81 : Tree 12 := .split 13 0x6052506196b8a19561849864a9548154a9418196856496549154 5 6 (113010844781195) box30300_8_gram82 box30300_8_gram83
private theorem box30300_8_gram81_checked : box30300_8_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram81_run box30300_8_gram81_left_eq box30300_8_gram81_right_eq box30300_8_gram82_checked box30300_8_gram83_checked

private def box30300_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram80_right.bind (run row30300Orientation.signs 20 0x618493b88196a6b1b361b594b194b864986431603120b286b46582658564a6549654915481542154))).map Grid.toRows)
private def box30300_8_gram86_run0 : Option (Grid 12) := box30300_8_gram86_run0Rows.map Grid.ofRows
private theorem box30300_8_gram86_run0_eq : (box30300_8_gram80_right.bind (run row30300Orientation.signs 20 0x618493b88196a6b1b361b594b194b864986431603120b286b46582658564a6549654915481542154)) = box30300_8_gram86_run0 := by decide +kernel

private theorem box30300_8_gram86_run : box30300_8_gram80_right.bind (run row30300Orientation.signs 20 0x618493b88196a6b1b361b594b194b864986431603120b286b46582658564a6549654915481542154) = box30300_8_gram86_run0 :=
  box30300_8_gram86_run0_eq

private def box30300_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram86_run0 0 0 5 6 (113010844781195) false).map Grid.toRows)
private def box30300_8_gram86_left : Option (Grid 12) := box30300_8_gram86_leftRows.map Grid.ofRows
private theorem box30300_8_gram86_left_eq : splitChild? row30300Orientation.signs box30300_8_gram86_run0 0 0 5 6 (113010844781195) false = box30300_8_gram86_left := by decide +kernel

private def box30300_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram86_run0 0 0 5 6 (113010844781195) true).map Grid.toRows)
private def box30300_8_gram86_right : Option (Grid 12) := box30300_8_gram86_rightRows.map Grid.ofRows
private theorem box30300_8_gram86_right_eq : splitChild? row30300Orientation.signs box30300_8_gram86_run0 0 0 5 6 (113010844781195) true = box30300_8_gram86_right := by decide +kernel

private def box30300_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram86_left.bind (run row30300Orientation.signs 12 0xa36193613160a195a9546052a9425061925442b6b265a265))).map Grid.toRows)
private def box30300_8_gram87_run0 : Option (Grid 12) := box30300_8_gram87_run0Rows.map Grid.ofRows
private theorem box30300_8_gram87_run0_eq : (box30300_8_gram86_left.bind (run row30300Orientation.signs 12 0xa36193613160a195a9546052a9425061925442b6b265a265)) = box30300_8_gram87_run0 := by decide +kernel

private theorem box30300_8_gram87_run : box30300_8_gram86_left.bind (run row30300Orientation.signs 12 0xa36193613160a195a9546052a9425061925442b6b265a265) = box30300_8_gram87_run0 :=
  box30300_8_gram87_run0_eq

private def box30300_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram87_run0 0 0 4 5 (85249572034217) false).map Grid.toRows)
private def box30300_8_gram87_left : Option (Grid 12) := box30300_8_gram87_leftRows.map Grid.ofRows
private theorem box30300_8_gram87_left_eq : splitChild? row30300Orientation.signs box30300_8_gram87_run0 0 0 4 5 (85249572034217) false = box30300_8_gram87_left := by decide +kernel

private def box30300_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram87_run0 0 0 4 5 (85249572034217) true).map Grid.toRows)
private def box30300_8_gram87_right : Option (Grid 12) := box30300_8_gram87_rightRows.map Grid.ofRows
private theorem box30300_8_gram87_right_eq : splitChild? row30300Orientation.signs box30300_8_gram87_run0 0 0 4 5 (85249572034217) true = box30300_8_gram87_right := by decide +kernel

private def box30300_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram87_left.bind (run row30300Orientation.signs 32 0x93b7b3a793a5b3855362a342973293613120321063a853a872a832a893b7b3a772b6b29697b5b38543854365a2653165a2549254ba61a3615361316053a85398a195a685826542652165b59498648564a954965491546154))).map Grid.toRows)
private def box30300_8_gram88_run0 : Option (Grid 12) := box30300_8_gram88_run0Rows.map Grid.ofRows
private theorem box30300_8_gram88_run0_eq : (box30300_8_gram87_left.bind (run row30300Orientation.signs 32 0x93b7b3a793a5b3855362a342973293613120321063a853a872a832a893b7b3a772b6b29697b5b38543854365a2653165a2549254ba61a3615361316053a85398a195a685826542652165b59498648564a954965491546154)) = box30300_8_gram88_run0 := by decide +kernel

private def box30300_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram88_run0.bind (run row30300Orientation.signs 12 0x93b7b3a793a5b3855362a342973293613120321063a853a8))).map Grid.toRows)
private def box30300_8_gram88_run32 : Option (Grid 12) := box30300_8_gram88_run32Rows.map Grid.ofRows
private theorem box30300_8_gram88_run32_eq : (box30300_8_gram88_run0.bind (run row30300Orientation.signs 12 0x93b7b3a793a5b3855362a342973293613120321063a853a8)) = box30300_8_gram88_run32 := by decide +kernel

private theorem box30300_8_gram88_run : box30300_8_gram87_left.bind (run row30300Orientation.signs 44 0x93b7b3a793a5b3855362a342973293613120321063a853a872a832a893b7b3a772b6b29697b5b38543854365a2653165a2549254ba61a3615361316053a85398a195a685826542652165b59498648564a954965491546154) = box30300_8_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x93b7b3a793a5b3855362a342973293613120321063a853a872a832a893b7b3a772b6b29697b5b38543854365a2653165a2549254ba61a3615361316053a85398a195a685826542652165b59498648564a954965491546154 box30300_8_gram88_run0_eq (box30300_8_gram88_run32_eq)

def box30300_8_gram88 : Tree 12 := .close 44 0x93b7b3a793a5b3855362a342973293613120321063a853a872a832a893b7b3a772b6b29697b5b38543854365a2653165a2549254ba61a3615361316053a85398a195a685826542652165b59498648564a954965491546154
private theorem box30300_8_gram88_checked : box30300_8_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram88_run (by decide +kernel)

private def box30300_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba96b863a853a8539842b671a57465b265b594b1946184b86481546052a6b1a36193615061316075baa195ba65b465b594b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_8_gram89_run0 : Option (Grid 12) := box30300_8_gram89_run0Rows.map Grid.ofRows
private theorem box30300_8_gram89_run0_eq : (box30300_8_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba96b863a853a8539842b671a57465b265b594b1946184b86481546052a6b1a36193615061316075baa195ba65b465b594b19461848564a954a654965491548154)) = box30300_8_gram89_run0 := by decide +kernel

private def box30300_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram89_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba))).map Grid.toRows)
private def box30300_8_gram89_run32 : Option (Grid 12) := box30300_8_gram89_run32Rows.map Grid.ofRows
private theorem box30300_8_gram89_run32_eq : (box30300_8_gram89_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba)) = box30300_8_gram89_run32 := by decide +kernel

private def box30300_8_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram89_run32.bind (run row30300Orientation.signs 2 0x93b7b3a7))).map Grid.toRows)
private def box30300_8_gram89_run64 : Option (Grid 12) := box30300_8_gram89_run64Rows.map Grid.ofRows
private theorem box30300_8_gram89_run64_eq : (box30300_8_gram89_run32.bind (run row30300Orientation.signs 2 0x93b7b3a7)) = box30300_8_gram89_run64 := by decide +kernel

private theorem box30300_8_gram89_run : box30300_8_gram87_right.bind (run row30300Orientation.signs 66 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba96b863a853a8539842b671a57465b265b594b1946184b86481546052a6b1a36193615061316075baa195ba65b465b594b19461848564a954a654965491548154) = box30300_8_gram89_run64 :=
  run_from_eq row30300Orientation.signs 32 34 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba96b863a853a8539842b671a57465b265b594b1946184b86481546052a6b1a36193615061316075baa195ba65b465b594b19461848564a954a654965491548154 box30300_8_gram89_run0_eq (run_from_eq row30300Orientation.signs 32 2 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba box30300_8_gram89_run32_eq (box30300_8_gram89_run64_eq))

def box30300_8_gram89 : Tree 12 := .close 66 0x93b7b3a7a395b3859763536276a1936132909760316063a893b7b3a7709697b571a5b38575a4925470636052a6b176a1ba61a361936153619061506190515360316075ba96b863a853a8539842b671a57465b265b594b1946184b86481546052a6b1a36193615061316075baa195ba65b465b594b19461848564a954a654965491548154
private theorem box30300_8_gram89_checked : box30300_8_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram89_run (by decide +kernel)

def box30300_8_gram87 : Tree 12 := .split 12 0xa36193613160a195a9546052a9425061925442b6b265a265 4 5 (85249572034217) box30300_8_gram88 box30300_8_gram89
private theorem box30300_8_gram87_checked : box30300_8_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram87_run box30300_8_gram87_left_eq box30300_8_gram87_right_eq box30300_8_gram88_checked box30300_8_gram89_checked

private def box30300_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram86_right.bind (run row30300Orientation.signs 32 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b571a5a195a68575a4b1946184b8649864a9548154a361936190619051316075baa6b896b885b6a986b586ba65b865b4657465b1658564a65496546052b5615061))).map Grid.toRows)
private def box30300_8_gram90_run0 : Option (Grid 12) := box30300_8_gram90_run0Rows.map Grid.ofRows
private theorem box30300_8_gram90_run0_eq : (box30300_8_gram86_right.bind (run row30300Orientation.signs 32 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b571a5a195a68575a4b1946184b8649864a9548154a361936190619051316075baa6b896b885b6a986b586ba65b865b4657465b1658564a65496546052b5615061)) = box30300_8_gram90_run0 := by decide +kernel

private def box30300_8_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram90_run0.bind (run row30300Orientation.signs 32 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b5))).map Grid.toRows)
private def box30300_8_gram90_run32 : Option (Grid 12) := box30300_8_gram90_run32Rows.map Grid.ofRows
private theorem box30300_8_gram90_run32_eq : (box30300_8_gram90_run0.bind (run row30300Orientation.signs 32 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b5)) = box30300_8_gram90_run32 := by decide +kernel

private def box30300_8_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram90_run32.bind (run row30300Orientation.signs 4 0x63b7b38576939763))).map Grid.toRows)
private def box30300_8_gram90_run64 : Option (Grid 12) := box30300_8_gram90_run64Rows.map Grid.ofRows
private theorem box30300_8_gram90_run64_eq : (box30300_8_gram90_run32.bind (run row30300Orientation.signs 4 0x63b7b38576939763)) = box30300_8_gram90_run64 := by decide +kernel

private theorem box30300_8_gram90_run : box30300_8_gram86_right.bind (run row30300Orientation.signs 68 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b571a5a195a68575a4b1946184b8649864a9548154a361936190619051316075baa6b896b885b6a986b586ba65b865b4657465b1658564a65496546052b5615061) = box30300_8_gram90_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b571a5a195a68575a4b1946184b8649864a9548154a361936190619051316075baa6b896b885b6a986b586ba65b865b4657465b1658564a65496546052b5615061 box30300_8_gram90_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b5 box30300_8_gram90_run32_eq (box30300_8_gram90_run64_eq))

def box30300_8_gram90 : Tree 12 := .close 68 0x63b7b38576939763536276b19361329071603160713096b863a853a893b7b3a7709697b5b385316575a47083605276a1a361536190615061316087b963a853a85398809697b574b571a5a195a68575a4b1946184b8649864a9548154a361936190619051316075baa6b896b885b6a986b586ba65b865b4657465b1658564a65496546052b5615061
private theorem box30300_8_gram90_checked : box30300_8_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram86_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram90_run (by decide +kernel)

def box30300_8_gram86 : Tree 12 := .split 20 0x618493b88196a6b1b361b594b194b864986431603120b286b46582658564a6549654915481542154 5 6 (113010844781195) box30300_8_gram87 box30300_8_gram90
private theorem box30300_8_gram86_checked : box30300_8_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram86_run box30300_8_gram86_left_eq box30300_8_gram86_right_eq box30300_8_gram87_checked box30300_8_gram90_checked

def box30300_8_gram80 : Tree 12 := .split 0 0x0 4 5 (79650207147410) box30300_8_gram81 box30300_8_gram86
private theorem box30300_8_gram80_checked : box30300_8_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram80_run box30300_8_gram80_left_eq box30300_8_gram80_right_eq box30300_8_gram81_checked box30300_8_gram86_checked

private def box30300_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram79_right.bind (run row30300Orientation.signs 32 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b863a853a853988196a685618498648564965491548154a3619361316096b85486a685b1946184b8649864815485b693b68196b465b1658564a654965460525061))).map Grid.toRows)
private def box30300_8_gram91_run0 : Option (Grid 12) := box30300_8_gram91_run0Rows.map Grid.ofRows
private theorem box30300_8_gram91_run0_eq : (box30300_8_gram79_right.bind (run row30300Orientation.signs 32 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b863a853a853988196a685618498648564965491548154a3619361316096b85486a685b1946184b8649864815485b693b68196b465b1658564a654965460525061)) = box30300_8_gram91_run0 := by decide +kernel

private def box30300_8_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram91_run0.bind (run row30300Orientation.signs 32 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b8))).map Grid.toRows)
private def box30300_8_gram91_run32 : Option (Grid 12) := box30300_8_gram91_run32Rows.map Grid.ofRows
private theorem box30300_8_gram91_run32_eq : (box30300_8_gram91_run0.bind (run row30300Orientation.signs 32 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b8)) = box30300_8_gram91_run32 := by decide +kernel

private def box30300_8_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram91_run32.bind (run row30300Orientation.signs 21 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290))).map Grid.toRows)
private def box30300_8_gram91_run64 : Option (Grid 12) := box30300_8_gram91_run64Rows.map Grid.ofRows
private theorem box30300_8_gram91_run64_eq : (box30300_8_gram91_run32.bind (run row30300Orientation.signs 21 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290)) = box30300_8_gram91_run64 := by decide +kernel

private theorem box30300_8_gram91_run : box30300_8_gram79_right.bind (run row30300Orientation.signs 85 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b863a853a853988196a685618498648564965491548154a3619361316096b85486a685b1946184b8649864815485b693b68196b465b1658564a654965460525061) = box30300_8_gram91_run64 :=
  run_from_eq row30300Orientation.signs 32 53 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b863a853a853988196a685618498648564965491548154a3619361316096b85486a685b1946184b8649864815485b693b68196b465b1658564a654965460525061 box30300_8_gram91_run0_eq (run_from_eq row30300Orientation.signs 32 21 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b8 box30300_8_gram91_run32_eq (box30300_8_gram91_run64_eq))

def box30300_8_gram91 : Tree 12 := .close 85 0x93b7b3a797a5a39575b35362b36193613290316093b7b3a73196a365a954906353626052b36190613290316093b7b3a7a98697b59864906350636052b561b361a36190615341316075ba43b996b893b797b531b5b36561849864906350636052ba61b561b361506196b863a853a853988196a685618498648564965491548154a3619361316096b85486a685b1946184b8649864815485b693b68196b465b1658564a654965460525061
private theorem box30300_8_gram91_checked : box30300_8_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram91_run (by decide +kernel)

def box30300_8_gram79 : Tree 12 := .split 2 0x21949154 5 6 (119886126945918) box30300_8_gram80 box30300_8_gram91
private theorem box30300_8_gram79_checked : box30300_8_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram79_run box30300_8_gram79_left_eq box30300_8_gram79_right_eq box30300_8_gram80_checked box30300_8_gram91_checked

private def box30300_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram78_right.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b893b863a853a88196ba8697b5a1b581b5746575a4b594b1946184b86498648154a6b1ba61905175ba8196ba86b5865486a376b4657465b1948564a65496549154))).map Grid.toRows)
private def box30300_8_gram92_run0 : Option (Grid 12) := box30300_8_gram92_run0Rows.map Grid.ofRows
private theorem box30300_8_gram92_run0_eq : (box30300_8_gram78_right.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b893b863a853a88196ba8697b5a1b581b5746575a4b594b1946184b86498648154a6b1ba61905175ba8196ba86b5865486a376b4657465b1948564a65496549154)) = box30300_8_gram92_run0 := by decide +kernel

private def box30300_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram92_run0.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b8))).map Grid.toRows)
private def box30300_8_gram92_run32 : Option (Grid 12) := box30300_8_gram92_run32Rows.map Grid.ofRows
private theorem box30300_8_gram92_run32_eq : (box30300_8_gram92_run0.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b8)) = box30300_8_gram92_run32 := by decide +kernel

private def box30300_8_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram92_run32.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061))).map Grid.toRows)
private def box30300_8_gram92_run64 : Option (Grid 12) := box30300_8_gram92_run64Rows.map Grid.ofRows
private theorem box30300_8_gram92_run64_eq : (box30300_8_gram92_run32.bind (run row30300Orientation.signs 32 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061)) = box30300_8_gram92_run64 := by decide +kernel

private def box30300_8_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram92_run64.bind (run row30300Orientation.signs 22 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b385))).map Grid.toRows)
private def box30300_8_gram92_run96 : Option (Grid 12) := box30300_8_gram92_run96Rows.map Grid.ofRows
private theorem box30300_8_gram92_run96_eq : (box30300_8_gram92_run64.bind (run row30300Orientation.signs 22 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b385)) = box30300_8_gram92_run96 := by decide +kernel

private theorem box30300_8_gram92_run : box30300_8_gram78_right.bind (run row30300Orientation.signs 118 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b893b863a853a88196ba8697b5a1b581b5746575a4b594b1946184b86498648154a6b1ba61905175ba8196ba86b5865486a376b4657465b1948564a65496549154) = box30300_8_gram92_run96 :=
  run_from_eq row30300Orientation.signs 32 86 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b893b863a853a88196ba8697b5a1b581b5746575a4b594b1946184b86498648154a6b1ba61905175ba8196ba86b5865486a376b4657465b1948564a65496549154 box30300_8_gram92_run0_eq (run_from_eq row30300Orientation.signs 32 54 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b8 box30300_8_gram92_run32_eq (run_from_eq row30300Orientation.signs 32 22 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061 box30300_8_gram92_run64_eq (box30300_8_gram92_run96_eq)))

def box30300_8_gram92 : Tree 12 := .close 118 0x519491849154815485935463916398534392438253626352653293613290539893b742b681963196b376b3859864976390635362605276a19361906150613290316096b863a853a8b29893b73196b37697b5a1b571b475a4618498649063605276a1ba61b361a36190615061316074b996b863a893b74396819697b5a1b5b385b2857465826571b475a4b194618498648564965491546052ba61b361a36193615061316075ba74b9a6b896b893b863a853a88196ba8697b5a1b581b5746575a4b594b1946184b86498648154a6b1ba61905175ba8196ba86b5865486a376b4657465b1948564a65496549154
private theorem box30300_8_gram92_checked : box30300_8_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram92_run (by decide +kernel)

def box30300_8_gram78 : Tree 12 := .split 1 0x5486 4 5 (90848936921025) box30300_8_gram79 box30300_8_gram92
private theorem box30300_8_gram78_checked : box30300_8_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram78_run box30300_8_gram78_left_eq box30300_8_gram78_right_eq box30300_8_gram79_checked box30300_8_gram92_checked

private def box30300_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram77_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_8_gram93_run0 : Option (Grid 12) := box30300_8_gram93_run0Rows.map Grid.ofRows
private theorem box30300_8_gram93_run0_eq : (box30300_8_gram77_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_8_gram93_run0 := by decide +kernel

private theorem box30300_8_gram93_run : box30300_8_gram77_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_8_gram93_run0 :=
  box30300_8_gram93_run0_eq

def box30300_8_gram93 : Tree 12 := .close 1 0xb465
private theorem box30300_8_gram93_checked : box30300_8_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram93_run (by decide +kernel)

def box30300_8_gram77 : Tree 12 := .split 2 0xb465a654 5 6 (133636691275364) box30300_8_gram78 box30300_8_gram93
private theorem box30300_8_gram77_checked : box30300_8_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram77_run box30300_8_gram77_left_eq box30300_8_gram77_right_eq box30300_8_gram78_checked box30300_8_gram93_checked

def box30300_8_gram71 : Tree 12 := .split 4 0x85b6b16560525061 4 5 (68451477373796) box30300_8_gram72 box30300_8_gram77
theorem box30300_8_gram71_checked : box30300_8_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram71_run box30300_8_gram71_left_eq box30300_8_gram71_right_eq box30300_8_gram72_checked box30300_8_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
