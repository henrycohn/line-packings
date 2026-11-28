module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram1_right.bind (run row30300Orientation.signs 1 0x85b6))).map Grid.toRows)
private def box30300_6_gram63_run0 : Option (Grid 12) := box30300_6_gram63_run0Rows.map Grid.ofRows
private theorem box30300_6_gram63_run0_eq : (box30300_6_gram1_right.bind (run row30300Orientation.signs 1 0x85b6)) = box30300_6_gram63_run0 := by decide +kernel

private theorem box30300_6_gram63_run : box30300_6_gram1_right.bind (run row30300Orientation.signs 1 0x85b6) = box30300_6_gram63_run0 :=
  box30300_6_gram63_run0_eq

private def box30300_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram63_run0 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box30300_6_gram63_left : Option (Grid 12) := box30300_6_gram63_leftRows.map Grid.ofRows
private theorem box30300_6_gram63_left_eq : splitChild? row30300Orientation.signs box30300_6_gram63_run0 0 0 4 5 (66641564686244) false = box30300_6_gram63_left := by decide +kernel

private def box30300_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram63_run0 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box30300_6_gram63_right : Option (Grid 12) := box30300_6_gram63_rightRows.map Grid.ofRows
private theorem box30300_6_gram63_right_eq : splitChild? row30300Orientation.signs box30300_6_gram63_run0 0 0 4 5 (66641564686244) true = box30300_6_gram63_right := by decide +kernel

private def box30300_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154))).map Grid.toRows)
private def box30300_6_gram64_run0 : Option (Grid 12) := box30300_6_gram64_run0Rows.map Grid.ofRows
private theorem box30300_6_gram64_run0_eq : (box30300_6_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154)) = box30300_6_gram64_run0 := by decide +kernel

private theorem box30300_6_gram64_run : box30300_6_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154) = box30300_6_gram64_run0 :=
  box30300_6_gram64_run0_eq

private def box30300_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram64_run0 0 0 5 6 (132641883414823) false).map Grid.toRows)
private def box30300_6_gram64_left : Option (Grid 12) := box30300_6_gram64_leftRows.map Grid.ofRows
private theorem box30300_6_gram64_left_eq : splitChild? row30300Orientation.signs box30300_6_gram64_run0 0 0 5 6 (132641883414823) false = box30300_6_gram64_left := by decide +kernel

private def box30300_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram64_run0 0 0 5 6 (132641883414823) true).map Grid.toRows)
private def box30300_6_gram64_right : Option (Grid 12) := box30300_6_gram64_rightRows.map Grid.ofRows
private theorem box30300_6_gram64_right_eq : splitChild? row30300Orientation.signs box30300_6_gram64_run0 0 0 5 6 (132641883414823) true = box30300_6_gram64_right := by decide +kernel

private def box30300_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram64_left.bind (run row30300Orientation.signs 31 0x5491b361a3613160a195b594b194a954a654a25491546154215460525491506191546154549193b8b4966184965491548154549181968564965491545491))).map Grid.toRows)
private def box30300_6_gram65_run0 : Option (Grid 12) := box30300_6_gram65_run0Rows.map Grid.ofRows
private theorem box30300_6_gram65_run0_eq : (box30300_6_gram64_left.bind (run row30300Orientation.signs 31 0x5491b361a3613160a195b594b194a954a654a25491546154215460525491506191546154549193b8b4966184965491548154549181968564965491545491)) = box30300_6_gram65_run0 := by decide +kernel

private theorem box30300_6_gram65_run : box30300_6_gram64_left.bind (run row30300Orientation.signs 31 0x5491b361a3613160a195b594b194a954a654a25491546154215460525491506191546154549193b8b4966184965491548154549181968564965491545491) = box30300_6_gram65_run0 :=
  box30300_6_gram65_run0_eq

private def box30300_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram65_run0 0 0 5 6 (119218109009967) false).map Grid.toRows)
private def box30300_6_gram65_left : Option (Grid 12) := box30300_6_gram65_leftRows.map Grid.ofRows
private theorem box30300_6_gram65_left_eq : splitChild? row30300Orientation.signs box30300_6_gram65_run0 0 0 5 6 (119218109009967) false = box30300_6_gram65_left := by decide +kernel

private def box30300_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram65_run0 0 0 5 6 (119218109009967) true).map Grid.toRows)
private def box30300_6_gram65_right : Option (Grid 12) := box30300_6_gram65_rightRows.map Grid.ofRows
private theorem box30300_6_gram65_right_eq : splitChild? row30300Orientation.signs box30300_6_gram65_run0 0 0 5 6 (119218109009967) true = box30300_6_gram65_right := by decide +kernel

private def box30300_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram65_left.bind (run row30300Orientation.signs 11 0x312032a8a3b731a6ba85a685a2858265216585646154))).map Grid.toRows)
private def box30300_6_gram66_run0 : Option (Grid 12) := box30300_6_gram66_run0Rows.map Grid.ofRows
private theorem box30300_6_gram66_run0_eq : (box30300_6_gram65_left.bind (run row30300Orientation.signs 11 0x312032a8a3b731a6ba85a685a2858265216585646154)) = box30300_6_gram66_run0 := by decide +kernel

private theorem box30300_6_gram66_run : box30300_6_gram65_left.bind (run row30300Orientation.signs 11 0x312032a8a3b731a6ba85a685a2858265216585646154) = box30300_6_gram66_run0 :=
  box30300_6_gram66_run0_eq

def box30300_6_gram66 : Tree 12 := .close 11 0x312032a8a3b731a6ba85a685a2858265216585646154
private theorem box30300_6_gram66_checked : box30300_6_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram66_run (by decide +kernel)

private def box30300_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram65_right.bind (run row30300Orientation.signs 22 0x93b8b39893b7b3a797b5b594ba54ba61b361a36193613160a685b4659864b5648564a6549654615460525061))).map Grid.toRows)
private def box30300_6_gram67_run0 : Option (Grid 12) := box30300_6_gram67_run0Rows.map Grid.ofRows
private theorem box30300_6_gram67_run0_eq : (box30300_6_gram65_right.bind (run row30300Orientation.signs 22 0x93b8b39893b7b3a797b5b594ba54ba61b361a36193613160a685b4659864b5648564a6549654615460525061)) = box30300_6_gram67_run0 := by decide +kernel

private theorem box30300_6_gram67_run : box30300_6_gram65_right.bind (run row30300Orientation.signs 22 0x93b8b39893b7b3a797b5b594ba54ba61b361a36193613160a685b4659864b5648564a6549654615460525061) = box30300_6_gram67_run0 :=
  box30300_6_gram67_run0_eq

def box30300_6_gram67 : Tree 12 := .close 22 0x93b8b39893b7b3a797b5b594ba54ba61b361a36193613160a685b4659864b5648564a6549654615460525061
private theorem box30300_6_gram67_checked : box30300_6_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram67_run (by decide +kernel)

def box30300_6_gram65 : Tree 12 := .split 31 0x5491b361a3613160a195b594b194a954a654a25491546154215460525491506191546154549193b8b4966184965491548154549181968564965491545491 5 6 (119218109009967) box30300_6_gram66 box30300_6_gram67
private theorem box30300_6_gram65_checked : box30300_6_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram65_run box30300_6_gram65_left_eq box30300_6_gram65_right_eq box30300_6_gram66_checked box30300_6_gram67_checked

private def box30300_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491))).map Grid.toRows)
private def box30300_6_gram68_run0 : Option (Grid 12) := box30300_6_gram68_run0Rows.map Grid.ofRows
private theorem box30300_6_gram68_run0_eq : (box30300_6_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491)) = box30300_6_gram68_run0 := by decide +kernel

private theorem box30300_6_gram68_run : box30300_6_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491) = box30300_6_gram68_run0 :=
  box30300_6_gram68_run0_eq

def box30300_6_gram68 : Tree 12 := .close 2 0xb4655491
private theorem box30300_6_gram68_checked : box30300_6_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram68_run (by decide +kernel)

def box30300_6_gram64 : Tree 12 := .split 9 0x915454919154549191545491a94121949154 5 6 (132641883414823) box30300_6_gram65 box30300_6_gram68
private theorem box30300_6_gram64_checked : box30300_6_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram64_run box30300_6_gram64_left_eq box30300_6_gram64_right_eq box30300_6_gram65_checked box30300_6_gram68_checked

private theorem box30300_6_gram69_run : box30300_6_gram63_right.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram63_right :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram63_right

private def box30300_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram63_right 0 0 5 6 (135962401970136) false).map Grid.toRows)
private def box30300_6_gram69_left : Option (Grid 12) := box30300_6_gram69_leftRows.map Grid.ofRows
private theorem box30300_6_gram69_left_eq : splitChild? row30300Orientation.signs box30300_6_gram63_right 0 0 5 6 (135962401970136) false = box30300_6_gram69_left := by decide +kernel

private def box30300_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram63_right 0 0 5 6 (135962401970136) true).map Grid.toRows)
private def box30300_6_gram69_right : Option (Grid 12) := box30300_6_gram69_rightRows.map Grid.ofRows
private theorem box30300_6_gram69_right_eq : splitChild? row30300Orientation.signs box30300_6_gram63_right 0 0 5 6 (135962401970136) true = box30300_6_gram69_right := by decide +kernel

private theorem box30300_6_gram70_run : box30300_6_gram69_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram69_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram69_left

private def box30300_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram69_left 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box30300_6_gram70_left : Option (Grid 12) := box30300_6_gram70_leftRows.map Grid.ofRows
private theorem box30300_6_gram70_left_eq : splitChild? row30300Orientation.signs box30300_6_gram69_left 0 0 4 5 (89930292986377) false = box30300_6_gram70_left := by decide +kernel

private def box30300_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram69_left 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box30300_6_gram70_right : Option (Grid 12) := box30300_6_gram70_rightRows.map Grid.ofRows
private theorem box30300_6_gram70_right_eq : splitChild? row30300Orientation.signs box30300_6_gram69_left 0 0 4 5 (89930292986377) true = box30300_6_gram70_right := by decide +kernel

private def box30300_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram70_left.bind (run row30300Orientation.signs 5 0xb0633120215421949154))).map Grid.toRows)
private def box30300_6_gram71_run0 : Option (Grid 12) := box30300_6_gram71_run0Rows.map Grid.ofRows
private theorem box30300_6_gram71_run0_eq : (box30300_6_gram70_left.bind (run row30300Orientation.signs 5 0xb0633120215421949154)) = box30300_6_gram71_run0 := by decide +kernel

private theorem box30300_6_gram71_run : box30300_6_gram70_left.bind (run row30300Orientation.signs 5 0xb0633120215421949154) = box30300_6_gram71_run0 :=
  box30300_6_gram71_run0_eq

private def box30300_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram71_run0 0 0 5 6 (120878368287624) false).map Grid.toRows)
private def box30300_6_gram71_left : Option (Grid 12) := box30300_6_gram71_leftRows.map Grid.ofRows
private theorem box30300_6_gram71_left_eq : splitChild? row30300Orientation.signs box30300_6_gram71_run0 0 0 5 6 (120878368287624) false = box30300_6_gram71_left := by decide +kernel

private def box30300_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram71_run0 0 0 5 6 (120878368287624) true).map Grid.toRows)
private def box30300_6_gram71_right : Option (Grid 12) := box30300_6_gram71_rightRows.map Grid.ofRows
private theorem box30300_6_gram71_right_eq : splitChild? row30300Orientation.signs box30300_6_gram71_run0 0 0 5 6 (120878368287624) true = box30300_6_gram71_right := by decide +kernel

private theorem box30300_6_gram72_run : box30300_6_gram71_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram71_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram71_left

private def box30300_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram71_left 0 0 4 5 (78285928836310) false).map Grid.toRows)
private def box30300_6_gram72_left : Option (Grid 12) := box30300_6_gram72_leftRows.map Grid.ofRows
private theorem box30300_6_gram72_left_eq : splitChild? row30300Orientation.signs box30300_6_gram71_left 0 0 4 5 (78285928836310) false = box30300_6_gram72_left := by decide +kernel

private def box30300_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram71_left 0 0 4 5 (78285928836310) true).map Grid.toRows)
private def box30300_6_gram72_right : Option (Grid 12) := box30300_6_gram72_rightRows.map Grid.ofRows
private theorem box30300_6_gram72_right_eq : splitChild? row30300Orientation.signs box30300_6_gram71_left 0 0 4 5 (78285928836310) true = box30300_6_gram72_right := by decide +kernel

private def box30300_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram72_left.bind (run row30300Orientation.signs 20 0xa36131606184a652605250618196a1956184a954a2548154a94196b8819642659864856496549154))).map Grid.toRows)
private def box30300_6_gram73_run0 : Option (Grid 12) := box30300_6_gram73_run0Rows.map Grid.ofRows
private theorem box30300_6_gram73_run0_eq : (box30300_6_gram72_left.bind (run row30300Orientation.signs 20 0xa36131606184a652605250618196a1956184a954a2548154a94196b8819642659864856496549154)) = box30300_6_gram73_run0 := by decide +kernel

private theorem box30300_6_gram73_run : box30300_6_gram72_left.bind (run row30300Orientation.signs 20 0xa36131606184a652605250618196a1956184a954a2548154a94196b8819642659864856496549154) = box30300_6_gram73_run0 :=
  box30300_6_gram73_run0_eq

private def box30300_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram73_run0 0 0 5 6 (113336351446368) false).map Grid.toRows)
private def box30300_6_gram73_left : Option (Grid 12) := box30300_6_gram73_leftRows.map Grid.ofRows
private theorem box30300_6_gram73_left_eq : splitChild? row30300Orientation.signs box30300_6_gram73_run0 0 0 5 6 (113336351446368) false = box30300_6_gram73_left := by decide +kernel

private def box30300_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram73_run0 0 0 5 6 (113336351446368) true).map Grid.toRows)
private def box30300_6_gram73_right : Option (Grid 12) := box30300_6_gram73_rightRows.map Grid.ofRows
private theorem box30300_6_gram73_right_eq : splitChild? row30300Orientation.signs box30300_6_gram73_run0 0 0 5 6 (113336351446368) true = box30300_6_gram73_right := by decide +kernel

private def box30300_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram73_left.bind (run row30300Orientation.signs 19 0xa43243513120321053a832a8a3654365a26531655362321053a831a6a6858265216585646154))).map Grid.toRows)
private def box30300_6_gram74_run0 : Option (Grid 12) := box30300_6_gram74_run0Rows.map Grid.ofRows
private theorem box30300_6_gram74_run0_eq : (box30300_6_gram73_left.bind (run row30300Orientation.signs 19 0xa43243513120321053a832a8a3654365a26531655362321053a831a6a6858265216585646154)) = box30300_6_gram74_run0 := by decide +kernel

private theorem box30300_6_gram74_run : box30300_6_gram73_left.bind (run row30300Orientation.signs 19 0xa43243513120321053a832a8a3654365a26531655362321053a831a6a6858265216585646154) = box30300_6_gram74_run0 :=
  box30300_6_gram74_run0_eq

def box30300_6_gram74 : Tree 12 := .close 19 0xa43243513120321053a832a8a3654365a26531655362321053a831a6a6858265216585646154
private theorem box30300_6_gram74_checked : box30300_6_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram74_run (by decide +kernel)

private def box30300_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram73_right.bind (run row30300Orientation.signs 32 0x5362a36193613120321097b532653165ba61b561b3615361316053a853982165b19461546052a36193615061316093b8a685b465619498648564a65496546052))).map Grid.toRows)
private def box30300_6_gram75_run0 : Option (Grid 12) := box30300_6_gram75_run0Rows.map Grid.ofRows
private theorem box30300_6_gram75_run0_eq : (box30300_6_gram73_right.bind (run row30300Orientation.signs 32 0x5362a36193613120321097b532653165ba61b561b3615361316053a853982165b19461546052a36193615061316093b8a685b465619498648564a65496546052)) = box30300_6_gram75_run0 := by decide +kernel

private theorem box30300_6_gram75_run : box30300_6_gram73_right.bind (run row30300Orientation.signs 32 0x5362a36193613120321097b532653165ba61b561b3615361316053a853982165b19461546052a36193615061316093b8a685b465619498648564a65496546052) = box30300_6_gram75_run0 :=
  box30300_6_gram75_run0_eq

private def box30300_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram75_run0 0 0 4 5 (72463746761277) false).map Grid.toRows)
private def box30300_6_gram75_left : Option (Grid 12) := box30300_6_gram75_leftRows.map Grid.ofRows
private theorem box30300_6_gram75_left_eq : splitChild? row30300Orientation.signs box30300_6_gram75_run0 0 0 4 5 (72463746761277) false = box30300_6_gram75_left := by decide +kernel

private def box30300_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram75_run0 0 0 4 5 (72463746761277) true).map Grid.toRows)
private def box30300_6_gram75_right : Option (Grid 12) := box30300_6_gram75_rightRows.map Grid.ofRows
private theorem box30300_6_gram75_right_eq : splitChild? row30300Orientation.signs box30300_6_gram75_run0 0 0 4 5 (72463746761277) true = box30300_6_gram75_right := by decide +kernel

private def box30300_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram75_left.bind (run row30300Orientation.signs 12 0x63b993b863a8a3b793b7b3a7ba85a685a385986485649654))).map Grid.toRows)
private def box30300_6_gram76_run0 : Option (Grid 12) := box30300_6_gram76_run0Rows.map Grid.ofRows
private theorem box30300_6_gram76_run0_eq : (box30300_6_gram75_left.bind (run row30300Orientation.signs 12 0x63b993b863a8a3b793b7b3a7ba85a685a385986485649654)) = box30300_6_gram76_run0 := by decide +kernel

private theorem box30300_6_gram76_run : box30300_6_gram75_left.bind (run row30300Orientation.signs 12 0x63b993b863a8a3b793b7b3a7ba85a685a385986485649654) = box30300_6_gram76_run0 :=
  box30300_6_gram76_run0_eq

def box30300_6_gram76 : Tree 12 := .close 12 0x63b993b863a8a3b793b7b3a7ba85a685a385986485649654
private theorem box30300_6_gram76_checked : box30300_6_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram76_run (by decide +kernel)

private def box30300_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram75_right.bind (run row30300Orientation.signs 14 0x63a5a685856353626352321063a853a8a685316521658564a6546154))).map Grid.toRows)
private def box30300_6_gram77_run0 : Option (Grid 12) := box30300_6_gram77_run0Rows.map Grid.ofRows
private theorem box30300_6_gram77_run0_eq : (box30300_6_gram75_right.bind (run row30300Orientation.signs 14 0x63a5a685856353626352321063a853a8a685316521658564a6546154)) = box30300_6_gram77_run0 := by decide +kernel

private theorem box30300_6_gram77_run : box30300_6_gram75_right.bind (run row30300Orientation.signs 14 0x63a5a685856353626352321063a853a8a685316521658564a6546154) = box30300_6_gram77_run0 :=
  box30300_6_gram77_run0_eq

def box30300_6_gram77 : Tree 12 := .close 14 0x63a5a685856353626352321063a853a8a685316521658564a6546154
private theorem box30300_6_gram77_checked : box30300_6_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram77_run (by decide +kernel)

def box30300_6_gram75 : Tree 12 := .split 32 0x5362a36193613120321097b532653165ba61b561b3615361316053a853982165b19461546052a36193615061316093b8a685b465619498648564a65496546052 4 5 (72463746761277) box30300_6_gram76 box30300_6_gram77
private theorem box30300_6_gram75_checked : box30300_6_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram75_run box30300_6_gram75_left_eq box30300_6_gram75_right_eq box30300_6_gram76_checked box30300_6_gram77_checked

def box30300_6_gram73 : Tree 12 := .split 20 0xa36131606184a652605250618196a1956184a954a2548154a94196b8819642659864856496549154 5 6 (113336351446368) box30300_6_gram74 box30300_6_gram75
private theorem box30300_6_gram73_checked : box30300_6_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram73_run box30300_6_gram73_left_eq box30300_6_gram73_right_eq box30300_6_gram74_checked box30300_6_gram75_checked

private def box30300_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram72_right.bind (run row30300Orientation.signs 22 0x93b8b3613160618498646052a6b1506196b88196a195b194b8649864a954a941b465a6549654a25491548154))).map Grid.toRows)
private def box30300_6_gram78_run0 : Option (Grid 12) := box30300_6_gram78_run0Rows.map Grid.ofRows
private theorem box30300_6_gram78_run0_eq : (box30300_6_gram72_right.bind (run row30300Orientation.signs 22 0x93b8b3613160618498646052a6b1506196b88196a195b194b8649864a954a941b465a6549654a25491548154)) = box30300_6_gram78_run0 := by decide +kernel

private theorem box30300_6_gram78_run : box30300_6_gram72_right.bind (run row30300Orientation.signs 22 0x93b8b3613160618498646052a6b1506196b88196a195b194b8649864a954a941b465a6549654a25491548154) = box30300_6_gram78_run0 :=
  box30300_6_gram78_run0_eq

private def box30300_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram78_run0 0 0 5 6 (113336351446368) false).map Grid.toRows)
private def box30300_6_gram78_left : Option (Grid 12) := box30300_6_gram78_leftRows.map Grid.ofRows
private theorem box30300_6_gram78_left_eq : splitChild? row30300Orientation.signs box30300_6_gram78_run0 0 0 5 6 (113336351446368) false = box30300_6_gram78_left := by decide +kernel

private def box30300_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram78_run0 0 0 5 6 (113336351446368) true).map Grid.toRows)
private def box30300_6_gram78_right : Option (Grid 12) := box30300_6_gram78_rightRows.map Grid.ofRows
private theorem box30300_6_gram78_right_eq : splitChild? row30300Orientation.signs box30300_6_gram78_run0 0 0 5 6 (113336351446368) true = box30300_6_gram78_right := by decide +kernel

private def box30300_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram78_left.bind (run row30300Orientation.signs 10 0xa361936131606052ba6150616184815474658564))).map Grid.toRows)
private def box30300_6_gram79_run0 : Option (Grid 12) := box30300_6_gram79_run0Rows.map Grid.ofRows
private theorem box30300_6_gram79_run0_eq : (box30300_6_gram78_left.bind (run row30300Orientation.signs 10 0xa361936131606052ba6150616184815474658564)) = box30300_6_gram79_run0 := by decide +kernel

private theorem box30300_6_gram79_run : box30300_6_gram78_left.bind (run row30300Orientation.signs 10 0xa361936131606052ba6150616184815474658564) = box30300_6_gram79_run0 :=
  box30300_6_gram79_run0_eq

private def box30300_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram79_run0 0 0 4 5 (84108110911343) false).map Grid.toRows)
private def box30300_6_gram79_left : Option (Grid 12) := box30300_6_gram79_leftRows.map Grid.ofRows
private theorem box30300_6_gram79_left_eq : splitChild? row30300Orientation.signs box30300_6_gram79_run0 0 0 4 5 (84108110911343) false = box30300_6_gram79_left := by decide +kernel

private def box30300_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram79_run0 0 0 4 5 (84108110911343) true).map Grid.toRows)
private def box30300_6_gram79_right : Option (Grid 12) := box30300_6_gram79_rightRows.map Grid.ofRows
private theorem box30300_6_gram79_right_eq : splitChild? row30300Orientation.signs box30300_6_gram79_run0 0 0 4 5 (84108110911343) true = box30300_6_gram79_right := by decide +kernel

private def box30300_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram79_left.bind (run row30300Orientation.signs 32 0x532121303120321053a8329893b7b3a797b5b385316575a4925474a343825362a3613160321075ba53a8b59831a64396a195a68582654265216598648564a954965491546154))).map Grid.toRows)
private def box30300_6_gram80_run0 : Option (Grid 12) := box30300_6_gram80_run0Rows.map Grid.ofRows
private theorem box30300_6_gram80_run0_eq : (box30300_6_gram79_left.bind (run row30300Orientation.signs 32 0x532121303120321053a8329893b7b3a797b5b385316575a4925474a343825362a3613160321075ba53a8b59831a64396a195a68582654265216598648564a954965491546154)) = box30300_6_gram80_run0 := by decide +kernel

private def box30300_6_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram80_run0.bind (run row30300Orientation.signs 3 0x532121303120))).map Grid.toRows)
private def box30300_6_gram80_run32 : Option (Grid 12) := box30300_6_gram80_run32Rows.map Grid.ofRows
private theorem box30300_6_gram80_run32_eq : (box30300_6_gram80_run0.bind (run row30300Orientation.signs 3 0x532121303120)) = box30300_6_gram80_run32 := by decide +kernel

private theorem box30300_6_gram80_run : box30300_6_gram79_left.bind (run row30300Orientation.signs 35 0x532121303120321053a8329893b7b3a797b5b385316575a4925474a343825362a3613160321075ba53a8b59831a64396a195a68582654265216598648564a954965491546154) = box30300_6_gram80_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x532121303120321053a8329893b7b3a797b5b385316575a4925474a343825362a3613160321075ba53a8b59831a64396a195a68582654265216598648564a954965491546154 box30300_6_gram80_run0_eq (box30300_6_gram80_run32_eq)

def box30300_6_gram80 : Tree 12 := .close 35 0x532121303120321053a8329893b7b3a797b5b385316575a4925474a343825362a3613160321075ba53a8b59831a64396a195a68582654265216598648564a954965491546154
private theorem box30300_6_gram80_checked : box30300_6_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram80_run (by decide +kernel)

private def box30300_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram79_right.bind (run row30300Orientation.signs 32 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a853a871a5216575a4b594b194b8649254615443926052a6b1ba61a36193615061316075baa195b465746582654265b594b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_6_gram81_run0 : Option (Grid 12) := box30300_6_gram81_run0Rows.map Grid.ofRows
private theorem box30300_6_gram81_run0_eq : (box30300_6_gram79_right.bind (run row30300Orientation.signs 32 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a853a871a5216575a4b594b194b8649254615443926052a6b1ba61a36193615061316075baa195b465746582654265b594b19461848564a954a654965491548154)) = box30300_6_gram81_run0 := by decide +kernel

private def box30300_6_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram81_run0.bind (run row30300Orientation.signs 32 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a8))).map Grid.toRows)
private def box30300_6_gram81_run32 : Option (Grid 12) := box30300_6_gram81_run32Rows.map Grid.ofRows
private theorem box30300_6_gram81_run32_eq : (box30300_6_gram81_run0.bind (run row30300Orientation.signs 32 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a8)) = box30300_6_gram81_run32 := by decide +kernel

private def box30300_6_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram81_run32.bind (run row30300Orientation.signs 4 0x43a5439553a49354))).map Grid.toRows)
private def box30300_6_gram81_run64 : Option (Grid 12) := box30300_6_gram81_run64Rows.map Grid.ofRows
private theorem box30300_6_gram81_run64_eq : (box30300_6_gram81_run32.bind (run row30300Orientation.signs 4 0x43a5439553a49354)) = box30300_6_gram81_run64 := by decide +kernel

private theorem box30300_6_gram81_run : box30300_6_gram79_right.bind (run row30300Orientation.signs 68 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a853a871a5216575a4b594b194b8649254615443926052a6b1ba61a36193615061316075baa195b465746582654265b594b19461848564a954a654965491548154) = box30300_6_gram81_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a853a871a5216575a4b594b194b8649254615443926052a6b1ba61a36193615061316075baa195b465746582654265b594b19461848564a954a654965491548154 box30300_6_gram81_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a8 box30300_6_gram81_run32_eq (box30300_6_gram81_run64_eq))

def box30300_6_gram81 : Tree 12 := .close 68 0x43a5439553a49354439243825362321093b7b3a73196a395b38553623290976063a893b7b3a7709697b5b3856052a6b176a1a361936153619061506190515341316075ba96b863a853a871a5216575a4b594b194b8649254615443926052a6b1ba61a36193615061316075baa195b465746582654265b594b19461848564a954a654965491548154
private theorem box30300_6_gram81_checked : box30300_6_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram81_run (by decide +kernel)

def box30300_6_gram79 : Tree 12 := .split 10 0xa361936131606052ba6150616184815474658564 4 5 (84108110911343) box30300_6_gram80 box30300_6_gram81
private theorem box30300_6_gram79_checked : box30300_6_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram79_run box30300_6_gram79_left_eq box30300_6_gram79_right_eq box30300_6_gram80_checked box30300_6_gram81_checked

private def box30300_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram78_right.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5b2658265b594b1946184b86498648154a6b1ba61a36193619051316075ba96b885b6b586b286ba65b865b4658265b1659864b5648564a6549654506260525061))).map Grid.toRows)
private def box30300_6_gram82_run0 : Option (Grid 12) := box30300_6_gram82_run0Rows.map Grid.ofRows
private theorem box30300_6_gram82_run0_eq : (box30300_6_gram78_right.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5b2658265b594b1946184b86498648154a6b1ba61a36193619051316075ba96b885b6b586b286ba65b865b4658265b1659864b5648564a6549654506260525061)) = box30300_6_gram82_run0 := by decide +kernel

private def box30300_6_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram82_run0.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5))).map Grid.toRows)
private def box30300_6_gram82_run32 : Option (Grid 12) := box30300_6_gram82_run32Rows.map Grid.ofRows
private theorem box30300_6_gram82_run32_eq : (box30300_6_gram82_run0.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5)) = box30300_6_gram82_run32 := by decide +kernel

private def box30300_6_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram82_run32.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760))).map Grid.toRows)
private def box30300_6_gram82_run64 : Option (Grid 12) := box30300_6_gram82_run64Rows.map Grid.ofRows
private theorem box30300_6_gram82_run64_eq : (box30300_6_gram82_run32.bind (run row30300Orientation.signs 32 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760)) = box30300_6_gram82_run64 := by decide +kernel

private def box30300_6_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram82_run64.bind (run row30300Orientation.signs 2 0x43a54395))).map Grid.toRows)
private def box30300_6_gram82_run96 : Option (Grid 12) := box30300_6_gram82_run96Rows.map Grid.ofRows
private theorem box30300_6_gram82_run96_eq : (box30300_6_gram82_run64.bind (run row30300Orientation.signs 2 0x43a54395)) = box30300_6_gram82_run96 := by decide +kernel

private theorem box30300_6_gram82_run : box30300_6_gram78_right.bind (run row30300Orientation.signs 98 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5b2658265b594b1946184b86498648154a6b1ba61a36193619051316075ba96b885b6b586b286ba65b865b4658265b1659864b5648564a6549654506260525061) = box30300_6_gram82_run96 :=
  run_from_eq row30300Orientation.signs 32 66 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5b2658265b594b1946184b86498648154a6b1ba61a36193619051316075ba96b885b6b586b286ba65b865b4658265b1659864b5648564a6549654506260525061 box30300_6_gram82_run0_eq (run_from_eq row30300Orientation.signs 32 34 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5 box30300_6_gram82_run32_eq (run_from_eq row30300Orientation.signs 32 2 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760 box30300_6_gram82_run64_eq (box30300_6_gram82_run96_eq)))

def box30300_6_gram82 : Tree 12 := .close 98 0x43a5439553949354439243825362329093b7b3a7b385a36532659063536260529732936190613290316072a893b7b3a73196b3853265906350636052a361536190619760316087b996b863a853a893b7b3a7709697b5b38531659864925450636052a6b176a1a3615361906150615360316075baa6b896b863a853a8539872b642b671a5b2658265b594b1946184b86498648154a6b1ba61a36193619051316075ba96b885b6b586b286ba65b865b4658265b1659864b5648564a6549654506260525061
private theorem box30300_6_gram82_checked : box30300_6_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram82_run (by decide +kernel)

def box30300_6_gram78 : Tree 12 := .split 22 0x93b8b3613160618498646052a6b1506196b88196a195b194b8649864a954a941b465a6549654a25491548154 5 6 (113336351446368) box30300_6_gram79 box30300_6_gram82
private theorem box30300_6_gram78_checked : box30300_6_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram78_run box30300_6_gram78_left_eq box30300_6_gram78_right_eq box30300_6_gram79_checked box30300_6_gram82_checked

def box30300_6_gram72 : Tree 12 := .split 0 0x0 4 5 (78285928836310) box30300_6_gram73 box30300_6_gram78
private theorem box30300_6_gram72_checked : box30300_6_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram72_run box30300_6_gram72_left_eq box30300_6_gram72_right_eq box30300_6_gram73_checked box30300_6_gram78_checked

private def box30300_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram71_right.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a2656184986485649654915481546052a36193615061316096b893b881965486a685b1946184b8649864815496b885b6819676a5b465b16598648564a6549654506260525061))).map Grid.toRows)
private def box30300_6_gram83_run0 : Option (Grid 12) := box30300_6_gram83_run0Rows.map Grid.ofRows
private theorem box30300_6_gram83_run0_eq : (box30300_6_gram71_right.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a2656184986485649654915481546052a36193615061316096b893b881965486a685b1946184b8649864815496b885b6819676a5b465b16598648564a6549654506260525061)) = box30300_6_gram83_run0 := by decide +kernel

private def box30300_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram83_run0.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a26561849864))).map Grid.toRows)
private def box30300_6_gram83_run32 : Option (Grid 12) := box30300_6_gram83_run32Rows.map Grid.ofRows
private theorem box30300_6_gram83_run32_eq : (box30300_6_gram83_run0.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a26561849864)) = box30300_6_gram83_run32 := by decide +kernel

private def box30300_6_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram83_run32.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b561849864))).map Grid.toRows)
private def box30300_6_gram83_run64 : Option (Grid 12) := box30300_6_gram83_run64Rows.map Grid.ofRows
private theorem box30300_6_gram83_run64_eq : (box30300_6_gram83_run32.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b561849864)) = box30300_6_gram83_run64 := by decide +kernel

private def box30300_6_gram83_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram83_run64.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052))).map Grid.toRows)
private def box30300_6_gram83_run96 : Option (Grid 12) := box30300_6_gram83_run96Rows.map Grid.ofRows
private theorem box30300_6_gram83_run96_eq : (box30300_6_gram83_run64.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052)) = box30300_6_gram83_run96 := by decide +kernel

private def box30300_6_gram83_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram83_run96.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b3906350635362))).map Grid.toRows)
private def box30300_6_gram83_run128 : Option (Grid 12) := box30300_6_gram83_run128Rows.map Grid.ofRows
private theorem box30300_6_gram83_run128_eq : (box30300_6_gram83_run96.bind (run row30300Orientation.signs 32 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b3906350635362)) = box30300_6_gram83_run128 := by decide +kernel

private def box30300_6_gram83_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram83_run128.bind (run row30300Orientation.signs 24 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b3619361906143513290))).map Grid.toRows)
private def box30300_6_gram83_run160 : Option (Grid 12) := box30300_6_gram83_run160Rows.map Grid.ofRows
private theorem box30300_6_gram83_run160_eq : (box30300_6_gram83_run128.bind (run row30300Orientation.signs 24 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b3619361906143513290)) = box30300_6_gram83_run160 := by decide +kernel

private theorem box30300_6_gram83_run : box30300_6_gram71_right.bind (run row30300Orientation.signs 184 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a2656184986485649654915481546052a36193615061316096b893b881965486a685b1946184b8649864815496b885b6819676a5b465b16598648564a6549654506260525061) = box30300_6_gram83_run160 :=
  run_from_eq row30300Orientation.signs 32 152 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a2656184986485649654915481546052a36193615061316096b893b881965486a685b1946184b8649864815496b885b6819676a5b465b16598648564a6549654506260525061 box30300_6_gram83_run0_eq (run_from_eq row30300Orientation.signs 32 120 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a26561849864 box30300_6_gram83_run32_eq (run_from_eq row30300Orientation.signs 32 88 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b561849864 box30300_6_gram83_run64_eq (run_from_eq row30300Orientation.signs 32 56 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052 box30300_6_gram83_run96_eq (run_from_eq row30300Orientation.signs 32 24 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b3906350635362 box30300_6_gram83_run128_eq (box30300_6_gram83_run160_eq)))))

def box30300_6_gram83 : Tree 12 := .close 184 0x9231329031609230213063a893b7b3a73195a36532652154ba739063a653536263526052a342b36193619061435132909760316093b7b3a742b670b63195a36570b39063506353626052b3619061b05132909760b260316093b7b3a770b697b53195a365b265b06570b39063506353626052b561b3619061b0513290316093b7b3a797b531b5a365b0656184906350636052b36190615341316075ba43b996b893b7b3a7819697b531b5a36550636052b561b36193615341316075ba43b993b7b3a797b531b561849864906350636052ba61b561b361a36193615341316043b996b893b7b3a7819697b531b56184986450636052a36193615341316075ba96b8b3a7819661849864506343926052ba61b561b361a361936150615360316096b863a853a853968196a685a2656184986485649654915481546052a36193615061316096b893b881965486a685b1946184b8649864815496b885b6819676a5b465b16598648564a6549654506260525061
private theorem box30300_6_gram83_checked : box30300_6_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram83_run (by decide +kernel)

def box30300_6_gram71 : Tree 12 := .split 5 0xb0633120215421949154 5 6 (120878368287624) box30300_6_gram72 box30300_6_gram83
private theorem box30300_6_gram71_checked : box30300_6_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram71_run box30300_6_gram71_left_eq box30300_6_gram71_right_eq box30300_6_gram72_checked box30300_6_gram83_checked

private def box30300_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram70_right.bind (run row30300Orientation.signs 6 0xb86493b8b4652194a6549154))).map Grid.toRows)
private def box30300_6_gram84_run0 : Option (Grid 12) := box30300_6_gram84_run0Rows.map Grid.ofRows
private theorem box30300_6_gram84_run0_eq : (box30300_6_gram70_right.bind (run row30300Orientation.signs 6 0xb86493b8b4652194a6549154)) = box30300_6_gram84_run0 := by decide +kernel

private theorem box30300_6_gram84_run : box30300_6_gram70_right.bind (run row30300Orientation.signs 6 0xb86493b8b4652194a6549154) = box30300_6_gram84_run0 :=
  box30300_6_gram84_run0_eq

private def box30300_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram84_run0 0 0 5 6 (120878368287624) false).map Grid.toRows)
private def box30300_6_gram84_left : Option (Grid 12) := box30300_6_gram84_leftRows.map Grid.ofRows
private theorem box30300_6_gram84_left_eq : splitChild? row30300Orientation.signs box30300_6_gram84_run0 0 0 5 6 (120878368287624) false = box30300_6_gram84_left := by decide +kernel

private def box30300_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram84_run0 0 0 5 6 (120878368287624) true).map Grid.toRows)
private def box30300_6_gram84_right : Option (Grid 12) := box30300_6_gram84_rightRows.map Grid.ofRows
private theorem box30300_6_gram84_right_eq : splitChild? row30300Orientation.signs box30300_6_gram84_run0 0 0 5 6 (120878368287624) true = box30300_6_gram84_right := by decide +kernel

private def box30300_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram84_left.bind (run row30300Orientation.signs 32 0x63a853a893b797b5b385746575a4b361a361316063a853a8746575a4a361316063a8a6b1a3613160a986a1b5746575a461846052a6b1ba61506175ba8196a1b574656184ba6196b881b5b594b19498648564965491545486))).map Grid.toRows)
private def box30300_6_gram85_run0 : Option (Grid 12) := box30300_6_gram85_run0Rows.map Grid.ofRows
private theorem box30300_6_gram85_run0_eq : (box30300_6_gram84_left.bind (run row30300Orientation.signs 32 0x63a853a893b797b5b385746575a4b361a361316063a853a8746575a4a361316063a8a6b1a3613160a986a1b5746575a461846052a6b1ba61506175ba8196a1b574656184ba6196b881b5b594b19498648564965491545486)) = box30300_6_gram85_run0 := by decide +kernel

private def box30300_6_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram85_run0.bind (run row30300Orientation.signs 12 0x63a853a893b797b5b385746575a4b361a361316063a853a8))).map Grid.toRows)
private def box30300_6_gram85_run32 : Option (Grid 12) := box30300_6_gram85_run32Rows.map Grid.ofRows
private theorem box30300_6_gram85_run32_eq : (box30300_6_gram85_run0.bind (run row30300Orientation.signs 12 0x63a853a893b797b5b385746575a4b361a361316063a853a8)) = box30300_6_gram85_run32 := by decide +kernel

private theorem box30300_6_gram85_run : box30300_6_gram84_left.bind (run row30300Orientation.signs 44 0x63a853a893b797b5b385746575a4b361a361316063a853a8746575a4a361316063a8a6b1a3613160a986a1b5746575a461846052a6b1ba61506175ba8196a1b574656184ba6196b881b5b594b19498648564965491545486) = box30300_6_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x63a853a893b797b5b385746575a4b361a361316063a853a8746575a4a361316063a8a6b1a3613160a986a1b5746575a461846052a6b1ba61506175ba8196a1b574656184ba6196b881b5b594b19498648564965491545486 box30300_6_gram85_run0_eq (box30300_6_gram85_run32_eq)

private def box30300_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram85_run32 0 0 4 5 (101024193209169) false).map Grid.toRows)
private def box30300_6_gram85_left : Option (Grid 12) := box30300_6_gram85_leftRows.map Grid.ofRows
private theorem box30300_6_gram85_left_eq : splitChild? row30300Orientation.signs box30300_6_gram85_run32 0 0 4 5 (101024193209169) false = box30300_6_gram85_left := by decide +kernel

private def box30300_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram85_run32 0 0 4 5 (101024193209169) true).map Grid.toRows)
private def box30300_6_gram85_right : Option (Grid 12) := box30300_6_gram85_rightRows.map Grid.ofRows
private theorem box30300_6_gram85_right_eq : splitChild? row30300Orientation.signs box30300_6_gram85_run32 0 0 4 5 (101024193209169) true = box30300_6_gram85_right := by decide +kernel

private def box30300_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram85_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b176a1b361a3619361906150619051316075ba96b863a853a893b7319697b571a5a195b385746575a4b594b194618498648564a954965491548154b361a3613160))).map Grid.toRows)
private def box30300_6_gram86_run0 : Option (Grid 12) := box30300_6_gram86_run0Rows.map Grid.ofRows
private theorem box30300_6_gram86_run0_eq : (box30300_6_gram85_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b176a1b361a3619361906150619051316075ba96b863a853a893b7319697b571a5a195b385746575a4b594b194618498648564a954965491548154b361a3613160)) = box30300_6_gram86_run0 := by decide +kernel

private def box30300_6_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram86_run0.bind (run row30300Orientation.signs 27 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b1))).map Grid.toRows)
private def box30300_6_gram86_run32 : Option (Grid 12) := box30300_6_gram86_run32Rows.map Grid.ofRows
private theorem box30300_6_gram86_run32_eq : (box30300_6_gram86_run0.bind (run row30300Orientation.signs 27 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b1)) = box30300_6_gram86_run32 := by decide +kernel

private theorem box30300_6_gram86_run : box30300_6_gram85_left.bind (run row30300Orientation.signs 59 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b176a1b361a3619361906150619051316075ba96b863a853a893b7319697b571a5a195b385746575a4b594b194618498648564a954965491548154b361a3613160) = box30300_6_gram86_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b176a1b361a3619361906150619051316075ba96b863a853a893b7319697b571a5a195b385746575a4b594b194618498648564a954965491548154b361a3613160 box30300_6_gram86_run0_eq (box30300_6_gram86_run32_eq)

def box30300_6_gram86 : Tree 12 := .close 59 0x93b7b3a7a395b3859763536276b1936131607130321096b863a893b731967096b37697b571a5216575a461849864815490636052a6b176a1b361a3619361906150619051316075ba96b863a853a893b7319697b571a5a195b385746575a4b594b194618498648564a954965491548154b361a3613160
private theorem box30300_6_gram86_checked : box30300_6_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram86_run (by decide +kernel)

private def box30300_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram85_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_6_gram87_run0 : Option (Grid 12) := box30300_6_gram87_run0Rows.map Grid.ofRows
private theorem box30300_6_gram87_run0_eq : (box30300_6_gram85_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_6_gram87_run0 := by decide +kernel

private theorem box30300_6_gram87_run : box30300_6_gram85_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_6_gram87_run0 :=
  box30300_6_gram87_run0_eq

def box30300_6_gram87 : Tree 12 := .close 1 0x6054
private theorem box30300_6_gram87_checked : box30300_6_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram87_run (by decide +kernel)

def box30300_6_gram85 : Tree 12 := .split 44 0x63a853a893b797b5b385746575a4b361a361316063a853a8746575a4a361316063a8a6b1a3613160a986a1b5746575a461846052a6b1ba61506175ba8196a1b574656184ba6196b881b5b594b19498648564965491545486 4 5 (101024193209169) box30300_6_gram86 box30300_6_gram87
private theorem box30300_6_gram85_checked : box30300_6_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram84_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram85_run box30300_6_gram85_left_eq box30300_6_gram85_right_eq box30300_6_gram86_checked box30300_6_gram87_checked

private def box30300_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram84_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_6_gram88_run0 : Option (Grid 12) := box30300_6_gram88_run0Rows.map Grid.ofRows
private theorem box30300_6_gram88_run0_eq : (box30300_6_gram84_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_6_gram88_run0 := by decide +kernel

private theorem box30300_6_gram88_run : box30300_6_gram84_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_6_gram88_run0 :=
  box30300_6_gram88_run0_eq

def box30300_6_gram88 : Tree 12 := .close 1 0x6054
private theorem box30300_6_gram88_checked : box30300_6_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram88_run (by decide +kernel)

def box30300_6_gram84 : Tree 12 := .split 6 0xb86493b8b4652194a6549154 5 6 (120878368287624) box30300_6_gram85 box30300_6_gram88
private theorem box30300_6_gram84_checked : box30300_6_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram84_run box30300_6_gram84_left_eq box30300_6_gram84_right_eq box30300_6_gram85_checked box30300_6_gram88_checked

def box30300_6_gram70 : Tree 12 := .split 0 0x0 4 5 (89930292986377) box30300_6_gram71 box30300_6_gram84
private theorem box30300_6_gram70_checked : box30300_6_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram70_run box30300_6_gram70_left_eq box30300_6_gram70_right_eq box30300_6_gram71_checked box30300_6_gram84_checked

private def box30300_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram69_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_6_gram89_run0 : Option (Grid 12) := box30300_6_gram89_run0Rows.map Grid.ofRows
private theorem box30300_6_gram89_run0_eq : (box30300_6_gram69_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_6_gram89_run0 := by decide +kernel

private theorem box30300_6_gram89_run : box30300_6_gram69_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_6_gram89_run0 :=
  box30300_6_gram89_run0_eq

def box30300_6_gram89 : Tree 12 := .close 1 0xb465
private theorem box30300_6_gram89_checked : box30300_6_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram89_run (by decide +kernel)

def box30300_6_gram69 : Tree 12 := .split 0 0x0 5 6 (135962401970136) box30300_6_gram70 box30300_6_gram89
private theorem box30300_6_gram69_checked : box30300_6_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram69_run box30300_6_gram69_left_eq box30300_6_gram69_right_eq box30300_6_gram70_checked box30300_6_gram89_checked

def box30300_6_gram63 : Tree 12 := .split 1 0x85b6 4 5 (66641564686244) box30300_6_gram64 box30300_6_gram69
theorem box30300_6_gram63_checked : box30300_6_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram63_run box30300_6_gram63_left_eq box30300_6_gram63_right_eq box30300_6_gram64_checked box30300_6_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
