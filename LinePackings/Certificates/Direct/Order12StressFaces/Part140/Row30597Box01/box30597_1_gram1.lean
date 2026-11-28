module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box01.Bounds

/-! # Gram checks for row 30597 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051))).map Grid.toRows)
private def box30597_1_gram1_run0 : Option (Grid 12) := box30597_1_gram1_run0Rows.map Grid.ofRows
private theorem box30597_1_gram1_run0_eq : (box30597_1_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051)) = box30597_1_gram1_run0 := by decide +kernel

private theorem box30597_1_gram1_run : box30597_1_gram0_left.bind (run row30597Orientation.signs 3 0xb1a521a5a051) = box30597_1_gram1_run0 :=
  box30597_1_gram1_run0_eq

private def box30597_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram1_run0 0 0 1 2 (122817948795078) false).map Grid.toRows)
private def box30597_1_gram1_left : Option (Grid 12) := box30597_1_gram1_leftRows.map Grid.ofRows
private theorem box30597_1_gram1_left_eq : splitChild? row30597Orientation.signs box30597_1_gram1_run0 0 0 1 2 (122817948795078) false = box30597_1_gram1_left := by decide +kernel

private def box30597_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram1_run0 0 0 1 2 (122817948795078) true).map Grid.toRows)
private def box30597_1_gram1_right : Option (Grid 12) := box30597_1_gram1_rightRows.map Grid.ofRows
private theorem box30597_1_gram1_right_eq : splitChild? row30597Orientation.signs box30597_1_gram1_run0 0 0 1 2 (122817948795078) true = box30597_1_gram1_right := by decide +kernel

private def box30597_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b25471b7617154b7a2b5a2b1a2715260525471b56150214076a4756475a17561752175a765a2657154b1a2b06264527152705260525471a6215021a17521757152))).map Grid.toRows)
private def box30597_1_gram2_run0 : Option (Grid 12) := box30597_1_gram2_run0Rows.map Grid.ofRows
private theorem box30597_1_gram2_run0_eq : (box30597_1_gram1_left.bind (run row30597Orientation.signs 32 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b25471b7617154b7a2b5a2b1a2715260525471b56150214076a4756475a17561752175a765a2657154b1a2b06264527152705260525471a6215021a17521757152)) = box30597_1_gram2_run0 := by decide +kernel

private def box30597_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram2_run0.bind (run row30597Orientation.signs 26 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b2))).map Grid.toRows)
private def box30597_1_gram2_run32 : Option (Grid 12) := box30597_1_gram2_run32Rows.map Grid.ofRows
private theorem box30597_1_gram2_run32_eq : (box30597_1_gram2_run0.bind (run row30597Orientation.signs 26 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b2)) = box30597_1_gram2_run32 := by decide +kernel

private theorem box30597_1_gram2_run : box30597_1_gram1_left.bind (run row30597Orientation.signs 58 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b25471b7617154b7a2b5a2b1a2715260525471b56150214076a4756475a17561752175a765a2657154b1a2b06264527152705260525471a6215021a17521757152) = box30597_1_gram2_run32 :=
  run_from_eq row30597Orientation.signs 32 26 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b25471b7617154b7a2b5a2b1a2715260525471b56150214076a4756475a17561752175a765a2657154b1a2b06264527152705260525471a6215021a17521757152 box30597_1_gram2_run0_eq (box30597_1_gram2_run32_eq)

def box30597_1_gram2 : Tree 12 := .close 58 0x40b990b7907697b4b061b170b760b76596b4b094b174b4a271526152705260524051a42150214021b576b076427521757154a4b25471b7617154b7a2b5a2b1a2715260525471b56150214076a4756475a17561752175a765a2657154b1a2b06264527152705260525471a6215021a17521757152
private theorem box30597_1_gram2_checked : box30597_1_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram2_run (by decide +kernel)

private def box30597_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_1_gram3_run0 : Option (Grid 12) := box30597_1_gram3_run0Rows.map Grid.ofRows
private theorem box30597_1_gram3_run0_eq : (box30597_1_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_1_gram3_run0 := by decide +kernel

private theorem box30597_1_gram3_run : box30597_1_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_1_gram3_run0 :=
  box30597_1_gram3_run0_eq

private def box30597_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram3_run0 0 0 1 10 (81853389505460) false).map Grid.toRows)
private def box30597_1_gram3_left : Option (Grid 12) := box30597_1_gram3_leftRows.map Grid.ofRows
private theorem box30597_1_gram3_left_eq : splitChild? row30597Orientation.signs box30597_1_gram3_run0 0 0 1 10 (81853389505460) false = box30597_1_gram3_left := by decide +kernel

private def box30597_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram3_run0 0 0 1 10 (81853389505460) true).map Grid.toRows)
private def box30597_1_gram3_right : Option (Grid 12) := box30597_1_gram3_rightRows.map Grid.ofRows
private theorem box30597_1_gram3_right_eq : splitChild? row30597Orientation.signs box30597_1_gram3_run0 0 0 1 10 (81853389505460) true = box30597_1_gram3_right := by decide +kernel

private def box30597_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_1_gram4_run0 : Option (Grid 12) := box30597_1_gram4_run0Rows.map Grid.ofRows
private theorem box30597_1_gram4_run0_eq : (box30597_1_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_1_gram4_run0 := by decide +kernel

private theorem box30597_1_gram4_run : box30597_1_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_1_gram4_run0 :=
  box30597_1_gram4_run0_eq

private def box30597_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram4_run0 0 0 1 2 (153197243027328) false).map Grid.toRows)
private def box30597_1_gram4_left : Option (Grid 12) := box30597_1_gram4_leftRows.map Grid.ofRows
private theorem box30597_1_gram4_left_eq : splitChild? row30597Orientation.signs box30597_1_gram4_run0 0 0 1 2 (153197243027328) false = box30597_1_gram4_left := by decide +kernel

private def box30597_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram4_run0 0 0 1 2 (153197243027328) true).map Grid.toRows)
private def box30597_1_gram4_right : Option (Grid 12) := box30597_1_gram4_rightRows.map Grid.ofRows
private theorem box30597_1_gram4_right_eq : splitChild? row30597Orientation.signs box30597_1_gram4_run0 0 0 1 2 (153197243027328) true = box30597_1_gram4_right := by decide +kernel

private def box30597_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram4_left.bind (run row30597Orientation.signs 28 0x61baa1b6b19491b7b76597b4b1949174b7a2b5a2b4a2a26597b4a4b2b4a2a471b5a6a675a475a2655471b761a751a651a175b1a271526152))).map Grid.toRows)
private def box30597_1_gram5_run0 : Option (Grid 12) := box30597_1_gram5_run0Rows.map Grid.ofRows
private theorem box30597_1_gram5_run0_eq : (box30597_1_gram4_left.bind (run row30597Orientation.signs 28 0x61baa1b6b19491b7b76597b4b1949174b7a2b5a2b4a2a26597b4a4b2b4a2a471b5a6a675a475a2655471b761a751a651a175b1a271526152)) = box30597_1_gram5_run0 := by decide +kernel

private theorem box30597_1_gram5_run : box30597_1_gram4_left.bind (run row30597Orientation.signs 28 0x61baa1b6b19491b7b76597b4b1949174b7a2b5a2b4a2a26597b4a4b2b4a2a471b5a6a675a475a2655471b761a751a651a175b1a271526152) = box30597_1_gram5_run0 :=
  box30597_1_gram5_run0_eq

def box30597_1_gram5 : Tree 12 := .close 28 0x61baa1b6b19491b7b76597b4b1949174b7a2b5a2b4a2a26597b4a4b2b4a2a471b5a6a675a475a2655471b761a751a651a175b1a271526152
private theorem box30597_1_gram5_checked : box30597_1_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram5_run (by decide +kernel)

private def box30597_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram4_right.bind (run row30597Orientation.signs 12 0x80618160312032108175a265312085a7a675a75161757152))).map Grid.toRows)
private def box30597_1_gram6_run0 : Option (Grid 12) := box30597_1_gram6_run0Rows.map Grid.ofRows
private theorem box30597_1_gram6_run0_eq : (box30597_1_gram4_right.bind (run row30597Orientation.signs 12 0x80618160312032108175a265312085a7a675a75161757152)) = box30597_1_gram6_run0 := by decide +kernel

private theorem box30597_1_gram6_run : box30597_1_gram4_right.bind (run row30597Orientation.signs 12 0x80618160312032108175a265312085a7a675a75161757152) = box30597_1_gram6_run0 :=
  box30597_1_gram6_run0_eq

private def box30597_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram6_run0 0 0 1 10 (61407828597640) false).map Grid.toRows)
private def box30597_1_gram6_left : Option (Grid 12) := box30597_1_gram6_leftRows.map Grid.ofRows
private theorem box30597_1_gram6_left_eq : splitChild? row30597Orientation.signs box30597_1_gram6_run0 0 0 1 10 (61407828597640) false = box30597_1_gram6_left := by decide +kernel

private def box30597_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram6_run0 0 0 1 10 (61407828597640) true).map Grid.toRows)
private def box30597_1_gram6_right : Option (Grid 12) := box30597_1_gram6_rightRows.map Grid.ofRows
private theorem box30597_1_gram6_right_eq : splitChild? row30597Orientation.signs box30597_1_gram6_run0 0 0 1 10 (61407828597640) true = box30597_1_gram6_right := by decide +kernel

private def box30597_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a32185a7a061a751))).map Grid.toRows)
private def box30597_1_gram7_run0 : Option (Grid 12) := box30597_1_gram7_run0Rows.map Grid.ofRows
private theorem box30597_1_gram7_run0_eq : (box30597_1_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a32185a7a061a751)) = box30597_1_gram7_run0 := by decide +kernel

private theorem box30597_1_gram7_run : box30597_1_gram6_left.bind (run row30597Orientation.signs 11 0xa210a0838061a321321031a881a5a32185a7a061a751) = box30597_1_gram7_run0 :=
  box30597_1_gram7_run0_eq

def box30597_1_gram7 : Tree 12 := .close 11 0xa210a0838061a321321031a881a5a32185a7a061a751
private theorem box30597_1_gram7_checked : box30597_1_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram7_run (by decide +kernel)

private theorem box30597_1_gram8_run : box30597_1_gram6_right.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram6_right :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram6_right

private def box30597_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram6_right 0 0 1 2 (167813705689205) false).map Grid.toRows)
private def box30597_1_gram8_left : Option (Grid 12) := box30597_1_gram8_leftRows.map Grid.ofRows
private theorem box30597_1_gram8_left_eq : splitChild? row30597Orientation.signs box30597_1_gram6_right 0 0 1 2 (167813705689205) false = box30597_1_gram8_left := by decide +kernel

private def box30597_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram6_right 0 0 1 2 (167813705689205) true).map Grid.toRows)
private def box30597_1_gram8_right : Option (Grid 12) := box30597_1_gram8_rightRows.map Grid.ofRows
private theorem box30597_1_gram8_right_eq : splitChild? row30597Orientation.signs box30597_1_gram6_right 0 0 1 2 (167813705689205) true = box30597_1_gram8_right := by decide +kernel

private def box30597_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram8_left.bind (run row30597Orientation.signs 29 0xa152a25121a0a120a210a0838061a37073a88175a083a37085a77354a08354718061a751a37053705320a0837152615270526052a321a0215021))).map Grid.toRows)
private def box30597_1_gram9_run0 : Option (Grid 12) := box30597_1_gram9_run0Rows.map Grid.ofRows
private theorem box30597_1_gram9_run0_eq : (box30597_1_gram8_left.bind (run row30597Orientation.signs 29 0xa152a25121a0a120a210a0838061a37073a88175a083a37085a77354a08354718061a751a37053705320a0837152615270526052a321a0215021)) = box30597_1_gram9_run0 := by decide +kernel

private theorem box30597_1_gram9_run : box30597_1_gram8_left.bind (run row30597Orientation.signs 29 0xa152a25121a0a120a210a0838061a37073a88175a083a37085a77354a08354718061a751a37053705320a0837152615270526052a321a0215021) = box30597_1_gram9_run0 :=
  box30597_1_gram9_run0_eq

def box30597_1_gram9 : Tree 12 := .close 29 0xa152a25121a0a120a210a0838061a37073a88175a083a37085a77354a08354718061a751a37053705320a0837152615270526052a321a0215021
private theorem box30597_1_gram9_checked : box30597_1_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram9_run (by decide +kernel)

private def box30597_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram8_right.bind (run row30597Orientation.signs 19 0x21a0a265a083a37073a8a675a083705280615061a75181756175607271527052a321a0215021))).map Grid.toRows)
private def box30597_1_gram10_run0 : Option (Grid 12) := box30597_1_gram10_run0Rows.map Grid.ofRows
private theorem box30597_1_gram10_run0_eq : (box30597_1_gram8_right.bind (run row30597Orientation.signs 19 0x21a0a265a083a37073a8a675a083705280615061a75181756175607271527052a321a0215021)) = box30597_1_gram10_run0 := by decide +kernel

private theorem box30597_1_gram10_run : box30597_1_gram8_right.bind (run row30597Orientation.signs 19 0x21a0a265a083a37073a8a675a083705280615061a75181756175607271527052a321a0215021) = box30597_1_gram10_run0 :=
  box30597_1_gram10_run0_eq

def box30597_1_gram10 : Tree 12 := .close 19 0x21a0a265a083a37073a8a675a083705280615061a75181756175607271527052a321a0215021
private theorem box30597_1_gram10_checked : box30597_1_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram10_run (by decide +kernel)

def box30597_1_gram8 : Tree 12 := .split 0 0x0 1 2 (167813705689205) box30597_1_gram9 box30597_1_gram10
private theorem box30597_1_gram8_checked : box30597_1_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram8_run box30597_1_gram8_left_eq box30597_1_gram8_right_eq box30597_1_gram9_checked box30597_1_gram10_checked

def box30597_1_gram6 : Tree 12 := .split 12 0x80618160312032108175a265312085a7a675a75161757152 1 10 (61407828597640) box30597_1_gram7 box30597_1_gram8
private theorem box30597_1_gram6_checked : box30597_1_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram6_run box30597_1_gram6_left_eq box30597_1_gram6_right_eq box30597_1_gram7_checked box30597_1_gram8_checked

def box30597_1_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (153197243027328) box30597_1_gram5 box30597_1_gram6
private theorem box30597_1_gram4_checked : box30597_1_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram4_run box30597_1_gram4_left_eq box30597_1_gram4_right_eq box30597_1_gram5_checked box30597_1_gram6_checked

private theorem box30597_1_gram11_run : box30597_1_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram3_right

private def box30597_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram3_right 0 0 1 2 (152624058573080) false).map Grid.toRows)
private def box30597_1_gram11_left : Option (Grid 12) := box30597_1_gram11_leftRows.map Grid.ofRows
private theorem box30597_1_gram11_left_eq : splitChild? row30597Orientation.signs box30597_1_gram3_right 0 0 1 2 (152624058573080) false = box30597_1_gram11_left := by decide +kernel

private def box30597_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram3_right 0 0 1 2 (152624058573080) true).map Grid.toRows)
private def box30597_1_gram11_right : Option (Grid 12) := box30597_1_gram11_rightRows.map Grid.ofRows
private theorem box30597_1_gram11_right_eq : splitChild? row30597Orientation.signs box30597_1_gram3_right 0 0 1 2 (152624058573080) true = box30597_1_gram11_right := by decide +kernel

private def box30597_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram11_left.bind (run row30597Orientation.signs 9 0xa451647564525471b0627152705260525021))).map Grid.toRows)
private def box30597_1_gram12_run0 : Option (Grid 12) := box30597_1_gram12_run0Rows.map Grid.ofRows
private theorem box30597_1_gram12_run0_eq : (box30597_1_gram11_left.bind (run row30597Orientation.signs 9 0xa451647564525471b0627152705260525021)) = box30597_1_gram12_run0 := by decide +kernel

private theorem box30597_1_gram12_run : box30597_1_gram11_left.bind (run row30597Orientation.signs 9 0xa451647564525471b0627152705260525021) = box30597_1_gram12_run0 :=
  box30597_1_gram12_run0_eq

private def box30597_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram12_run0 0 0 1 10 (102298950413280) false).map Grid.toRows)
private def box30597_1_gram12_left : Option (Grid 12) := box30597_1_gram12_leftRows.map Grid.ofRows
private theorem box30597_1_gram12_left_eq : splitChild? row30597Orientation.signs box30597_1_gram12_run0 0 0 1 10 (102298950413280) false = box30597_1_gram12_left := by decide +kernel

private def box30597_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram12_run0 0 0 1 10 (102298950413280) true).map Grid.toRows)
private def box30597_1_gram12_right : Option (Grid 12) := box30597_1_gram12_rightRows.map Grid.ofRows
private theorem box30597_1_gram12_right_eq : splitChild? row30597Orientation.signs box30597_1_gram12_run0 0 0 1 10 (102298950413280) true = box30597_1_gram12_right := by decide +kernel

private def box30597_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram12_left.bind (run row30597Orientation.signs 5 0xb076b761a265b1a2a621))).map Grid.toRows)
private def box30597_1_gram13_run0 : Option (Grid 12) := box30597_1_gram13_run0Rows.map Grid.ofRows
private theorem box30597_1_gram13_run0_eq : (box30597_1_gram12_left.bind (run row30597Orientation.signs 5 0xb076b761a265b1a2a621)) = box30597_1_gram13_run0 := by decide +kernel

private theorem box30597_1_gram13_run : box30597_1_gram12_left.bind (run row30597Orientation.signs 5 0xb076b761a265b1a2a621) = box30597_1_gram13_run0 :=
  box30597_1_gram13_run0_eq

private def box30597_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram13_run0 0 0 1 2 (137721003684079) false).map Grid.toRows)
private def box30597_1_gram13_left : Option (Grid 12) := box30597_1_gram13_leftRows.map Grid.ofRows
private theorem box30597_1_gram13_left_eq : splitChild? row30597Orientation.signs box30597_1_gram13_run0 0 0 1 2 (137721003684079) false = box30597_1_gram13_left := by decide +kernel

private def box30597_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram13_run0 0 0 1 2 (137721003684079) true).map Grid.toRows)
private def box30597_1_gram13_right : Option (Grid 12) := box30597_1_gram13_rightRows.map Grid.ofRows
private theorem box30597_1_gram13_right_eq : splitChild? row30597Orientation.signs box30597_1_gram13_run0 0 0 1 2 (137721003684079) true = box30597_1_gram13_right := by decide +kernel

private def box30597_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram13_left.bind (run row30597Orientation.signs 19 0xa210a0b6a675b094b4a2a4714071b061a061a751a6514076a4b2b1a271526152705260525021))).map Grid.toRows)
private def box30597_1_gram14_run0 : Option (Grid 12) := box30597_1_gram14_run0Rows.map Grid.ofRows
private theorem box30597_1_gram14_run0_eq : (box30597_1_gram13_left.bind (run row30597Orientation.signs 19 0xa210a0b6a675b094b4a2a4714071b061a061a751a6514076a4b2b1a271526152705260525021)) = box30597_1_gram14_run0 := by decide +kernel

private theorem box30597_1_gram14_run : box30597_1_gram13_left.bind (run row30597Orientation.signs 19 0xa210a0b6a675b094b4a2a4714071b061a061a751a6514076a4b2b1a271526152705260525021) = box30597_1_gram14_run0 :=
  box30597_1_gram14_run0_eq

def box30597_1_gram14 : Tree 12 := .close 19 0xa210a0b6a675b094b4a2a4714071b061a061a751a6514076a4b2b1a271526152705260525021
private theorem box30597_1_gram14_checked : box30597_1_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram14_run (by decide +kernel)

private def box30597_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram13_right.bind (run row30597Orientation.signs 24 0xa0b6b094b4a2904191b79174a675427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021))).map Grid.toRows)
private def box30597_1_gram15_run0 : Option (Grid 12) := box30597_1_gram15_run0Rows.map Grid.ofRows
private theorem box30597_1_gram15_run0_eq : (box30597_1_gram13_right.bind (run row30597Orientation.signs 24 0xa0b6b094b4a2904191b79174a675427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021)) = box30597_1_gram15_run0 := by decide +kernel

private theorem box30597_1_gram15_run : box30597_1_gram13_right.bind (run row30597Orientation.signs 24 0xa0b6b094b4a2904191b79174a675427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021) = box30597_1_gram15_run0 :=
  box30597_1_gram15_run0_eq

def box30597_1_gram15 : Tree 12 := .close 24 0xa0b6b094b4a2904191b79174a675427597b4b4a2a47154714071b761b061a7514076b1a27152615270526052a0515021
private theorem box30597_1_gram15_checked : box30597_1_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram15_run (by decide +kernel)

def box30597_1_gram13 : Tree 12 := .split 5 0xb076b761a265b1a2a621 1 2 (137721003684079) box30597_1_gram14 box30597_1_gram15
private theorem box30597_1_gram13_checked : box30597_1_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram13_run box30597_1_gram13_left_eq box30597_1_gram13_right_eq box30597_1_gram14_checked box30597_1_gram15_checked

private theorem box30597_1_gram16_run : box30597_1_gram12_right.bind (run row30597Orientation.signs 0 0x0) = box30597_1_gram12_right :=
  run_from_zero row30597Orientation.signs 0 box30597_1_gram12_right

private def box30597_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram12_right 0 0 1 2 (137721003684079) false).map Grid.toRows)
private def box30597_1_gram16_left : Option (Grid 12) := box30597_1_gram16_leftRows.map Grid.ofRows
private theorem box30597_1_gram16_left_eq : splitChild? row30597Orientation.signs box30597_1_gram12_right 0 0 1 2 (137721003684079) false = box30597_1_gram16_left := by decide +kernel

private def box30597_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram12_right 0 0 1 2 (137721003684079) true).map Grid.toRows)
private def box30597_1_gram16_right : Option (Grid 12) := box30597_1_gram16_rightRows.map Grid.ofRows
private theorem box30597_1_gram16_right_eq : splitChild? row30597Orientation.signs box30597_1_gram12_right 0 0 1 2 (137721003684079) true = box30597_1_gram16_right := by decide +kernel

private def box30597_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram16_left.bind (run row30597Orientation.signs 32 0x70b6b0939041b370b76073a891b7b0949174b4a2b761b061b321a3213120407664754275407597b4b4a2b1a2a4715471b761a7513270a265a4b2b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_1_gram17_run0 : Option (Grid 12) := box30597_1_gram17_run0Rows.map Grid.ofRows
private theorem box30597_1_gram17_run0_eq : (box30597_1_gram16_left.bind (run row30597Orientation.signs 32 0x70b6b0939041b370b76073a891b7b0949174b4a2b761b061b321a3213120407664754275407597b4b4a2b1a2a4715471b761a7513270a265a4b2b1a27152615270526052a6215021)) = box30597_1_gram17_run0 := by decide +kernel

private def box30597_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram17_run0.bind (run row30597Orientation.signs 4 0x70b6b0939041b370))).map Grid.toRows)
private def box30597_1_gram17_run32 : Option (Grid 12) := box30597_1_gram17_run32Rows.map Grid.ofRows
private theorem box30597_1_gram17_run32_eq : (box30597_1_gram17_run0.bind (run row30597Orientation.signs 4 0x70b6b0939041b370)) = box30597_1_gram17_run32 := by decide +kernel

private theorem box30597_1_gram17_run : box30597_1_gram16_left.bind (run row30597Orientation.signs 36 0x70b6b0939041b370b76073a891b7b0949174b4a2b761b061b321a3213120407664754275407597b4b4a2b1a2a4715471b761a7513270a265a4b2b1a27152615270526052a6215021) = box30597_1_gram17_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x70b6b0939041b370b76073a891b7b0949174b4a2b761b061b321a3213120407664754275407597b4b4a2b1a2a4715471b761a7513270a265a4b2b1a27152615270526052a6215021 box30597_1_gram17_run0_eq (box30597_1_gram17_run32_eq)

def box30597_1_gram17 : Tree 12 := .close 36 0x70b6b0939041b370b76073a891b7b0949174b4a2b761b061b321a3213120407664754275407597b4b4a2b1a2a4715471b761a7513270a265a4b2b1a27152615270526052a6215021
private theorem box30597_1_gram17_checked : box30597_1_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram17_run (by decide +kernel)

private def box30597_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram16_right.bind (run row30597Orientation.signs 26 0x714040b9b094b061904191b7b194b4a2974191b7917497646475a47154714071b761a7514076b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_1_gram18_run0 : Option (Grid 12) := box30597_1_gram18_run0Rows.map Grid.ofRows
private theorem box30597_1_gram18_run0_eq : (box30597_1_gram16_right.bind (run row30597Orientation.signs 26 0x714040b9b094b061904191b7b194b4a2974191b7917497646475a47154714071b761a7514076b1a27152615270526052a2515021)) = box30597_1_gram18_run0 := by decide +kernel

private theorem box30597_1_gram18_run : box30597_1_gram16_right.bind (run row30597Orientation.signs 26 0x714040b9b094b061904191b7b194b4a2974191b7917497646475a47154714071b761a7514076b1a27152615270526052a2515021) = box30597_1_gram18_run0 :=
  box30597_1_gram18_run0_eq

def box30597_1_gram18 : Tree 12 := .close 26 0x714040b9b094b061904191b7b194b4a2974191b7917497646475a47154714071b761a7514076b1a27152615270526052a2515021
private theorem box30597_1_gram18_checked : box30597_1_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram18_run (by decide +kernel)

def box30597_1_gram16 : Tree 12 := .split 0 0x0 1 2 (137721003684079) box30597_1_gram17 box30597_1_gram18
private theorem box30597_1_gram16_checked : box30597_1_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram16_run box30597_1_gram16_left_eq box30597_1_gram16_right_eq box30597_1_gram17_checked box30597_1_gram18_checked

def box30597_1_gram12 : Tree 12 := .split 9 0xa451647564525471b0627152705260525021 1 10 (102298950413280) box30597_1_gram13 box30597_1_gram16
private theorem box30597_1_gram12_checked : box30597_1_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram12_run box30597_1_gram12_left_eq box30597_1_gram12_right_eq box30597_1_gram13_checked box30597_1_gram16_checked

private def box30597_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram11_right.bind (run row30597Orientation.signs 5 0x31203210715231203210))).map Grid.toRows)
private def box30597_1_gram19_run0 : Option (Grid 12) := box30597_1_gram19_run0Rows.map Grid.ofRows
private theorem box30597_1_gram19_run0_eq : (box30597_1_gram11_right.bind (run row30597Orientation.signs 5 0x31203210715231203210)) = box30597_1_gram19_run0 := by decide +kernel

private theorem box30597_1_gram19_run : box30597_1_gram11_right.bind (run row30597Orientation.signs 5 0x31203210715231203210) = box30597_1_gram19_run0 :=
  box30597_1_gram19_run0_eq

private def box30597_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram19_run0 0 0 1 10 (102298950413280) false).map Grid.toRows)
private def box30597_1_gram19_left : Option (Grid 12) := box30597_1_gram19_leftRows.map Grid.ofRows
private theorem box30597_1_gram19_left_eq : splitChild? row30597Orientation.signs box30597_1_gram19_run0 0 0 1 10 (102298950413280) false = box30597_1_gram19_left := by decide +kernel

private def box30597_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram19_run0 0 0 1 10 (102298950413280) true).map Grid.toRows)
private def box30597_1_gram19_right : Option (Grid 12) := box30597_1_gram19_rightRows.map Grid.ofRows
private theorem box30597_1_gram19_right_eq : splitChild? row30597Orientation.signs box30597_1_gram19_run0 0 0 1 10 (102298950413280) true = box30597_1_gram19_right := by decide +kernel

private def box30597_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram19_left.bind (run row30597Orientation.signs 1 0xa751))).map Grid.toRows)
private def box30597_1_gram20_run0 : Option (Grid 12) := box30597_1_gram20_run0Rows.map Grid.ofRows
private theorem box30597_1_gram20_run0_eq : (box30597_1_gram19_left.bind (run row30597Orientation.signs 1 0xa751)) = box30597_1_gram20_run0 := by decide +kernel

private theorem box30597_1_gram20_run : box30597_1_gram19_left.bind (run row30597Orientation.signs 1 0xa751) = box30597_1_gram20_run0 :=
  box30597_1_gram20_run0_eq

private def box30597_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram20_run0 0 0 1 2 (167527113462081) false).map Grid.toRows)
private def box30597_1_gram20_left : Option (Grid 12) := box30597_1_gram20_leftRows.map Grid.ofRows
private theorem box30597_1_gram20_left_eq : splitChild? row30597Orientation.signs box30597_1_gram20_run0 0 0 1 2 (167527113462081) false = box30597_1_gram20_left := by decide +kernel

private def box30597_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram20_run0 0 0 1 2 (167527113462081) true).map Grid.toRows)
private def box30597_1_gram20_right : Option (Grid 12) := box30597_1_gram20_rightRows.map Grid.ofRows
private theorem box30597_1_gram20_right_eq : splitChild? row30597Orientation.signs box30597_1_gram20_run0 0 0 1 2 (167527113462081) true = box30597_1_gram20_right := by decide +kernel

private def box30597_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram20_left.bind (run row30597Orientation.signs 25 0xa321a2303120321032ba31a7a265a073b371a37073a8a675b761a061a751a651a37073a8b1a2715261527052a051a3215021))).map Grid.toRows)
private def box30597_1_gram21_run0 : Option (Grid 12) := box30597_1_gram21_run0Rows.map Grid.ofRows
private theorem box30597_1_gram21_run0_eq : (box30597_1_gram20_left.bind (run row30597Orientation.signs 25 0xa321a2303120321032ba31a7a265a073b371a37073a8a675b761a061a751a651a37073a8b1a2715261527052a051a3215021)) = box30597_1_gram21_run0 := by decide +kernel

private theorem box30597_1_gram21_run : box30597_1_gram20_left.bind (run row30597Orientation.signs 25 0xa321a2303120321032ba31a7a265a073b371a37073a8a675b761a061a751a651a37073a8b1a2715261527052a051a3215021) = box30597_1_gram21_run0 :=
  box30597_1_gram21_run0_eq

def box30597_1_gram21 : Tree 12 := .close 25 0xa321a2303120321032ba31a7a265a073b371a37073a8a675b761a061a751a651a37073a8b1a2715261527052a051a3215021
private theorem box30597_1_gram21_checked : box30597_1_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram21_run (by decide +kernel)

private def box30597_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram20_right.bind (run row30597Orientation.signs 32 0x73b173a1a7817381b371a37131708160a73073a831a881a78175807573b1b371a061a3703170816073a885a7a67570526052b761a0615061a75181756175b1a271526052a251a3215021))).map Grid.toRows)
private def box30597_1_gram22_run0 : Option (Grid 12) := box30597_1_gram22_run0Rows.map Grid.ofRows
private theorem box30597_1_gram22_run0_eq : (box30597_1_gram20_right.bind (run row30597Orientation.signs 32 0x73b173a1a7817381b371a37131708160a73073a831a881a78175807573b1b371a061a3703170816073a885a7a67570526052b761a0615061a75181756175b1a271526052a251a3215021)) = box30597_1_gram22_run0 := by decide +kernel

private def box30597_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram22_run0.bind (run row30597Orientation.signs 5 0x73b173a1a7817381b371))).map Grid.toRows)
private def box30597_1_gram22_run32 : Option (Grid 12) := box30597_1_gram22_run32Rows.map Grid.ofRows
private theorem box30597_1_gram22_run32_eq : (box30597_1_gram22_run0.bind (run row30597Orientation.signs 5 0x73b173a1a7817381b371)) = box30597_1_gram22_run32 := by decide +kernel

private theorem box30597_1_gram22_run : box30597_1_gram20_right.bind (run row30597Orientation.signs 37 0x73b173a1a7817381b371a37131708160a73073a831a881a78175807573b1b371a061a3703170816073a885a7a67570526052b761a0615061a75181756175b1a271526052a251a3215021) = box30597_1_gram22_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x73b173a1a7817381b371a37131708160a73073a831a881a78175807573b1b371a061a3703170816073a885a7a67570526052b761a0615061a75181756175b1a271526052a251a3215021 box30597_1_gram22_run0_eq (box30597_1_gram22_run32_eq)

def box30597_1_gram22 : Tree 12 := .close 37 0x73b173a1a7817381b371a37131708160a73073a831a881a78175807573b1b371a061a3703170816073a885a7a67570526052b761a0615061a75181756175b1a271526052a251a3215021
private theorem box30597_1_gram22_checked : box30597_1_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram22_run (by decide +kernel)

def box30597_1_gram20 : Tree 12 := .split 1 0xa751 1 2 (167527113462081) box30597_1_gram21 box30597_1_gram22
private theorem box30597_1_gram20_checked : box30597_1_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram20_run box30597_1_gram20_left_eq box30597_1_gram20_right_eq box30597_1_gram21_checked box30597_1_gram22_checked

private def box30597_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751))).map Grid.toRows)
private def box30597_1_gram23_run0 : Option (Grid 12) := box30597_1_gram23_run0Rows.map Grid.ofRows
private theorem box30597_1_gram23_run0_eq : (box30597_1_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751)) = box30597_1_gram23_run0 := by decide +kernel

private theorem box30597_1_gram23_run : box30597_1_gram19_right.bind (run row30597Orientation.signs 2 0x85a7a751) = box30597_1_gram23_run0 :=
  box30597_1_gram23_run0_eq

private def box30597_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram23_run0 0 0 1 2 (167527113462081) false).map Grid.toRows)
private def box30597_1_gram23_left : Option (Grid 12) := box30597_1_gram23_leftRows.map Grid.ofRows
private theorem box30597_1_gram23_left_eq : splitChild? row30597Orientation.signs box30597_1_gram23_run0 0 0 1 2 (167527113462081) false = box30597_1_gram23_left := by decide +kernel

private def box30597_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_1_gram23_run0 0 0 1 2 (167527113462081) true).map Grid.toRows)
private def box30597_1_gram23_right : Option (Grid 12) := box30597_1_gram23_rightRows.map Grid.ofRows
private theorem box30597_1_gram23_right_eq : splitChild? row30597Orientation.signs box30597_1_gram23_run0 0 0 1 2 (167527113462081) true = box30597_1_gram23_right := by decide +kernel

private def box30597_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram23_left.bind (run row30597Orientation.signs 30 0xa083807373b1a370317073a8807573b1b371a061a370317073a885a7a675b761a061a751a651b1a27152615270526052a251a051a321502131203210))).map Grid.toRows)
private def box30597_1_gram24_run0 : Option (Grid 12) := box30597_1_gram24_run0Rows.map Grid.ofRows
private theorem box30597_1_gram24_run0_eq : (box30597_1_gram23_left.bind (run row30597Orientation.signs 30 0xa083807373b1a370317073a8807573b1b371a061a370317073a885a7a675b761a061a751a651b1a27152615270526052a251a051a321502131203210)) = box30597_1_gram24_run0 := by decide +kernel

private theorem box30597_1_gram24_run : box30597_1_gram23_left.bind (run row30597Orientation.signs 30 0xa083807373b1a370317073a8807573b1b371a061a370317073a885a7a675b761a061a751a651b1a27152615270526052a251a051a321502131203210) = box30597_1_gram24_run0 :=
  box30597_1_gram24_run0_eq

def box30597_1_gram24 : Tree 12 := .close 30 0xa083807373b1a370317073a8807573b1b371a061a370317073a885a7a675b761a061a751a651b1a27152615270526052a251a051a321502131203210
private theorem box30597_1_gram24_checked : box30597_1_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30597_1_gram24_run (by decide +kernel)

private def box30597_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_1_gram23_right.bind (run row30597Orientation.signs 16 0x71a881a5a175a7818571816081a760727052806170615061a751817561757152))).map Grid.toRows)
private def box30597_1_gram25_run0 : Option (Grid 12) := box30597_1_gram25_run0Rows.map Grid.ofRows
private theorem box30597_1_gram25_run0_eq : (box30597_1_gram23_right.bind (run row30597Orientation.signs 16 0x71a881a5a175a7818571816081a760727052806170615061a751817561757152)) = box30597_1_gram25_run0 := by decide +kernel

private theorem box30597_1_gram25_run : box30597_1_gram23_right.bind (run row30597Orientation.signs 16 0x71a881a5a175a7818571816081a760727052806170615061a751817561757152) = box30597_1_gram25_run0 :=
  box30597_1_gram25_run0_eq

def box30597_1_gram25 : Tree 12 := .close 16 0x71a881a5a175a7818571816081a760727052806170615061a751817561757152
private theorem box30597_1_gram25_checked : box30597_1_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30597_1_gram25_run (by decide +kernel)

def box30597_1_gram23 : Tree 12 := .split 2 0x85a7a751 1 2 (167527113462081) box30597_1_gram24 box30597_1_gram25
private theorem box30597_1_gram23_checked : box30597_1_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram23_run box30597_1_gram23_left_eq box30597_1_gram23_right_eq box30597_1_gram24_checked box30597_1_gram25_checked

def box30597_1_gram19 : Tree 12 := .split 5 0x31203210715231203210 1 10 (102298950413280) box30597_1_gram20 box30597_1_gram23
private theorem box30597_1_gram19_checked : box30597_1_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram19_run box30597_1_gram19_left_eq box30597_1_gram19_right_eq box30597_1_gram20_checked box30597_1_gram23_checked

def box30597_1_gram11 : Tree 12 := .split 0 0x0 1 2 (152624058573080) box30597_1_gram12 box30597_1_gram19
private theorem box30597_1_gram11_checked : box30597_1_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram11_run box30597_1_gram11_left_eq box30597_1_gram11_right_eq box30597_1_gram12_checked box30597_1_gram19_checked

def box30597_1_gram3 : Tree 12 := .split 1 0x3210 1 10 (81853389505460) box30597_1_gram4 box30597_1_gram11
private theorem box30597_1_gram3_checked : box30597_1_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_1_gram3_run box30597_1_gram3_left_eq box30597_1_gram3_right_eq box30597_1_gram4_checked box30597_1_gram11_checked

def box30597_1_gram1 : Tree 12 := .split 3 0xb1a521a5a051 1 2 (122817948795078) box30597_1_gram2 box30597_1_gram3
theorem box30597_1_gram1_checked : box30597_1_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_1_gram1_run box30597_1_gram1_left_eq box30597_1_gram1_right_eq box30597_1_gram2_checked box30597_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
