module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box01.Bounds

/-! # Gram checks for row 12077 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_1_gram14_run : box12077_1_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_1_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_1_gram0_right

private def box12077_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram0_right 0 0 10 11 (-109603744591010) false).map Grid.toRows)
private def box12077_1_gram14_left : Option (Grid 12) := box12077_1_gram14_leftRows.map Grid.ofRows
private theorem box12077_1_gram14_left_eq : splitChild? row12077Orientation.signs box12077_1_gram0_right 0 0 10 11 (-109603744591010) false = box12077_1_gram14_left := by decide +kernel

private def box12077_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram0_right 0 0 10 11 (-109603744591010) true).map Grid.toRows)
private def box12077_1_gram14_right : Option (Grid 12) := box12077_1_gram14_rightRows.map Grid.ofRows
private theorem box12077_1_gram14_right_eq : splitChild? row12077Orientation.signs box12077_1_gram0_right 0 0 10 11 (-109603744591010) true = box12077_1_gram14_right := by decide +kernel

private theorem box12077_1_gram15_run : box12077_1_gram14_left.bind (run row12077Orientation.signs 0 0x0) = box12077_1_gram14_left :=
  run_from_zero row12077Orientation.signs 0 box12077_1_gram14_left

private def box12077_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram14_left 0 0 8 10 (-62142239410325) false).map Grid.toRows)
private def box12077_1_gram15_left : Option (Grid 12) := box12077_1_gram15_leftRows.map Grid.ofRows
private theorem box12077_1_gram15_left_eq : splitChild? row12077Orientation.signs box12077_1_gram14_left 0 0 8 10 (-62142239410325) false = box12077_1_gram15_left := by decide +kernel

private def box12077_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram14_left 0 0 8 10 (-62142239410325) true).map Grid.toRows)
private def box12077_1_gram15_right : Option (Grid 12) := box12077_1_gram15_rightRows.map Grid.ofRows
private theorem box12077_1_gram15_right_eq : splitChild? row12077Orientation.signs box12077_1_gram14_left 0 0 8 10 (-62142239410325) true = box12077_1_gram15_right := by decide +kernel

private def box12077_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram15_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_1_gram16_run0 : Option (Grid 12) := box12077_1_gram16_run0Rows.map Grid.ofRows
private theorem box12077_1_gram16_run0_eq : (box12077_1_gram15_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_1_gram16_run0 := by decide +kernel

private theorem box12077_1_gram16_run : box12077_1_gram15_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_1_gram16_run0 :=
  box12077_1_gram16_run0_eq

private def box12077_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram16_run0 0 0 10 11 (-157065249771695) false).map Grid.toRows)
private def box12077_1_gram16_left : Option (Grid 12) := box12077_1_gram16_leftRows.map Grid.ofRows
private theorem box12077_1_gram16_left_eq : splitChild? row12077Orientation.signs box12077_1_gram16_run0 0 0 10 11 (-157065249771695) false = box12077_1_gram16_left := by decide +kernel

private def box12077_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram16_run0 0 0 10 11 (-157065249771695) true).map Grid.toRows)
private def box12077_1_gram16_right : Option (Grid 12) := box12077_1_gram16_rightRows.map Grid.ofRows
private theorem box12077_1_gram16_right_eq : splitChild? row12077Orientation.signs box12077_1_gram16_run0 0 0 10 11 (-157065249771695) true = box12077_1_gram16_right := by decide +kernel

private def box12077_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram16_left.bind (run row12077Orientation.signs 7 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box12077_1_gram17_run0 : Option (Grid 12) := box12077_1_gram17_run0Rows.map Grid.ofRows
private theorem box12077_1_gram17_run0_eq : (box12077_1_gram16_left.bind (run row12077Orientation.signs 7 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7)) = box12077_1_gram17_run0 := by decide +kernel

private theorem box12077_1_gram17_run : box12077_1_gram16_left.bind (run row12077Orientation.signs 7 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7) = box12077_1_gram17_run0 :=
  box12077_1_gram17_run0_eq

private def box12077_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram17_run0 0 0 8 10 (-85872992000668) false).map Grid.toRows)
private def box12077_1_gram17_left : Option (Grid 12) := box12077_1_gram17_leftRows.map Grid.ofRows
private theorem box12077_1_gram17_left_eq : splitChild? row12077Orientation.signs box12077_1_gram17_run0 0 0 8 10 (-85872992000668) false = box12077_1_gram17_left := by decide +kernel

private def box12077_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram17_run0 0 0 8 10 (-85872992000668) true).map Grid.toRows)
private def box12077_1_gram17_right : Option (Grid 12) := box12077_1_gram17_rightRows.map Grid.ofRows
private theorem box12077_1_gram17_right_eq : splitChild? row12077Orientation.signs box12077_1_gram17_run0 0 0 8 10 (-85872992000668) true = box12077_1_gram17_right := by decide +kernel

private def box12077_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285))).map Grid.toRows)
private def box12077_1_gram18_run0 : Option (Grid 12) := box12077_1_gram18_run0Rows.map Grid.ofRows
private theorem box12077_1_gram18_run0_eq : (box12077_1_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285)) = box12077_1_gram18_run0 := by decide +kernel

private theorem box12077_1_gram18_run : box12077_1_gram17_left.bind (run row12077Orientation.signs 3 0x97b887baa285) = box12077_1_gram18_run0 :=
  box12077_1_gram18_run0_eq

private def box12077_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram18_run0 0 0 10 11 (-180796002362037) false).map Grid.toRows)
private def box12077_1_gram18_left : Option (Grid 12) := box12077_1_gram18_leftRows.map Grid.ofRows
private theorem box12077_1_gram18_left_eq : splitChild? row12077Orientation.signs box12077_1_gram18_run0 0 0 10 11 (-180796002362037) false = box12077_1_gram18_left := by decide +kernel

private def box12077_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram18_run0 0 0 10 11 (-180796002362037) true).map Grid.toRows)
private def box12077_1_gram18_right : Option (Grid 12) := box12077_1_gram18_rightRows.map Grid.ofRows
private theorem box12077_1_gram18_right_eq : splitChild? row12077Orientation.signs box12077_1_gram18_run0 0 0 10 11 (-180796002362037) true = box12077_1_gram18_right := by decide +kernel

private def box12077_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram18_left.bind (run row12077Orientation.signs 20 0x84a643a6a6b897baa6b9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7))).map Grid.toRows)
private def box12077_1_gram19_run0 : Option (Grid 12) := box12077_1_gram19_run0Rows.map Grid.ofRows
private theorem box12077_1_gram19_run0_eq : (box12077_1_gram18_left.bind (run row12077Orientation.signs 20 0x84a643a6a6b897baa6b9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7)) = box12077_1_gram19_run0 := by decide +kernel

private theorem box12077_1_gram19_run : box12077_1_gram18_left.bind (run row12077Orientation.signs 20 0x84a643a6a6b897baa6b9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7) = box12077_1_gram19_run0 :=
  box12077_1_gram19_run0_eq

private def box12077_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram19_run0 0 0 8 10 (-97738368295839) false).map Grid.toRows)
private def box12077_1_gram19_left : Option (Grid 12) := box12077_1_gram19_leftRows.map Grid.ofRows
private theorem box12077_1_gram19_left_eq : splitChild? row12077Orientation.signs box12077_1_gram19_run0 0 0 8 10 (-97738368295839) false = box12077_1_gram19_left := by decide +kernel

private def box12077_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram19_run0 0 0 8 10 (-97738368295839) true).map Grid.toRows)
private def box12077_1_gram19_right : Option (Grid 12) := box12077_1_gram19_rightRows.map Grid.ofRows
private theorem box12077_1_gram19_right_eq : splitChild? row12077Orientation.signs box12077_1_gram19_run0 0 0 8 10 (-97738368295839) true = box12077_1_gram19_right := by decide +kernel

private def box12077_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram19_left.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a1947194617491a261a261302130321076b9a1972197a1946084917297ba74ba84b9b4a972a9a9b8a285))).map Grid.toRows)
private def box12077_1_gram20_run0 : Option (Grid 12) := box12077_1_gram20_run0Rows.map Grid.ofRows
private theorem box12077_1_gram20_run0_eq : (box12077_1_gram19_left.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a1947194617491a261a261302130321076b9a1972197a1946084917297ba74ba84b9b4a972a9a9b8a285)) = box12077_1_gram20_run0 := by decide +kernel

private theorem box12077_1_gram20_run : box12077_1_gram19_left.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a1947194617491a261a261302130321076b9a1972197a1946084917297ba74ba84b9b4a972a9a9b8a285) = box12077_1_gram20_run0 :=
  box12077_1_gram20_run0_eq

def box12077_1_gram20 : Tree 12 := .close 24 0xb1a7b1a6b1a4a1947194617491a261a261302130321076b9a1972197a1946084917297ba74ba84b9b4a972a9a9b8a285
private theorem box12077_1_gram20_checked : box12077_1_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram20_run (by decide +kernel)

private def box12077_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram19_right.bind (run row12077Orientation.signs 24 0xb3a8b3a7a3644320a3b8b3a742a6a285a3644031432043a682a642a64286a2854031431084b9b4a9a9b8a6b882a64031))).map Grid.toRows)
private def box12077_1_gram21_run0 : Option (Grid 12) := box12077_1_gram21_run0Rows.map Grid.ofRows
private theorem box12077_1_gram21_run0_eq : (box12077_1_gram19_right.bind (run row12077Orientation.signs 24 0xb3a8b3a7a3644320a3b8b3a742a6a285a3644031432043a682a642a64286a2854031431084b9b4a9a9b8a6b882a64031)) = box12077_1_gram21_run0 := by decide +kernel

private theorem box12077_1_gram21_run : box12077_1_gram19_right.bind (run row12077Orientation.signs 24 0xb3a8b3a7a3644320a3b8b3a742a6a285a3644031432043a682a642a64286a2854031431084b9b4a9a9b8a6b882a64031) = box12077_1_gram21_run0 :=
  box12077_1_gram21_run0_eq

def box12077_1_gram21 : Tree 12 := .close 24 0xb3a8b3a7a3644320a3b8b3a742a6a285a3644031432043a682a642a64286a2854031431084b9b4a9a9b8a6b882a64031
private theorem box12077_1_gram21_checked : box12077_1_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram21_run (by decide +kernel)

def box12077_1_gram19 : Tree 12 := .split 20 0x84a643a6a6b897baa6b9a9b8a9b797baa9b797baa9b797baa9b797baa9b797baa9b797baa9b8a9b7 8 10 (-97738368295839) box12077_1_gram20 box12077_1_gram21
private theorem box12077_1_gram19_checked : box12077_1_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram19_run box12077_1_gram19_left_eq box12077_1_gram19_right_eq box12077_1_gram20_checked box12077_1_gram21_checked

private def box12077_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram18_right.bind (run row12077Orientation.signs 32 0xb3a8a3b7b3a7b385a36453624320321065b8b5a8219742a6b58642864031431072a942b865a892b684a643a6b286a685a2856582403143a682a6a68565a3a6b853a8a3b797baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_1_gram22_run0 : Option (Grid 12) := box12077_1_gram22_run0Rows.map Grid.ofRows
private theorem box12077_1_gram22_run0_eq : (box12077_1_gram18_right.bind (run row12077Orientation.signs 32 0xb3a8a3b7b3a7b385a36453624320321065b8b5a8219742a6b58642864031431072a942b865a892b684a643a6b286a685a2856582403143a682a6a68565a3a6b853a8a3b797baa6b9b4a9a9b8)) = box12077_1_gram22_run0 := by decide +kernel

private def box12077_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram22_run0.bind (run row12077Orientation.signs 6 0xb3a8a3b7b3a7b385a3645362))).map Grid.toRows)
private def box12077_1_gram22_run32 : Option (Grid 12) := box12077_1_gram22_run32Rows.map Grid.ofRows
private theorem box12077_1_gram22_run32_eq : (box12077_1_gram22_run0.bind (run row12077Orientation.signs 6 0xb3a8a3b7b3a7b385a3645362)) = box12077_1_gram22_run32 := by decide +kernel

private theorem box12077_1_gram22_run : box12077_1_gram18_right.bind (run row12077Orientation.signs 38 0xb3a8a3b7b3a7b385a36453624320321065b8b5a8219742a6b58642864031431072a942b865a892b684a643a6b286a685a2856582403143a682a6a68565a3a6b853a8a3b797baa6b9b4a9a9b8) = box12077_1_gram22_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xb3a8a3b7b3a7b385a36453624320321065b8b5a8219742a6b58642864031431072a942b865a892b684a643a6b286a685a2856582403143a682a6a68565a3a6b853a8a3b797baa6b9b4a9a9b8 box12077_1_gram22_run0_eq (box12077_1_gram22_run32_eq)

def box12077_1_gram22 : Tree 12 := .close 38 0xb3a8a3b7b3a7b385a36453624320321065b8b5a8219742a6b58642864031431072a942b865a892b684a643a6b286a685a2856582403143a682a6a68565a3a6b853a8a3b797baa6b9b4a9a9b8
private theorem box12077_1_gram22_checked : box12077_1_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram22_run (by decide +kernel)

def box12077_1_gram18 : Tree 12 := .split 3 0x97b887baa285 10 11 (-180796002362037) box12077_1_gram19 box12077_1_gram22
private theorem box12077_1_gram18_checked : box12077_1_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram18_run box12077_1_gram18_left_eq box12077_1_gram18_right_eq box12077_1_gram19_checked box12077_1_gram22_checked

private theorem box12077_1_gram23_run : box12077_1_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_1_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_1_gram17_right

private def box12077_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram17_right 0 0 10 11 (-180796002362037) false).map Grid.toRows)
private def box12077_1_gram23_left : Option (Grid 12) := box12077_1_gram23_leftRows.map Grid.ofRows
private theorem box12077_1_gram23_left_eq : splitChild? row12077Orientation.signs box12077_1_gram17_right 0 0 10 11 (-180796002362037) false = box12077_1_gram23_left := by decide +kernel

private def box12077_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram17_right 0 0 10 11 (-180796002362037) true).map Grid.toRows)
private def box12077_1_gram23_right : Option (Grid 12) := box12077_1_gram23_rightRows.map Grid.ofRows
private theorem box12077_1_gram23_right_eq : splitChild? row12077Orientation.signs box12077_1_gram17_right 0 0 10 11 (-180796002362037) true = box12077_1_gram23_right := by decide +kernel

private def box12077_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_1_gram24_run0 : Option (Grid 12) := box12077_1_gram24_run0Rows.map Grid.ofRows
private theorem box12077_1_gram24_run0_eq : (box12077_1_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_1_gram24_run0 := by decide +kernel

private theorem box12077_1_gram24_run : box12077_1_gram23_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_1_gram24_run0 :=
  box12077_1_gram24_run0_eq

private def box12077_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram24_run0 0 0 8 10 (-74007615705497) false).map Grid.toRows)
private def box12077_1_gram24_left : Option (Grid 12) := box12077_1_gram24_leftRows.map Grid.ofRows
private theorem box12077_1_gram24_left_eq : splitChild? row12077Orientation.signs box12077_1_gram24_run0 0 0 8 10 (-74007615705497) false = box12077_1_gram24_left := by decide +kernel

private def box12077_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram24_run0 0 0 8 10 (-74007615705497) true).map Grid.toRows)
private def box12077_1_gram24_right : Option (Grid 12) := box12077_1_gram24_rightRows.map Grid.ofRows
private theorem box12077_1_gram24_right_eq : splitChild? row12077Orientation.signs box12077_1_gram24_run0 0 0 8 10 (-74007615705497) true = box12077_1_gram24_right := by decide +kernel

private def box12077_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram24_left.bind (run row12077Orientation.signs 32 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197608470646032403132607230213043107295a2856084706440313260431076a875a887a684a643a64031a6b876b843a691a497ba87ba74baa6b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_1_gram25_run0 : Option (Grid 12) := box12077_1_gram25_run0Rows.map Grid.ofRows
private theorem box12077_1_gram25_run0_eq : (box12077_1_gram24_left.bind (run row12077Orientation.signs 32 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197608470646032403132607230213043107295a2856084706440313260431076a875a887a684a643a64031a6b876b843a691a497ba87ba74baa6b9b4a9a9b8a6b8)) = box12077_1_gram25_run0 := by decide +kernel

private def box12077_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram25_run0.bind (run row12077Orientation.signs 32 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197))).map Grid.toRows)
private def box12077_1_gram25_run32 : Option (Grid 12) := box12077_1_gram25_run32Rows.map Grid.ofRows
private theorem box12077_1_gram25_run32_eq : (box12077_1_gram25_run0.bind (run row12077Orientation.signs 32 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197)) = box12077_1_gram25_run32 := by decide +kernel

private def box12077_1_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram25_run32.bind (run row12077Orientation.signs 2 0x30747483))).map Grid.toRows)
private def box12077_1_gram25_run64 : Option (Grid 12) := box12077_1_gram25_run64Rows.map Grid.ofRows
private theorem box12077_1_gram25_run64_eq : (box12077_1_gram25_run32.bind (run row12077Orientation.signs 2 0x30747483)) = box12077_1_gram25_run64 := by decide +kernel

private theorem box12077_1_gram25_run : box12077_1_gram24_left.bind (run row12077Orientation.signs 66 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197608470646032403132607230213043107295a2856084706440313260431076a875a887a684a643a64031a6b876b843a691a497ba87ba74baa6b9b4a9a9b8a6b8) = box12077_1_gram25_run64 :=
  run_from_eq row12077Orientation.signs 32 34 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197608470646032403132607230213043107295a2856084706440313260431076a875a887a684a643a64031a6b876b843a691a497ba87ba74baa6b9b4a9a9b8a6b8 box12077_1_gram25_run0_eq (run_from_eq row12077Orientation.signs 32 2 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197 box12077_1_gram25_run32_eq (box12077_1_gram25_run64_eq))

def box12077_1_gram25 : Tree 12 := .close 66 0x3074748340737043879272a1436197414031723021304320321061a96198a1b791a781a72197b1a6b1a4a194617470644263917240317230613021304310321042972197608470646032403132607230213043107295a2856084706440313260431076a875a887a684a643a64031a6b876b843a691a497ba87ba74baa6b9b4a9a9b8a6b8
private theorem box12077_1_gram25_checked : box12077_1_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram25_run (by decide +kernel)

private def box12077_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram24_right.bind (run row12077Orientation.signs 17 0x974191a774a6a194917221303210a6b876b82197729591a497ba87baa6b9a9b875a8))).map Grid.toRows)
private def box12077_1_gram26_run0 : Option (Grid 12) := box12077_1_gram26_run0Rows.map Grid.ofRows
private theorem box12077_1_gram26_run0_eq : (box12077_1_gram24_right.bind (run row12077Orientation.signs 17 0x974191a774a6a194917221303210a6b876b82197729591a497ba87baa6b9a9b875a8)) = box12077_1_gram26_run0 := by decide +kernel

private theorem box12077_1_gram26_run : box12077_1_gram24_right.bind (run row12077Orientation.signs 17 0x974191a774a6a194917221303210a6b876b82197729591a497ba87baa6b9a9b875a8) = box12077_1_gram26_run0 :=
  box12077_1_gram26_run0_eq

def box12077_1_gram26 : Tree 12 := .close 17 0x974191a774a6a194917221303210a6b876b82197729591a497ba87baa6b9a9b875a8
private theorem box12077_1_gram26_checked : box12077_1_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram26_run (by decide +kernel)

def box12077_1_gram24 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-74007615705497) box12077_1_gram25 box12077_1_gram26
private theorem box12077_1_gram24_checked : box12077_1_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram24_run box12077_1_gram24_left_eq box12077_1_gram24_right_eq box12077_1_gram25_checked box12077_1_gram26_checked

private def box12077_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram23_right.bind (run row12077Orientation.signs 32 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320321072a9a2b8b3a7219792b682b672b642b6b286b29582957295b084403195b876a8b5a8b5a784a643a682a6a6b875a8a3b791a497ba87ba74baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_1_gram27_run0 : Option (Grid 12) := box12077_1_gram27_run0Rows.map Grid.ofRows
private theorem box12077_1_gram27_run0_eq : (box12077_1_gram23_right.bind (run row12077Orientation.signs 32 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320321072a9a2b8b3a7219792b682b672b642b6b286b29582957295b084403195b876a8b5a8b5a784a643a682a6a6b875a8a3b791a497ba87ba74baa6b9b4a9a9b8)) = box12077_1_gram27_run0 := by decide +kernel

private def box12077_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram27_run0.bind (run row12077Orientation.signs 23 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320))).map Grid.toRows)
private def box12077_1_gram27_run32 : Option (Grid 12) := box12077_1_gram27_run32Rows.map Grid.ofRows
private theorem box12077_1_gram27_run32_eq : (box12077_1_gram27_run0.bind (run row12077Orientation.signs 23 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320)) = box12077_1_gram27_run32 := by decide +kernel

private theorem box12077_1_gram27_run : box12077_1_gram23_right.bind (run row12077Orientation.signs 55 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320321072a9a2b8b3a7219792b682b672b642b6b286b29582957295b084403195b876a8b5a8b5a784a643a682a6a6b875a8a3b791a497ba87ba74baa6b9b4a9a9b8) = box12077_1_gram27_run32 :=
  run_from_eq row12077Orientation.signs 32 23 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320321072a9a2b8b3a7219792b682b672b642b6b286b29582957295b084403195b876a8b5a8b5a784a643a682a6a6b875a8a3b791a497ba87ba74baa6b9b4a9a9b8 box12077_1_gram27_run0_eq (box12077_1_gram27_run32_eq)

def box12077_1_gram27 : Tree 12 := .close 55 0x918691a461a4617481a261302130321060b860a8a1b7a0b791a7b1a4a1947064b173b08291726032403121304320321072a9a2b8b3a7219792b682b672b642b6b286b29582957295b084403195b876a8b5a8b5a784a643a682a6a6b875a8a3b791a497ba87ba74baa6b9b4a9a9b8
private theorem box12077_1_gram27_checked : box12077_1_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram27_run (by decide +kernel)

def box12077_1_gram23 : Tree 12 := .split 0 0x0 10 11 (-180796002362037) box12077_1_gram24 box12077_1_gram27
private theorem box12077_1_gram23_checked : box12077_1_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram23_run box12077_1_gram23_left_eq box12077_1_gram23_right_eq box12077_1_gram24_checked box12077_1_gram27_checked

def box12077_1_gram17 : Tree 12 := .split 7 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7 8 10 (-85872992000668) box12077_1_gram18 box12077_1_gram23
private theorem box12077_1_gram17_checked : box12077_1_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram17_run box12077_1_gram17_left_eq box12077_1_gram17_right_eq box12077_1_gram18_checked box12077_1_gram23_checked

private def box12077_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_1_gram28_run0 : Option (Grid 12) := box12077_1_gram28_run0Rows.map Grid.ofRows
private theorem box12077_1_gram28_run0_eq : (box12077_1_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_1_gram28_run0 := by decide +kernel

private theorem box12077_1_gram28_run : box12077_1_gram16_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_1_gram28_run0 :=
  box12077_1_gram28_run0_eq

private def box12077_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram28_run0 0 0 8 10 (-85872992000668) false).map Grid.toRows)
private def box12077_1_gram28_left : Option (Grid 12) := box12077_1_gram28_leftRows.map Grid.ofRows
private theorem box12077_1_gram28_left_eq : splitChild? row12077Orientation.signs box12077_1_gram28_run0 0 0 8 10 (-85872992000668) false = box12077_1_gram28_left := by decide +kernel

private def box12077_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram28_run0 0 0 8 10 (-85872992000668) true).map Grid.toRows)
private def box12077_1_gram28_right : Option (Grid 12) := box12077_1_gram28_rightRows.map Grid.ofRows
private theorem box12077_1_gram28_right_eq : splitChild? row12077Orientation.signs box12077_1_gram28_run0 0 0 8 10 (-85872992000668) true = box12077_1_gram28_right := by decide +kernel

private def box12077_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram28_left.bind (run row12077Orientation.signs 8 0xb9a6a986a6856582a6b882a6a685a285))).map Grid.toRows)
private def box12077_1_gram29_run0 : Option (Grid 12) := box12077_1_gram29_run0Rows.map Grid.ofRows
private theorem box12077_1_gram29_run0_eq : (box12077_1_gram28_left.bind (run row12077Orientation.signs 8 0xb9a6a986a6856582a6b882a6a685a285)) = box12077_1_gram29_run0 := by decide +kernel

private theorem box12077_1_gram29_run : box12077_1_gram28_left.bind (run row12077Orientation.signs 8 0xb9a6a986a6856582a6b882a6a685a285) = box12077_1_gram29_run0 :=
  box12077_1_gram29_run0_eq

def box12077_1_gram29 : Tree 12 := .close 8 0xb9a6a986a6856582a6b882a6a685a285
private theorem box12077_1_gram29_checked : box12077_1_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram29_run (by decide +kernel)

private def box12077_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram28_right.bind (run row12077Orientation.signs 32 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286a37676b4b1a491a4a19461749172613097ba74bab4a9a9b876a8b3a872a8a3b792b687a684a674a682a6ba86a986b286a286a376a685658287baa6b882a6a685))).map Grid.toRows)
private def box12077_1_gram30_run0 : Option (Grid 12) := box12077_1_gram30_run0Rows.map Grid.ofRows
private theorem box12077_1_gram30_run0_eq : (box12077_1_gram28_right.bind (run row12077Orientation.signs 32 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286a37676b4b1a491a4a19461749172613097ba74bab4a9a9b876a8b3a872a8a3b792b687a684a674a682a6ba86a986b286a286a376a685658287baa6b882a6a685)) = box12077_1_gram30_run0 := by decide +kernel

private def box12077_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram30_run0.bind (run row12077Orientation.signs 16 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286))).map Grid.toRows)
private def box12077_1_gram30_run32 : Option (Grid 12) := box12077_1_gram30_run32Rows.map Grid.ofRows
private theorem box12077_1_gram30_run32_eq : (box12077_1_gram30_run0.bind (run row12077Orientation.signs 16 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286)) = box12077_1_gram30_run32 := by decide +kernel

private theorem box12077_1_gram30_run : box12077_1_gram28_right.bind (run row12077Orientation.signs 48 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286a37676b4b1a491a4a19461749172613097ba74bab4a9a9b876a8b3a872a8a3b792b687a684a674a682a6ba86a986b286a286a376a685658287baa6b882a6a685) = box12077_1_gram30_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286a37676b4b1a491a4a19461749172613097ba74bab4a9a9b876a8b3a872a8a3b792b687a684a674a682a6ba86a986b286a286a376a685658287baa6b882a6a685 box12077_1_gram30_run0_eq (box12077_1_gram30_run32_eq)

def box12077_1_gram30 : Tree 12 := .close 48 0x20414231403121304320321021a940b832a8a3b7a1b792b642b643a6b1a6b286a37676b4b1a491a4a19461749172613097ba74bab4a9a9b876a8b3a872a8a3b792b687a684a674a682a6ba86a986b286a286a376a685658287baa6b882a6a685
private theorem box12077_1_gram30_checked : box12077_1_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram30_run (by decide +kernel)

def box12077_1_gram28 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-85872992000668) box12077_1_gram29 box12077_1_gram30
private theorem box12077_1_gram28_checked : box12077_1_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram28_run box12077_1_gram28_left_eq box12077_1_gram28_right_eq box12077_1_gram29_checked box12077_1_gram30_checked

def box12077_1_gram16 : Tree 12 := .split 1 0xa285 10 11 (-157065249771695) box12077_1_gram17 box12077_1_gram28
private theorem box12077_1_gram16_checked : box12077_1_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram16_run box12077_1_gram16_left_eq box12077_1_gram16_right_eq box12077_1_gram17_checked box12077_1_gram28_checked

private theorem box12077_1_gram31_run : box12077_1_gram15_right.bind (run row12077Orientation.signs 0 0x0) = box12077_1_gram15_right :=
  run_from_zero row12077Orientation.signs 0 box12077_1_gram15_right

private def box12077_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram15_right 0 0 10 11 (-157065249771695) false).map Grid.toRows)
private def box12077_1_gram31_left : Option (Grid 12) := box12077_1_gram31_leftRows.map Grid.ofRows
private theorem box12077_1_gram31_left_eq : splitChild? row12077Orientation.signs box12077_1_gram15_right 0 0 10 11 (-157065249771695) false = box12077_1_gram31_left := by decide +kernel

private def box12077_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram15_right 0 0 10 11 (-157065249771695) true).map Grid.toRows)
private def box12077_1_gram31_right : Option (Grid 12) := box12077_1_gram31_rightRows.map Grid.ofRows
private theorem box12077_1_gram31_right_eq : splitChild? row12077Orientation.signs box12077_1_gram15_right 0 0 10 11 (-157065249771695) true = box12077_1_gram31_right := by decide +kernel

private def box12077_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram31_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_1_gram32_run0 : Option (Grid 12) := box12077_1_gram32_run0Rows.map Grid.ofRows
private theorem box12077_1_gram32_run0_eq : (box12077_1_gram31_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_1_gram32_run0 := by decide +kernel

private theorem box12077_1_gram32_run : box12077_1_gram31_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_1_gram32_run0 :=
  box12077_1_gram32_run0_eq

private def box12077_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram32_run0 0 0 8 10 (-38411486819983) false).map Grid.toRows)
private def box12077_1_gram32_left : Option (Grid 12) := box12077_1_gram32_leftRows.map Grid.ofRows
private theorem box12077_1_gram32_left_eq : splitChild? row12077Orientation.signs box12077_1_gram32_run0 0 0 8 10 (-38411486819983) false = box12077_1_gram32_left := by decide +kernel

private def box12077_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram32_run0 0 0 8 10 (-38411486819983) true).map Grid.toRows)
private def box12077_1_gram32_right : Option (Grid 12) := box12077_1_gram32_rightRows.map Grid.ofRows
private theorem box12077_1_gram32_right_eq : splitChild? row12077Orientation.signs box12077_1_gram32_run0 0 0 8 10 (-38411486819983) true = box12077_1_gram32_right := by decide +kernel

private def box12077_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram32_left.bind (run row12077Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12077_1_gram33_run0 : Option (Grid 12) := box12077_1_gram33_run0Rows.map Grid.ofRows
private theorem box12077_1_gram33_run0_eq : (box12077_1_gram32_left.bind (run row12077Orientation.signs 1 0xa083)) = box12077_1_gram33_run0 := by decide +kernel

private theorem box12077_1_gram33_run : box12077_1_gram32_left.bind (run row12077Orientation.signs 1 0xa083) = box12077_1_gram33_run0 :=
  box12077_1_gram33_run0_eq

private def box12077_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram33_run0 0 0 10 11 (-180796002362037) false).map Grid.toRows)
private def box12077_1_gram33_left : Option (Grid 12) := box12077_1_gram33_leftRows.map Grid.ofRows
private theorem box12077_1_gram33_left_eq : splitChild? row12077Orientation.signs box12077_1_gram33_run0 0 0 10 11 (-180796002362037) false = box12077_1_gram33_left := by decide +kernel

private def box12077_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram33_run0 0 0 10 11 (-180796002362037) true).map Grid.toRows)
private def box12077_1_gram33_right : Option (Grid 12) := box12077_1_gram33_rightRows.map Grid.ofRows
private theorem box12077_1_gram33_right_eq : splitChild? row12077Orientation.signs box12077_1_gram33_run0 0 0 10 11 (-180796002362037) true = box12077_1_gram33_right := by decide +kernel

private def box12077_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram33_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba))).map Grid.toRows)
private def box12077_1_gram34_run0 : Option (Grid 12) := box12077_1_gram34_run0Rows.map Grid.ofRows
private theorem box12077_1_gram34_run0_eq : (box12077_1_gram33_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba)) = box12077_1_gram34_run0 := by decide +kernel

private theorem box12077_1_gram34_run : box12077_1_gram33_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba) = box12077_1_gram34_run0 :=
  box12077_1_gram34_run0_eq

private def box12077_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram34_run0 0 0 8 10 (-50276863115154) false).map Grid.toRows)
private def box12077_1_gram34_left : Option (Grid 12) := box12077_1_gram34_leftRows.map Grid.ofRows
private theorem box12077_1_gram34_left_eq : splitChild? row12077Orientation.signs box12077_1_gram34_run0 0 0 8 10 (-50276863115154) false = box12077_1_gram34_left := by decide +kernel

private def box12077_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram34_run0 0 0 8 10 (-50276863115154) true).map Grid.toRows)
private def box12077_1_gram34_right : Option (Grid 12) := box12077_1_gram34_rightRows.map Grid.ofRows
private theorem box12077_1_gram34_right_eq : splitChild? row12077Orientation.signs box12077_1_gram34_run0 0 0 8 10 (-50276863115154) true = box12077_1_gram34_right := by decide +kernel

private def box12077_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram34_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8))).map Grid.toRows)
private def box12077_1_gram35_run0 : Option (Grid 12) := box12077_1_gram35_run0Rows.map Grid.ofRows
private theorem box12077_1_gram35_run0_eq : (box12077_1_gram34_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8)) = box12077_1_gram35_run0 := by decide +kernel

private theorem box12077_1_gram35_run : box12077_1_gram34_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8) = box12077_1_gram35_run0 :=
  box12077_1_gram35_run0_eq

def box12077_1_gram35 : Tree 12 := .close 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8
private theorem box12077_1_gram35_checked : box12077_1_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram35_run (by decide +kernel)

private def box12077_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram34_right.bind (run row12077Orientation.signs 32 0xb32121303210b3a8a3b7b1a72197b28672958265b1a491a4a194b173917297bab4a9a9b865b875a8b3a8a3b7b3a7a387a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3))).map Grid.toRows)
private def box12077_1_gram36_run0 : Option (Grid 12) := box12077_1_gram36_run0Rows.map Grid.ofRows
private theorem box12077_1_gram36_run0_eq : (box12077_1_gram34_right.bind (run row12077Orientation.signs 32 0xb32121303210b3a8a3b7b1a72197b28672958265b1a491a4a194b173917297bab4a9a9b865b875a8b3a8a3b7b3a7a387a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3)) = box12077_1_gram36_run0 := by decide +kernel

private def box12077_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram36_run0.bind (run row12077Orientation.signs 6 0xb32121303210b3a8a3b7b1a7))).map Grid.toRows)
private def box12077_1_gram36_run32 : Option (Grid 12) := box12077_1_gram36_run32Rows.map Grid.ofRows
private theorem box12077_1_gram36_run32_eq : (box12077_1_gram36_run0.bind (run row12077Orientation.signs 6 0xb32121303210b3a8a3b7b1a7)) = box12077_1_gram36_run32 := by decide +kernel

private theorem box12077_1_gram36_run : box12077_1_gram34_right.bind (run row12077Orientation.signs 38 0xb32121303210b3a8a3b7b1a72197b28672958265b1a491a4a194b173917297bab4a9a9b865b875a8b3a8a3b7b3a7a387a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3) = box12077_1_gram36_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xb32121303210b3a8a3b7b1a72197b28672958265b1a491a4a194b173917297bab4a9a9b865b875a8b3a8a3b7b3a7a387a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3 box12077_1_gram36_run0_eq (box12077_1_gram36_run32_eq)

def box12077_1_gram36 : Tree 12 := .close 38 0xb32121303210b3a8a3b7b1a72197b28672958265b1a491a4a194b173917297bab4a9a9b865b875a8b3a8a3b7b3a7a387a98682957295a68587ba65b997b8a6b895b8b5a875a8b3a8a38787a3
private theorem box12077_1_gram36_checked : box12077_1_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram36_run (by decide +kernel)

def box12077_1_gram34 : Tree 12 := .split 3 0xb5a775a887ba 8 10 (-50276863115154) box12077_1_gram35 box12077_1_gram36
private theorem box12077_1_gram34_checked : box12077_1_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram34_run box12077_1_gram34_left_eq box12077_1_gram34_right_eq box12077_1_gram35_checked box12077_1_gram36_checked

private def box12077_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram33_right.bind (run row12077Orientation.signs 32 0x918691b561b5b195b165b1a491a461a451a4a1949164a183816351636130a9b865b8b5a863a860a8a3b7b5a7b3a765a3a963a6b893b875a8b3a853a8a3b787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_1_gram37_run0 : Option (Grid 12) := box12077_1_gram37_run0Rows.map Grid.ofRows
private theorem box12077_1_gram37_run0_eq : (box12077_1_gram33_right.bind (run row12077Orientation.signs 32 0x918691b561b5b195b165b1a491a461a451a4a1949164a183816351636130a9b865b8b5a863a860a8a3b7b5a7b3a765a3a963a6b893b875a8b3a853a8a3b787baa6b9a9b8b3a8a3b7b3a7)) = box12077_1_gram37_run0 := by decide +kernel

private def box12077_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram37_run0.bind (run row12077Orientation.signs 5 0x918691b561b5b195b165))).map Grid.toRows)
private def box12077_1_gram37_run32 : Option (Grid 12) := box12077_1_gram37_run32Rows.map Grid.ofRows
private theorem box12077_1_gram37_run32_eq : (box12077_1_gram37_run0.bind (run row12077Orientation.signs 5 0x918691b561b5b195b165)) = box12077_1_gram37_run32 := by decide +kernel

private theorem box12077_1_gram37_run : box12077_1_gram33_right.bind (run row12077Orientation.signs 37 0x918691b561b5b195b165b1a491a461a451a4a1949164a183816351636130a9b865b8b5a863a860a8a3b7b5a7b3a765a3a963a6b893b875a8b3a853a8a3b787baa6b9a9b8b3a8a3b7b3a7) = box12077_1_gram37_run32 :=
  run_from_eq row12077Orientation.signs 32 5 0x918691b561b5b195b165b1a491a461a451a4a1949164a183816351636130a9b865b8b5a863a860a8a3b7b5a7b3a765a3a963a6b893b875a8b3a853a8a3b787baa6b9a9b8b3a8a3b7b3a7 box12077_1_gram37_run0_eq (box12077_1_gram37_run32_eq)

def box12077_1_gram37 : Tree 12 := .close 37 0x918691b561b5b195b165b1a491a461a451a4a1949164a183816351636130a9b865b8b5a863a860a8a3b7b5a7b3a765a3a963a6b893b875a8b3a853a8a3b787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_1_gram37_checked : box12077_1_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram37_run (by decide +kernel)

def box12077_1_gram33 : Tree 12 := .split 1 0xa083 10 11 (-180796002362037) box12077_1_gram34 box12077_1_gram37
private theorem box12077_1_gram33_checked : box12077_1_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram33_run box12077_1_gram33_left_eq box12077_1_gram33_right_eq box12077_1_gram34_checked box12077_1_gram37_checked

private def box12077_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram32_right.bind (run row12077Orientation.signs 11 0xb3a8a3b7b3a7b3a8a3b7b3a7a6b8b3a8a985a085a083))).map Grid.toRows)
private def box12077_1_gram38_run0 : Option (Grid 12) := box12077_1_gram38_run0Rows.map Grid.ofRows
private theorem box12077_1_gram38_run0_eq : (box12077_1_gram32_right.bind (run row12077Orientation.signs 11 0xb3a8a3b7b3a7b3a8a3b7b3a7a6b8b3a8a985a085a083)) = box12077_1_gram38_run0 := by decide +kernel

private theorem box12077_1_gram38_run : box12077_1_gram32_right.bind (run row12077Orientation.signs 11 0xb3a8a3b7b3a7b3a8a3b7b3a7a6b8b3a8a985a085a083) = box12077_1_gram38_run0 :=
  box12077_1_gram38_run0_eq

private def box12077_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram38_run0 0 0 10 11 (-180796002362037) false).map Grid.toRows)
private def box12077_1_gram38_left : Option (Grid 12) := box12077_1_gram38_leftRows.map Grid.ofRows
private theorem box12077_1_gram38_left_eq : splitChild? row12077Orientation.signs box12077_1_gram38_run0 0 0 10 11 (-180796002362037) false = box12077_1_gram38_left := by decide +kernel

private def box12077_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram38_run0 0 0 10 11 (-180796002362037) true).map Grid.toRows)
private def box12077_1_gram38_right : Option (Grid 12) := box12077_1_gram38_rightRows.map Grid.ofRows
private theorem box12077_1_gram38_right_eq : splitChild? row12077Orientation.signs box12077_1_gram38_run0 0 0 10 11 (-180796002362037) true = box12077_1_gram38_right := by decide +kernel

private def box12077_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram38_left.bind (run row12077Orientation.signs 25 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8a3b7))).map Grid.toRows)
private def box12077_1_gram39_run0 : Option (Grid 12) := box12077_1_gram39_run0Rows.map Grid.ofRows
private theorem box12077_1_gram39_run0_eq : (box12077_1_gram38_left.bind (run row12077Orientation.signs 25 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8a3b7)) = box12077_1_gram39_run0 := by decide +kernel

private theorem box12077_1_gram39_run : box12077_1_gram38_left.bind (run row12077Orientation.signs 25 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8a3b7) = box12077_1_gram39_run0 :=
  box12077_1_gram39_run0_eq

def box12077_1_gram39 : Tree 12 := .close 25 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8a3b7
private theorem box12077_1_gram39_checked : box12077_1_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram39_run (by decide +kernel)

private def box12077_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram38_right.bind (run row12077Orientation.signs 22 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b7b3a743a6a963a6b993b8a0b8b3a8b0a8a3b7))).map Grid.toRows)
private def box12077_1_gram40_run0 : Option (Grid 12) := box12077_1_gram40_run0Rows.map Grid.ofRows
private theorem box12077_1_gram40_run0_eq : (box12077_1_gram38_right.bind (run row12077Orientation.signs 22 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b7b3a743a6a963a6b993b8a0b8b3a8b0a8a3b7)) = box12077_1_gram40_run0 := by decide +kernel

private theorem box12077_1_gram40_run : box12077_1_gram38_right.bind (run row12077Orientation.signs 22 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b7b3a743a6a963a6b993b8a0b8b3a8b0a8a3b7) = box12077_1_gram40_run0 :=
  box12077_1_gram40_run0_eq

def box12077_1_gram40 : Tree 12 := .close 22 0xa074a064706476a3a063403174bab4a9a9b8a6b863b8b3a8a3b7b3a743a6a963a6b993b8a0b8b3a8b0a8a3b7
private theorem box12077_1_gram40_checked : box12077_1_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram40_run (by decide +kernel)

def box12077_1_gram38 : Tree 12 := .split 11 0xb3a8a3b7b3a7b3a8a3b7b3a7a6b8b3a8a985a085a083 10 11 (-180796002362037) box12077_1_gram39 box12077_1_gram40
private theorem box12077_1_gram38_checked : box12077_1_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram38_run box12077_1_gram38_left_eq box12077_1_gram38_right_eq box12077_1_gram39_checked box12077_1_gram40_checked

def box12077_1_gram32 : Tree 12 := .split 1 0xa3b7 8 10 (-38411486819983) box12077_1_gram33 box12077_1_gram38
private theorem box12077_1_gram32_checked : box12077_1_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram32_run box12077_1_gram32_left_eq box12077_1_gram32_right_eq box12077_1_gram33_checked box12077_1_gram38_checked

private def box12077_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8))).map Grid.toRows)
private def box12077_1_gram41_run0 : Option (Grid 12) := box12077_1_gram41_run0Rows.map Grid.ofRows
private theorem box12077_1_gram41_run0_eq : (box12077_1_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8)) = box12077_1_gram41_run0 := by decide +kernel

private theorem box12077_1_gram41_run : box12077_1_gram31_right.bind (run row12077Orientation.signs 8 0x65b865b9b5a7a6b875a887baa6b9a9b8) = box12077_1_gram41_run0 :=
  box12077_1_gram41_run0_eq

private def box12077_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram41_run0 0 0 8 10 (-38411486819983) false).map Grid.toRows)
private def box12077_1_gram41_left : Option (Grid 12) := box12077_1_gram41_leftRows.map Grid.ofRows
private theorem box12077_1_gram41_left_eq : splitChild? row12077Orientation.signs box12077_1_gram41_run0 0 0 8 10 (-38411486819983) false = box12077_1_gram41_left := by decide +kernel

private def box12077_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram41_run0 0 0 8 10 (-38411486819983) true).map Grid.toRows)
private def box12077_1_gram41_right : Option (Grid 12) := box12077_1_gram41_rightRows.map Grid.ofRows
private theorem box12077_1_gram41_right_eq : splitChild? row12077Orientation.signs box12077_1_gram41_run0 0 0 8 10 (-38411486819983) true = box12077_1_gram41_right := by decide +kernel

private def box12077_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram41_left.bind (run row12077Orientation.signs 32 0xb1a7b19591a4a1949164a18351838163516353623260b130613060b8b3a863a8a3b7ba85b0856085506265b8b5a8b3a860a8a38787a6a986b586a37687baa6b865a8a685a083))).map Grid.toRows)
private def box12077_1_gram42_run0 : Option (Grid 12) := box12077_1_gram42_run0Rows.map Grid.ofRows
private theorem box12077_1_gram42_run0_eq : (box12077_1_gram41_left.bind (run row12077Orientation.signs 32 0xb1a7b19591a4a1949164a18351838163516353623260b130613060b8b3a863a8a3b7ba85b0856085506265b8b5a8b3a860a8a38787a6a986b586a37687baa6b865a8a685a083)) = box12077_1_gram42_run0 := by decide +kernel

private def box12077_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram42_run0.bind (run row12077Orientation.signs 3 0xb1a7b19591a4))).map Grid.toRows)
private def box12077_1_gram42_run32 : Option (Grid 12) := box12077_1_gram42_run32Rows.map Grid.ofRows
private theorem box12077_1_gram42_run32_eq : (box12077_1_gram42_run0.bind (run row12077Orientation.signs 3 0xb1a7b19591a4)) = box12077_1_gram42_run32 := by decide +kernel

private theorem box12077_1_gram42_run : box12077_1_gram41_left.bind (run row12077Orientation.signs 35 0xb1a7b19591a4a1949164a18351838163516353623260b130613060b8b3a863a8a3b7ba85b0856085506265b8b5a8b3a860a8a38787a6a986b586a37687baa6b865a8a685a083) = box12077_1_gram42_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0xb1a7b19591a4a1949164a18351838163516353623260b130613060b8b3a863a8a3b7ba85b0856085506265b8b5a8b3a860a8a38787a6a986b586a37687baa6b865a8a685a083 box12077_1_gram42_run0_eq (box12077_1_gram42_run32_eq)

def box12077_1_gram42 : Tree 12 := .close 35 0xb1a7b19591a4a1949164a18351838163516353623260b130613060b8b3a863a8a3b7ba85b0856085506265b8b5a8b3a860a8a38787a6a986b586a37687baa6b865a8a685a083
private theorem box12077_1_gram42_checked : box12077_1_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram42_run (by decide +kernel)

private def box12077_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram41_right.bind (run row12077Orientation.signs 21 0x3041409890b643a6b085608550626032326065b8a3b7b5a784a6a6b875a8b3a860a8a38787a6a085a083))).map Grid.toRows)
private def box12077_1_gram43_run0 : Option (Grid 12) := box12077_1_gram43_run0Rows.map Grid.ofRows
private theorem box12077_1_gram43_run0_eq : (box12077_1_gram41_right.bind (run row12077Orientation.signs 21 0x3041409890b643a6b085608550626032326065b8a3b7b5a784a6a6b875a8b3a860a8a38787a6a085a083)) = box12077_1_gram43_run0 := by decide +kernel

private theorem box12077_1_gram43_run : box12077_1_gram41_right.bind (run row12077Orientation.signs 21 0x3041409890b643a6b085608550626032326065b8a3b7b5a784a6a6b875a8b3a860a8a38787a6a085a083) = box12077_1_gram43_run0 :=
  box12077_1_gram43_run0_eq

def box12077_1_gram43 : Tree 12 := .close 21 0x3041409890b643a6b085608550626032326065b8a3b7b5a784a6a6b875a8b3a860a8a38787a6a085a083
private theorem box12077_1_gram43_checked : box12077_1_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram43_run (by decide +kernel)

def box12077_1_gram41 : Tree 12 := .split 8 0x65b865b9b5a7a6b875a887baa6b9a9b8 8 10 (-38411486819983) box12077_1_gram42 box12077_1_gram43
private theorem box12077_1_gram41_checked : box12077_1_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram41_run box12077_1_gram41_left_eq box12077_1_gram41_right_eq box12077_1_gram42_checked box12077_1_gram43_checked

def box12077_1_gram31 : Tree 12 := .split 0 0x0 10 11 (-157065249771695) box12077_1_gram32 box12077_1_gram41
private theorem box12077_1_gram31_checked : box12077_1_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram31_run box12077_1_gram31_left_eq box12077_1_gram31_right_eq box12077_1_gram32_checked box12077_1_gram41_checked

def box12077_1_gram15 : Tree 12 := .split 0 0x0 8 10 (-62142239410325) box12077_1_gram16 box12077_1_gram31
private theorem box12077_1_gram15_checked : box12077_1_gram15.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram15_run box12077_1_gram15_left_eq box12077_1_gram15_right_eq box12077_1_gram16_checked box12077_1_gram31_checked

private theorem box12077_1_gram44_run : box12077_1_gram14_right.bind (run row12077Orientation.signs 0 0x0) = box12077_1_gram14_right :=
  run_from_zero row12077Orientation.signs 0 box12077_1_gram14_right

private def box12077_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram14_right 0 0 8 10 (-62142239410325) false).map Grid.toRows)
private def box12077_1_gram44_left : Option (Grid 12) := box12077_1_gram44_leftRows.map Grid.ofRows
private theorem box12077_1_gram44_left_eq : splitChild? row12077Orientation.signs box12077_1_gram14_right 0 0 8 10 (-62142239410325) false = box12077_1_gram44_left := by decide +kernel

private def box12077_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram14_right 0 0 8 10 (-62142239410325) true).map Grid.toRows)
private def box12077_1_gram44_right : Option (Grid 12) := box12077_1_gram44_rightRows.map Grid.ofRows
private theorem box12077_1_gram44_right_eq : splitChild? row12077Orientation.signs box12077_1_gram14_right 0 0 8 10 (-62142239410325) true = box12077_1_gram44_right := by decide +kernel

private def box12077_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram44_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8))).map Grid.toRows)
private def box12077_1_gram45_run0 : Option (Grid 12) := box12077_1_gram45_run0Rows.map Grid.ofRows
private theorem box12077_1_gram45_run0_eq : (box12077_1_gram44_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8)) = box12077_1_gram45_run0 := by decide +kernel

private theorem box12077_1_gram45_run : box12077_1_gram44_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8) = box12077_1_gram45_run0 :=
  box12077_1_gram45_run0_eq

def box12077_1_gram45 : Tree 12 := .close 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8
private theorem box12077_1_gram45_checked : box12077_1_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram45_run (by decide +kernel)

private def box12077_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram44_right.bind (run row12077Orientation.signs 10 0xa0839062a376a6b8a6b9a9b8a0b8b0a8a685a085))).map Grid.toRows)
private def box12077_1_gram46_run0 : Option (Grid 12) := box12077_1_gram46_run0Rows.map Grid.ofRows
private theorem box12077_1_gram46_run0_eq : (box12077_1_gram44_right.bind (run row12077Orientation.signs 10 0xa0839062a376a6b8a6b9a9b8a0b8b0a8a685a085)) = box12077_1_gram46_run0 := by decide +kernel

private theorem box12077_1_gram46_run : box12077_1_gram44_right.bind (run row12077Orientation.signs 10 0xa0839062a376a6b8a6b9a9b8a0b8b0a8a685a085) = box12077_1_gram46_run0 :=
  box12077_1_gram46_run0_eq

private def box12077_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram46_run0 0 0 10 11 (-62142239410325) false).map Grid.toRows)
private def box12077_1_gram46_left : Option (Grid 12) := box12077_1_gram46_leftRows.map Grid.ofRows
private theorem box12077_1_gram46_left_eq : splitChild? row12077Orientation.signs box12077_1_gram46_run0 0 0 10 11 (-62142239410325) false = box12077_1_gram46_left := by decide +kernel

private def box12077_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram46_run0 0 0 10 11 (-62142239410325) true).map Grid.toRows)
private def box12077_1_gram46_right : Option (Grid 12) := box12077_1_gram46_rightRows.map Grid.ofRows
private theorem box12077_1_gram46_right_eq : splitChild? row12077Orientation.signs box12077_1_gram46_run0 0 0 10 11 (-62142239410325) true = box12077_1_gram46_right := by decide +kernel

private def box12077_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram46_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba))).map Grid.toRows)
private def box12077_1_gram47_run0 : Option (Grid 12) := box12077_1_gram47_run0Rows.map Grid.ofRows
private theorem box12077_1_gram47_run0_eq : (box12077_1_gram46_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba)) = box12077_1_gram47_run0 := by decide +kernel

private theorem box12077_1_gram47_run : box12077_1_gram46_left.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba) = box12077_1_gram47_run0 :=
  box12077_1_gram47_run0_eq

private def box12077_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram47_run0 0 0 8 10 (-38411486819983) false).map Grid.toRows)
private def box12077_1_gram47_left : Option (Grid 12) := box12077_1_gram47_leftRows.map Grid.ofRows
private theorem box12077_1_gram47_left_eq : splitChild? row12077Orientation.signs box12077_1_gram47_run0 0 0 8 10 (-38411486819983) false = box12077_1_gram47_left := by decide +kernel

private def box12077_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_1_gram47_run0 0 0 8 10 (-38411486819983) true).map Grid.toRows)
private def box12077_1_gram47_right : Option (Grid 12) := box12077_1_gram47_rightRows.map Grid.ofRows
private theorem box12077_1_gram47_right_eq : splitChild? row12077Orientation.signs box12077_1_gram47_run0 0 0 8 10 (-38411486819983) true = box12077_1_gram47_right := by decide +kernel

private def box12077_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram47_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_1_gram48_run0 : Option (Grid 12) := box12077_1_gram48_run0Rows.map Grid.ofRows
private theorem box12077_1_gram48_run0_eq : (box12077_1_gram47_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_1_gram48_run0 := by decide +kernel

private theorem box12077_1_gram48_run : box12077_1_gram47_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_1_gram48_run0 :=
  box12077_1_gram48_run0_eq

def box12077_1_gram48 : Tree 12 := .close 2 0xba86a685
private theorem box12077_1_gram48_checked : box12077_1_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box12077_1_gram48_run (by decide +kernel)

private def box12077_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram47_right.bind (run row12077Orientation.signs 20 0xb1a8b1a7a19491323260213093b8b3a860a8a3b760323260b130a9b8a6b8b3a8b0a860a8a083a380))).map Grid.toRows)
private def box12077_1_gram49_run0 : Option (Grid 12) := box12077_1_gram49_run0Rows.map Grid.ofRows
private theorem box12077_1_gram49_run0_eq : (box12077_1_gram47_right.bind (run row12077Orientation.signs 20 0xb1a8b1a7a19491323260213093b8b3a860a8a3b760323260b130a9b8a6b8b3a8b0a860a8a083a380)) = box12077_1_gram49_run0 := by decide +kernel

private theorem box12077_1_gram49_run : box12077_1_gram47_right.bind (run row12077Orientation.signs 20 0xb1a8b1a7a19491323260213093b8b3a860a8a3b760323260b130a9b8a6b8b3a8b0a860a8a083a380) = box12077_1_gram49_run0 :=
  box12077_1_gram49_run0_eq

def box12077_1_gram49 : Tree 12 := .close 20 0xb1a8b1a7a19491323260213093b8b3a860a8a3b760323260b130a9b8a6b8b3a8b0a860a8a083a380
private theorem box12077_1_gram49_checked : box12077_1_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram49_run (by decide +kernel)

def box12077_1_gram47 : Tree 12 := .split 4 0x65b9b5a775a887ba 8 10 (-38411486819983) box12077_1_gram48 box12077_1_gram49
private theorem box12077_1_gram47_checked : box12077_1_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box12077_1_gram47_run box12077_1_gram47_left_eq box12077_1_gram47_right_eq box12077_1_gram48_checked box12077_1_gram49_checked

private def box12077_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_1_gram46_right.bind (run row12077Orientation.signs 22 0x986090b860b8b0a880a660a2a062a65260b8b0a890b6a286a083a25065a860a8a3765092a6b8a0b890b8b0a8))).map Grid.toRows)
private def box12077_1_gram50_run0 : Option (Grid 12) := box12077_1_gram50_run0Rows.map Grid.ofRows
private theorem box12077_1_gram50_run0_eq : (box12077_1_gram46_right.bind (run row12077Orientation.signs 22 0x986090b860b8b0a880a660a2a062a65260b8b0a890b6a286a083a25065a860a8a3765092a6b8a0b890b8b0a8)) = box12077_1_gram50_run0 := by decide +kernel

private theorem box12077_1_gram50_run : box12077_1_gram46_right.bind (run row12077Orientation.signs 22 0x986090b860b8b0a880a660a2a062a65260b8b0a890b6a286a083a25065a860a8a3765092a6b8a0b890b8b0a8) = box12077_1_gram50_run0 :=
  box12077_1_gram50_run0_eq

def box12077_1_gram50 : Tree 12 := .close 22 0x986090b860b8b0a880a660a2a062a65260b8b0a890b6a286a083a25065a860a8a3765092a6b8a0b890b8b0a8
private theorem box12077_1_gram50_checked : box12077_1_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box12077_1_gram50_run (by decide +kernel)

def box12077_1_gram46 : Tree 12 := .split 10 0xa0839062a376a6b8a6b9a9b8a0b8b0a8a685a085 10 11 (-62142239410325) box12077_1_gram47 box12077_1_gram50
private theorem box12077_1_gram46_checked : box12077_1_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram46_run box12077_1_gram46_left_eq box12077_1_gram46_right_eq box12077_1_gram47_checked box12077_1_gram50_checked

def box12077_1_gram44 : Tree 12 := .split 0 0x0 8 10 (-62142239410325) box12077_1_gram45 box12077_1_gram46
private theorem box12077_1_gram44_checked : box12077_1_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram44_run box12077_1_gram44_left_eq box12077_1_gram44_right_eq box12077_1_gram45_checked box12077_1_gram46_checked

def box12077_1_gram14 : Tree 12 := .split 0 0x0 10 11 (-109603744591010) box12077_1_gram15 box12077_1_gram44
theorem box12077_1_gram14_checked : box12077_1_gram14.checkToFrom row12077Orientation.signs (fun _ => false) box12077_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_1_gram14_run box12077_1_gram14_left_eq box12077_1_gram14_right_eq box12077_1_gram15_checked box12077_1_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
