module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box01.Bounds

/-! # Gram checks for row 27658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram2_right.bind (run row27658Orientation.signs 2 0x80717130))).map Grid.toRows)
private def box27658_1_gram16_run0 : Option (Grid 12) := box27658_1_gram16_run0Rows.map Grid.ofRows
private theorem box27658_1_gram16_run0_eq : (box27658_1_gram2_right.bind (run row27658Orientation.signs 2 0x80717130)) = box27658_1_gram16_run0 := by decide +kernel

private theorem box27658_1_gram16_run : box27658_1_gram2_right.bind (run row27658Orientation.signs 2 0x80717130) = box27658_1_gram16_run0 :=
  box27658_1_gram16_run0_eq

private def box27658_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram16_run0 0 0 1 7 (-129595451649678) false).map Grid.toRows)
private def box27658_1_gram16_left : Option (Grid 12) := box27658_1_gram16_leftRows.map Grid.ofRows
private theorem box27658_1_gram16_left_eq : splitChild? row27658Orientation.signs box27658_1_gram16_run0 0 0 1 7 (-129595451649678) false = box27658_1_gram16_left := by decide +kernel

private def box27658_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram16_run0 0 0 1 7 (-129595451649678) true).map Grid.toRows)
private def box27658_1_gram16_right : Option (Grid 12) := box27658_1_gram16_rightRows.map Grid.ofRows
private theorem box27658_1_gram16_right_eq : splitChild? row27658Orientation.signs box27658_1_gram16_run0 0 0 1 7 (-129595451649678) true = box27658_1_gram16_right := by decide +kernel

private def box27658_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram16_left.bind (run row27658Orientation.signs 15 0xb184b19391737310b384b0834350b3845041435091745471437180715071))).map Grid.toRows)
private def box27658_1_gram17_run0 : Option (Grid 12) := box27658_1_gram17_run0Rows.map Grid.ofRows
private theorem box27658_1_gram17_run0_eq : (box27658_1_gram16_left.bind (run row27658Orientation.signs 15 0xb184b19391737310b384b0834350b3845041435091745471437180715071)) = box27658_1_gram17_run0 := by decide +kernel

private theorem box27658_1_gram17_run : box27658_1_gram16_left.bind (run row27658Orientation.signs 15 0xb184b19391737310b384b0834350b3845041435091745471437180715071) = box27658_1_gram17_run0 :=
  box27658_1_gram17_run0_eq

private def box27658_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram17_run0 0 0 0 7 (83187059625918) false).map Grid.toRows)
private def box27658_1_gram17_left : Option (Grid 12) := box27658_1_gram17_leftRows.map Grid.ofRows
private theorem box27658_1_gram17_left_eq : splitChild? row27658Orientation.signs box27658_1_gram17_run0 0 0 0 7 (83187059625918) false = box27658_1_gram17_left := by decide +kernel

private def box27658_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram17_run0 0 0 0 7 (83187059625918) true).map Grid.toRows)
private def box27658_1_gram17_right : Option (Grid 12) := box27658_1_gram17_rightRows.map Grid.ofRows
private theorem box27658_1_gram17_right_eq : splitChild? row27658Orientation.signs box27658_1_gram17_run0 0 0 0 7 (83187059625918) true = box27658_1_gram17_right := by decide +kernel

private def box27658_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram17_left.bind (run row27658Orientation.signs 28 0x65ba63979740b540b08490735041403197404310907340514031437097402130612080736073763254714371507140314370327071307310))).map Grid.toRows)
private def box27658_1_gram18_run0 : Option (Grid 12) := box27658_1_gram18_run0Rows.map Grid.ofRows
private theorem box27658_1_gram18_run0_eq : (box27658_1_gram17_left.bind (run row27658Orientation.signs 28 0x65ba63979740b540b08490735041403197404310907340514031437097402130612080736073763254714371507140314370327071307310)) = box27658_1_gram18_run0 := by decide +kernel

private theorem box27658_1_gram18_run : box27658_1_gram17_left.bind (run row27658Orientation.signs 28 0x65ba63979740b540b08490735041403197404310907340514031437097402130612080736073763254714371507140314370327071307310) = box27658_1_gram18_run0 :=
  box27658_1_gram18_run0_eq

private def box27658_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram18_run0 0 0 0 7 (72664649518121) false).map Grid.toRows)
private def box27658_1_gram18_left : Option (Grid 12) := box27658_1_gram18_leftRows.map Grid.ofRows
private theorem box27658_1_gram18_left_eq : splitChild? row27658Orientation.signs box27658_1_gram18_run0 0 0 0 7 (72664649518121) false = box27658_1_gram18_left := by decide +kernel

private def box27658_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram18_run0 0 0 0 7 (72664649518121) true).map Grid.toRows)
private def box27658_1_gram18_right : Option (Grid 12) := box27658_1_gram18_rightRows.map Grid.ofRows
private theorem box27658_1_gram18_right_eq : splitChild? row27658Orientation.signs box27658_1_gram18_run0 0 0 0 7 (72664649518121) true = box27658_1_gram18_right := by decide +kernel

private def box27658_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram18_left.bind (run row27658Orientation.signs 32 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352a15276326132a261a3515321b5402130a3b96397a9b6b6a5a165b384b08465738273527361738073507376326132547150715341403143703270974071307310))).map Grid.toRows)
private def box27658_1_gram19_run0 : Option (Grid 12) := box27658_1_gram19_run0Rows.map Grid.ofRows
private theorem box27658_1_gram19_run0_eq : (box27658_1_gram18_left.bind (run row27658Orientation.signs 32 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352a15276326132a261a3515321b5402130a3b96397a9b6b6a5a165b384b08465738273527361738073507376326132547150715341403143703270974071307310)) = box27658_1_gram19_run0 := by decide +kernel

private def box27658_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram19_run0.bind (run row27658Orientation.signs 13 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352))).map Grid.toRows)
private def box27658_1_gram19_run32 : Option (Grid 12) := box27658_1_gram19_run32Rows.map Grid.ofRows
private theorem box27658_1_gram19_run32_eq : (box27658_1_gram19_run0.bind (run row27658Orientation.signs 13 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352)) = box27658_1_gram19_run32 := by decide +kernel

private theorem box27658_1_gram19_run : box27658_1_gram18_left.bind (run row27658Orientation.signs 45 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352a15276326132a261a3515321b5402130a3b96397a9b6b6a5a165b384b08465738273527361738073507376326132547150715341403143703270974071307310) = box27658_1_gram19_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352a15276326132a261a3515321b5402130a3b96397a9b6b6a5a165b384b08465738273527361738073507376326132547150715341403143703270974071307310 box27658_1_gram19_run0_eq (box27658_1_gram19_run32_eq)

def box27658_1_gram19 : Tree 12 := .close 45 0x21b8b287b1a6b7a5b6a5b2a5a17565a365735273a763a263a352a15276326132a261a3515321b5402130a3b96397a9b6b6a5a165b384b08465738273527361738073507376326132547150715341403143703270974071307310
private theorem box27658_1_gram19_checked : box27658_1_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram19_run (by decide +kernel)

private def box27658_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram18_right.bind (run row27658Orientation.signs 24 0x21b8b287b176b6a5b2a5a265b584b7938573657384738273527381736173217376537632547153714371327071307310))).map Grid.toRows)
private def box27658_1_gram20_run0 : Option (Grid 12) := box27658_1_gram20_run0Rows.map Grid.ofRows
private theorem box27658_1_gram20_run0_eq : (box27658_1_gram18_right.bind (run row27658Orientation.signs 24 0x21b8b287b176b6a5b2a5a265b584b7938573657384738273527381736173217376537632547153714371327071307310)) = box27658_1_gram20_run0 := by decide +kernel

private theorem box27658_1_gram20_run : box27658_1_gram18_right.bind (run row27658Orientation.signs 24 0x21b8b287b176b6a5b2a5a265b584b7938573657384738273527381736173217376537632547153714371327071307310) = box27658_1_gram20_run0 :=
  box27658_1_gram20_run0_eq

def box27658_1_gram20 : Tree 12 := .close 24 0x21b8b287b176b6a5b2a5a265b584b7938573657384738273527381736173217376537632547153714371327071307310
private theorem box27658_1_gram20_checked : box27658_1_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram20_run (by decide +kernel)

def box27658_1_gram18 : Tree 12 := .split 28 0x65ba63979740b540b08490735041403197404310907340514031437097402130612080736073763254714371507140314370327071307310 0 7 (72664649518121) box27658_1_gram19 box27658_1_gram20
private theorem box27658_1_gram18_checked : box27658_1_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram18_run box27658_1_gram18_left_eq box27658_1_gram18_right_eq box27658_1_gram19_checked box27658_1_gram20_checked

private def box27658_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram17_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_1_gram21_run0 : Option (Grid 12) := box27658_1_gram21_run0Rows.map Grid.ofRows
private theorem box27658_1_gram21_run0_eq : (box27658_1_gram17_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_1_gram21_run0 := by decide +kernel

private theorem box27658_1_gram21_run : box27658_1_gram17_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_1_gram21_run0 :=
  box27658_1_gram21_run0_eq

def box27658_1_gram21 : Tree 12 := .close 1 0x7210
private theorem box27658_1_gram21_checked : box27658_1_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram21_run (by decide +kernel)

def box27658_1_gram17 : Tree 12 := .split 15 0xb184b19391737310b384b0834350b3845041435091745471437180715071 0 7 (83187059625918) box27658_1_gram18 box27658_1_gram21
private theorem box27658_1_gram17_checked : box27658_1_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram17_run box27658_1_gram17_left_eq box27658_1_gram17_right_eq box27658_1_gram18_checked box27658_1_gram21_checked

private def box27658_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram16_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_1_gram22_run0 : Option (Grid 12) := box27658_1_gram22_run0Rows.map Grid.ofRows
private theorem box27658_1_gram22_run0_eq : (box27658_1_gram16_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_1_gram22_run0 := by decide +kernel

private theorem box27658_1_gram22_run : box27658_1_gram16_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_1_gram22_run0 :=
  box27658_1_gram22_run0_eq

private def box27658_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram22_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27658_1_gram22_left : Option (Grid 12) := box27658_1_gram22_leftRows.map Grid.ofRows
private theorem box27658_1_gram22_left_eq : splitChild? row27658Orientation.signs box27658_1_gram22_run0 0 0 0 7 (85872992000666) false = box27658_1_gram22_left := by decide +kernel

private def box27658_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram22_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27658_1_gram22_right : Option (Grid 12) := box27658_1_gram22_rightRows.map Grid.ofRows
private theorem box27658_1_gram22_right_eq : splitChild? row27658Orientation.signs box27658_1_gram22_run0 0 0 0 7 (85872992000666) true = box27658_1_gram22_right := by decide +kernel

private theorem box27658_1_gram23_run : box27658_1_gram22_left.bind (run row27658Orientation.signs 0 0x0) = box27658_1_gram22_left :=
  run_from_zero row27658Orientation.signs 0 box27658_1_gram22_left

private def box27658_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram22_left 0 0 1 7 (-116867727128932) false).map Grid.toRows)
private def box27658_1_gram23_left : Option (Grid 12) := box27658_1_gram23_leftRows.map Grid.ofRows
private theorem box27658_1_gram23_left_eq : splitChild? row27658Orientation.signs box27658_1_gram22_left 0 0 1 7 (-116867727128932) false = box27658_1_gram23_left := by decide +kernel

private def box27658_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram22_left 0 0 1 7 (-116867727128932) true).map Grid.toRows)
private def box27658_1_gram23_right : Option (Grid 12) := box27658_1_gram23_rightRows.map Grid.ofRows
private theorem box27658_1_gram23_right_eq : splitChild? row27658Orientation.signs box27658_1_gram22_left 0 0 1 7 (-116867727128932) true = box27658_1_gram23_right := by decide +kernel

private def box27658_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram23_left.bind (run row27658Orientation.signs 9 0xb38443508541504150212130547143718071))).map Grid.toRows)
private def box27658_1_gram24_run0 : Option (Grid 12) := box27658_1_gram24_run0Rows.map Grid.ofRows
private theorem box27658_1_gram24_run0_eq : (box27658_1_gram23_left.bind (run row27658Orientation.signs 9 0xb38443508541504150212130547143718071)) = box27658_1_gram24_run0 := by decide +kernel

private theorem box27658_1_gram24_run : box27658_1_gram23_left.bind (run row27658Orientation.signs 9 0xb38443508541504150212130547143718071) = box27658_1_gram24_run0 :=
  box27658_1_gram24_run0_eq

private def box27658_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram24_run0 0 0 0 7 (74007615705495) false).map Grid.toRows)
private def box27658_1_gram24_left : Option (Grid 12) := box27658_1_gram24_leftRows.map Grid.ofRows
private theorem box27658_1_gram24_left_eq : splitChild? row27658Orientation.signs box27658_1_gram24_run0 0 0 0 7 (74007615705495) false = box27658_1_gram24_left := by decide +kernel

private def box27658_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram24_run0 0 0 0 7 (74007615705495) true).map Grid.toRows)
private def box27658_1_gram24_right : Option (Grid 12) := box27658_1_gram24_rightRows.map Grid.ofRows
private theorem box27658_1_gram24_right_eq : splitChild? row27658Orientation.signs box27658_1_gram24_run0 0 0 0 7 (74007615705495) true = box27658_1_gram24_right := by decide +kernel

private def box27658_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram24_left.bind (run row27658Orientation.signs 11 0xb5402130b084b0838073615265324031437032707310))).map Grid.toRows)
private def box27658_1_gram25_run0 : Option (Grid 12) := box27658_1_gram25_run0Rows.map Grid.ofRows
private theorem box27658_1_gram25_run0_eq : (box27658_1_gram24_left.bind (run row27658Orientation.signs 11 0xb5402130b084b0838073615265324031437032707310)) = box27658_1_gram25_run0 := by decide +kernel

private theorem box27658_1_gram25_run : box27658_1_gram24_left.bind (run row27658Orientation.signs 11 0xb5402130b084b0838073615265324031437032707310) = box27658_1_gram25_run0 :=
  box27658_1_gram25_run0_eq

private def box27658_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram25_run0 0 0 1 7 (-123231589389305) false).map Grid.toRows)
private def box27658_1_gram25_left : Option (Grid 12) := box27658_1_gram25_leftRows.map Grid.ofRows
private theorem box27658_1_gram25_left_eq : splitChild? row27658Orientation.signs box27658_1_gram25_run0 0 0 1 7 (-123231589389305) false = box27658_1_gram25_left := by decide +kernel

private def box27658_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram25_run0 0 0 1 7 (-123231589389305) true).map Grid.toRows)
private def box27658_1_gram25_right : Option (Grid 12) := box27658_1_gram25_rightRows.map Grid.ofRows
private theorem box27658_1_gram25_right_eq : splitChild? row27658Orientation.signs box27658_1_gram25_run0 0 0 1 7 (-123231589389305) true = box27658_1_gram25_right := by decide +kernel

private def box27658_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram25_left.bind (run row27658Orientation.signs 32 0x6397b296b6a56573763263977632b2909270974095406397907376329740217490734270974065bab584b08442514051854153414031857154714371507132707310))).map Grid.toRows)
private def box27658_1_gram26_run0 : Option (Grid 12) := box27658_1_gram26_run0Rows.map Grid.ofRows
private theorem box27658_1_gram26_run0_eq : (box27658_1_gram25_left.bind (run row27658Orientation.signs 32 0x6397b296b6a56573763263977632b2909270974095406397907376329740217490734270974065bab584b08442514051854153414031857154714371507132707310)) = box27658_1_gram26_run0 := by decide +kernel

private def box27658_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram26_run0.bind (run row27658Orientation.signs 1 0x6397))).map Grid.toRows)
private def box27658_1_gram26_run32 : Option (Grid 12) := box27658_1_gram26_run32Rows.map Grid.ofRows
private theorem box27658_1_gram26_run32_eq : (box27658_1_gram26_run0.bind (run row27658Orientation.signs 1 0x6397)) = box27658_1_gram26_run32 := by decide +kernel

private theorem box27658_1_gram26_run : box27658_1_gram25_left.bind (run row27658Orientation.signs 33 0x6397b296b6a56573763263977632b2909270974095406397907376329740217490734270974065bab584b08442514051854153414031857154714371507132707310) = box27658_1_gram26_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x6397b296b6a56573763263977632b2909270974095406397907376329740217490734270974065bab584b08442514051854153414031857154714371507132707310 box27658_1_gram26_run0_eq (box27658_1_gram26_run32_eq)

private def box27658_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram26_run32 0 0 0 7 (68074927557909) false).map Grid.toRows)
private def box27658_1_gram26_left : Option (Grid 12) := box27658_1_gram26_leftRows.map Grid.ofRows
private theorem box27658_1_gram26_left_eq : splitChild? row27658Orientation.signs box27658_1_gram26_run32 0 0 0 7 (68074927557909) false = box27658_1_gram26_left := by decide +kernel

private def box27658_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram26_run32 0 0 0 7 (68074927557909) true).map Grid.toRows)
private def box27658_1_gram26_right : Option (Grid 12) := box27658_1_gram26_rightRows.map Grid.ofRows
private theorem box27658_1_gram26_right_eq : splitChild? row27658Orientation.signs box27658_1_gram26_run32 0 0 0 7 (68074927557909) true = box27658_1_gram26_right := by decide +kernel

private def box27658_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram26_left.bind (run row27658Orientation.signs 26 0x65a3a3526532a26153414370a3b9a3976397a9b6b6a5a165b593b352763265326132437152714071534143703270217097407310))).map Grid.toRows)
private def box27658_1_gram27_run0 : Option (Grid 12) := box27658_1_gram27_run0Rows.map Grid.ofRows
private theorem box27658_1_gram27_run0_eq : (box27658_1_gram26_left.bind (run row27658Orientation.signs 26 0x65a3a3526532a26153414370a3b9a3976397a9b6b6a5a165b593b352763265326132437152714071534143703270217097407310)) = box27658_1_gram27_run0 := by decide +kernel

private theorem box27658_1_gram27_run : box27658_1_gram26_left.bind (run row27658Orientation.signs 26 0x65a3a3526532a26153414370a3b9a3976397a9b6b6a5a165b593b352763265326132437152714071534143703270217097407310) = box27658_1_gram27_run0 :=
  box27658_1_gram27_run0_eq

def box27658_1_gram27 : Tree 12 := .close 26 0x65a3a3526532a26153414370a3b9a3976397a9b6b6a5a165b593b352763265326132437152714071534143703270217097407310
private theorem box27658_1_gram27_checked : box27658_1_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram27_run (by decide +kernel)

private def box27658_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram26_right.bind (run row27658Orientation.signs 25 0xa653a3526532534165baa3b96397a9b6b376b6a5a265b793b59365735273b3527632437152715341b7904370327021707310))).map Grid.toRows)
private def box27658_1_gram28_run0 : Option (Grid 12) := box27658_1_gram28_run0Rows.map Grid.ofRows
private theorem box27658_1_gram28_run0_eq : (box27658_1_gram26_right.bind (run row27658Orientation.signs 25 0xa653a3526532534165baa3b96397a9b6b376b6a5a265b793b59365735273b3527632437152715341b7904370327021707310)) = box27658_1_gram28_run0 := by decide +kernel

private theorem box27658_1_gram28_run : box27658_1_gram26_right.bind (run row27658Orientation.signs 25 0xa653a3526532534165baa3b96397a9b6b376b6a5a265b793b59365735273b3527632437152715341b7904370327021707310) = box27658_1_gram28_run0 :=
  box27658_1_gram28_run0_eq

def box27658_1_gram28 : Tree 12 := .close 25 0xa653a3526532534165baa3b96397a9b6b376b6a5a265b793b59365735273b3527632437152715341b7904370327021707310
private theorem box27658_1_gram28_checked : box27658_1_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram28_run (by decide +kernel)

def box27658_1_gram26 : Tree 12 := .split 33 0x6397b296b6a56573763263977632b2909270974095406397907376329740217490734270974065bab584b08442514051854153414031857154714371507132707310 0 7 (68074927557909) box27658_1_gram27 box27658_1_gram28
private theorem box27658_1_gram26_checked : box27658_1_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram26_run box27658_1_gram26_left_eq box27658_1_gram26_right_eq box27658_1_gram27_checked box27658_1_gram28_checked

private def box27658_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram25_right.bind (run row27658Orientation.signs 32 0x21baa296a952a152b281a296b184b193b1529152b29092709170a95097409540b296b6a5b38490736532405153219270974065bab584a05285715471827152715071407121707310))).map Grid.toRows)
private def box27658_1_gram29_run0 : Option (Grid 12) := box27658_1_gram29_run0Rows.map Grid.ofRows
private theorem box27658_1_gram29_run0_eq : (box27658_1_gram25_right.bind (run row27658Orientation.signs 32 0x21baa296a952a152b281a296b184b193b1529152b29092709170a95097409540b296b6a5b38490736532405153219270974065bab584a05285715471827152715071407121707310)) = box27658_1_gram29_run0 := by decide +kernel

private def box27658_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram29_run0.bind (run row27658Orientation.signs 4 0x21baa296a952a152))).map Grid.toRows)
private def box27658_1_gram29_run32 : Option (Grid 12) := box27658_1_gram29_run32Rows.map Grid.ofRows
private theorem box27658_1_gram29_run32_eq : (box27658_1_gram29_run0.bind (run row27658Orientation.signs 4 0x21baa296a952a152)) = box27658_1_gram29_run32 := by decide +kernel

private theorem box27658_1_gram29_run : box27658_1_gram25_right.bind (run row27658Orientation.signs 36 0x21baa296a952a152b281a296b184b193b1529152b29092709170a95097409540b296b6a5b38490736532405153219270974065bab584a05285715471827152715071407121707310) = box27658_1_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x21baa296a952a152b281a296b184b193b1529152b29092709170a95097409540b296b6a5b38490736532405153219270974065bab584a05285715471827152715071407121707310 box27658_1_gram29_run0_eq (box27658_1_gram29_run32_eq)

def box27658_1_gram29 : Tree 12 := .close 36 0x21baa296a952a152b281a296b184b193b1529152b29092709170a95097409540b296b6a5b38490736532405153219270974065bab584a05285715471827152715071407121707310
private theorem box27658_1_gram29_checked : box27658_1_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram29_run (by decide +kernel)

def box27658_1_gram25 : Tree 12 := .split 11 0xb5402130b084b0838073615265324031437032707310 1 7 (-123231589389305) box27658_1_gram26 box27658_1_gram29
private theorem box27658_1_gram25_checked : box27658_1_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram25_run box27658_1_gram25_left_eq box27658_1_gram25_right_eq box27658_1_gram26_checked box27658_1_gram29_checked

private def box27658_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram24_right.bind (run row27658Orientation.signs 20 0x974065bab540b084613240514031b083617321739073807361727632437180715071327097407310))).map Grid.toRows)
private def box27658_1_gram30_run0 : Option (Grid 12) := box27658_1_gram30_run0Rows.map Grid.ofRows
private theorem box27658_1_gram30_run0_eq : (box27658_1_gram24_right.bind (run row27658Orientation.signs 20 0x974065bab540b084613240514031b083617321739073807361727632437180715071327097407310)) = box27658_1_gram30_run0 := by decide +kernel

private theorem box27658_1_gram30_run : box27658_1_gram24_right.bind (run row27658Orientation.signs 20 0x974065bab540b084613240514031b083617321739073807361727632437180715071327097407310) = box27658_1_gram30_run0 :=
  box27658_1_gram30_run0_eq

private def box27658_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram30_run0 0 0 1 7 (-123231589389305) false).map Grid.toRows)
private def box27658_1_gram30_left : Option (Grid 12) := box27658_1_gram30_leftRows.map Grid.ofRows
private theorem box27658_1_gram30_left_eq : splitChild? row27658Orientation.signs box27658_1_gram30_run0 0 0 1 7 (-123231589389305) false = box27658_1_gram30_left := by decide +kernel

private def box27658_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram30_run0 0 0 1 7 (-123231589389305) true).map Grid.toRows)
private def box27658_1_gram30_right : Option (Grid 12) := box27658_1_gram30_rightRows.map Grid.ofRows
private theorem box27658_1_gram30_right_eq : splitChild? row27658Orientation.signs box27658_1_gram30_run0 0 0 1 7 (-123231589389305) true = box27658_1_gram30_right := by decide +kernel

private def box27658_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram30_left.bind (run row27658Orientation.signs 26 0xa263a253a352a2615341a3b9a3976397a9b6b6a5a165b584b3846573527361732173763261328571547143715341437032707310))).map Grid.toRows)
private def box27658_1_gram31_run0 : Option (Grid 12) := box27658_1_gram31_run0Rows.map Grid.ofRows
private theorem box27658_1_gram31_run0_eq : (box27658_1_gram30_left.bind (run row27658Orientation.signs 26 0xa263a253a352a2615341a3b9a3976397a9b6b6a5a165b584b3846573527361732173763261328571547143715341437032707310)) = box27658_1_gram31_run0 := by decide +kernel

private theorem box27658_1_gram31_run : box27658_1_gram30_left.bind (run row27658Orientation.signs 26 0xa263a253a352a2615341a3b9a3976397a9b6b6a5a165b584b3846573527361732173763261328571547143715341437032707310) = box27658_1_gram31_run0 :=
  box27658_1_gram31_run0_eq

def box27658_1_gram31 : Tree 12 := .close 26 0xa263a253a352a2615341a3b9a3976397a9b6b6a5a165b584b3846573527361732173763261328571547143715341437032707310
private theorem box27658_1_gram31_checked : box27658_1_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram31_run (by decide +kernel)

private def box27658_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram30_right.bind (run row27658Orientation.signs 32 0x43a9a4b8a975a875a475a36565a3a973a763a753a35276326532a3b96397a9b6a296b6a56532a35192709740b540954065baa9b6b6a5a165b584b084657352734051854153415041403165bab584b3848571547143715071))).map Grid.toRows)
private def box27658_1_gram32_run0 : Option (Grid 12) := box27658_1_gram32_run0Rows.map Grid.ofRows
private theorem box27658_1_gram32_run0_eq : (box27658_1_gram30_right.bind (run row27658Orientation.signs 32 0x43a9a4b8a975a875a475a36565a3a973a763a753a35276326532a3b96397a9b6a296b6a56532a35192709740b540954065baa9b6b6a5a165b584b084657352734051854153415041403165bab584b3848571547143715071)) = box27658_1_gram32_run0 := by decide +kernel

private def box27658_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram32_run0.bind (run row27658Orientation.signs 12 0x43a9a4b8a975a875a475a36565a3a973a763a753a3527632))).map Grid.toRows)
private def box27658_1_gram32_run32 : Option (Grid 12) := box27658_1_gram32_run32Rows.map Grid.ofRows
private theorem box27658_1_gram32_run32_eq : (box27658_1_gram32_run0.bind (run row27658Orientation.signs 12 0x43a9a4b8a975a875a475a36565a3a973a763a753a3527632)) = box27658_1_gram32_run32 := by decide +kernel

private theorem box27658_1_gram32_run : box27658_1_gram30_right.bind (run row27658Orientation.signs 44 0x43a9a4b8a975a875a475a36565a3a973a763a753a35276326532a3b96397a9b6a296b6a56532a35192709740b540954065baa9b6b6a5a165b584b084657352734051854153415041403165bab584b3848571547143715071) = box27658_1_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x43a9a4b8a975a875a475a36565a3a973a763a753a35276326532a3b96397a9b6a296b6a56532a35192709740b540954065baa9b6b6a5a165b584b084657352734051854153415041403165bab584b3848571547143715071 box27658_1_gram32_run0_eq (box27658_1_gram32_run32_eq)

def box27658_1_gram32 : Tree 12 := .close 44 0x43a9a4b8a975a875a475a36565a3a973a763a753a35276326532a3b96397a9b6a296b6a56532a35192709740b540954065baa9b6b6a5a165b584b084657352734051854153415041403165bab584b3848571547143715071
private theorem box27658_1_gram32_checked : box27658_1_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram32_run (by decide +kernel)

def box27658_1_gram30 : Tree 12 := .split 20 0x974065bab540b084613240514031b083617321739073807361727632437180715071327097407310 1 7 (-123231589389305) box27658_1_gram31 box27658_1_gram32
private theorem box27658_1_gram30_checked : box27658_1_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram30_run box27658_1_gram30_left_eq box27658_1_gram30_right_eq box27658_1_gram31_checked box27658_1_gram32_checked

def box27658_1_gram24 : Tree 12 := .split 9 0xb38443508541504150212130547143718071 0 7 (74007615705495) box27658_1_gram25 box27658_1_gram30
private theorem box27658_1_gram24_checked : box27658_1_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram24_run box27658_1_gram24_left_eq box27658_1_gram24_right_eq box27658_1_gram25_checked box27658_1_gram30_checked

private def box27658_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram23_right.bind (run row27658Orientation.signs 5 0x76929270974091745471))).map Grid.toRows)
private def box27658_1_gram33_run0 : Option (Grid 12) := box27658_1_gram33_run0Rows.map Grid.ofRows
private theorem box27658_1_gram33_run0_eq : (box27658_1_gram23_right.bind (run row27658Orientation.signs 5 0x76929270974091745471)) = box27658_1_gram33_run0 := by decide +kernel

private theorem box27658_1_gram33_run : box27658_1_gram23_right.bind (run row27658Orientation.signs 5 0x76929270974091745471) = box27658_1_gram33_run0 :=
  box27658_1_gram33_run0_eq

private def box27658_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram33_run0 0 0 0 7 (74007615705495) false).map Grid.toRows)
private def box27658_1_gram33_left : Option (Grid 12) := box27658_1_gram33_leftRows.map Grid.ofRows
private theorem box27658_1_gram33_left_eq : splitChild? row27658Orientation.signs box27658_1_gram33_run0 0 0 0 7 (74007615705495) false = box27658_1_gram33_left := by decide +kernel

private def box27658_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram33_run0 0 0 0 7 (74007615705495) true).map Grid.toRows)
private def box27658_1_gram33_right : Option (Grid 12) := box27658_1_gram33_rightRows.map Grid.ofRows
private theorem box27658_1_gram33_right_eq : splitChild? row27658Orientation.signs box27658_1_gram33_run0 0 0 0 7 (74007615705495) true = box27658_1_gram33_right := by decide +kernel

private def box27658_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram33_left.bind (run row27658Orientation.signs 32 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740b54061203210b0a5b08481936073a0527632527150715021b2909870847092708270917021709740b5402130b0845074b0838073769240719270327097407310))).map Grid.toRows)
private def box27658_1_gram34_run0 : Option (Grid 12) := box27658_1_gram34_run0Rows.map Grid.ofRows
private theorem box27658_1_gram34_run0_eq : (box27658_1_gram33_left.bind (run row27658Orientation.signs 32 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740b54061203210b0a5b08481936073a0527632527150715021b2909870847092708270917021709740b5402130b0845074b0838073769240719270327097407310)) = box27658_1_gram34_run0 := by decide +kernel

private def box27658_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram34_run0.bind (run row27658Orientation.signs 24 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740))).map Grid.toRows)
private def box27658_1_gram34_run32 : Option (Grid 12) := box27658_1_gram34_run32Rows.map Grid.ofRows
private theorem box27658_1_gram34_run32_eq : (box27658_1_gram34_run0.bind (run row27658Orientation.signs 24 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740)) = box27658_1_gram34_run32 := by decide +kernel

private theorem box27658_1_gram34_run : box27658_1_gram33_left.bind (run row27658Orientation.signs 56 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740b54061203210b0a5b08481936073a0527632527150715021b2909870847092708270917021709740b5402130b0845074b0838073769240719270327097407310) = box27658_1_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740b54061203210b0a5b08481936073a0527632527150715021b2909870847092708270917021709740b5402130b0845074b0838073769240719270327097407310 box27658_1_gram34_run0_eq (box27658_1_gram34_run32_eq)

def box27658_1_gram34 : Tree 12 := .close 56 0x965395626352954065bab6a5b62192709740b54065bab296b0a5b284b18465326132b281425140515321b690b170b740b54061203210b0a5b08481936073a0527632527150715021b2909870847092708270917021709740b5402130b0845074b0838073769240719270327097407310
private theorem box27658_1_gram34_checked : box27658_1_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram34_run (by decide +kernel)

private def box27658_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram33_right.bind (run row27658Orientation.signs 10 0x21306120b3845074607376324071437032707310))).map Grid.toRows)
private def box27658_1_gram35_run0 : Option (Grid 12) := box27658_1_gram35_run0Rows.map Grid.ofRows
private theorem box27658_1_gram35_run0_eq : (box27658_1_gram33_right.bind (run row27658Orientation.signs 10 0x21306120b3845074607376324071437032707310)) = box27658_1_gram35_run0 := by decide +kernel

private theorem box27658_1_gram35_run : box27658_1_gram33_right.bind (run row27658Orientation.signs 10 0x21306120b3845074607376324071437032707310) = box27658_1_gram35_run0 :=
  box27658_1_gram35_run0_eq

private def box27658_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram35_run0 0 0 1 7 (-110503864868559) false).map Grid.toRows)
private def box27658_1_gram35_left : Option (Grid 12) := box27658_1_gram35_leftRows.map Grid.ofRows
private theorem box27658_1_gram35_left_eq : splitChild? row27658Orientation.signs box27658_1_gram35_run0 0 0 1 7 (-110503864868559) false = box27658_1_gram35_left := by decide +kernel

private def box27658_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram35_run0 0 0 1 7 (-110503864868559) true).map Grid.toRows)
private def box27658_1_gram35_right : Option (Grid 12) := box27658_1_gram35_rightRows.map Grid.ofRows
private theorem box27658_1_gram35_right_eq : splitChild? row27658Orientation.signs box27658_1_gram35_run0 0 0 1 7 (-110503864868559) true = box27658_1_gram35_right := by decide +kernel

private def box27658_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram35_left.bind (run row27658Orientation.signs 32 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a052653282715271927021709540217490534270b0849174425140519740954065bab58450714051854153415041b540b384b084b08380737632857184715471437180715071407132707310))).map Grid.toRows)
private def box27658_1_gram36_run0 : Option (Grid 12) := box27658_1_gram36_run0Rows.map Grid.ofRows
private theorem box27658_1_gram36_run0_eq : (box27658_1_gram35_left.bind (run row27658Orientation.signs 32 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a052653282715271927021709540217490534270b0849174425140519740954065bab58450714051854153415041b540b384b084b08380737632857184715471437180715071407132707310)) = box27658_1_gram36_run0 := by decide +kernel

private def box27658_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram36_run0.bind (run row27658Orientation.signs 32 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a05265328271527192702170))).map Grid.toRows)
private def box27658_1_gram36_run32 : Option (Grid 12) := box27658_1_gram36_run32Rows.map Grid.ofRows
private theorem box27658_1_gram36_run32_eq : (box27658_1_gram36_run0.bind (run row27658Orientation.signs 32 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a05265328271527192702170)) = box27658_1_gram36_run32 := by decide +kernel

private def box27658_1_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram36_run32.bind (run row27658Orientation.signs 5 0xa175a763a1b2b1a2b2a1))).map Grid.toRows)
private def box27658_1_gram36_run64 : Option (Grid 12) := box27658_1_gram36_run64Rows.map Grid.ofRows
private theorem box27658_1_gram36_run64_eq : (box27658_1_gram36_run32.bind (run row27658Orientation.signs 5 0xa175a763a1b2b1a2b2a1)) = box27658_1_gram36_run64 := by decide +kernel

private theorem box27658_1_gram36_run : box27658_1_gram35_left.bind (run row27658Orientation.signs 69 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a052653282715271927021709540217490534270b0849174425140519740954065bab58450714051854153415041b540b384b084b08380737632857184715471437180715071407132707310) = box27658_1_gram36_run64 :=
  run_from_eq row27658Orientation.signs 32 37 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a052653282715271927021709540217490534270b0849174425140519740954065bab58450714051854153415041b540b384b084b08380737632857184715471437180715071407132707310 box27658_1_gram36_run0_eq (run_from_eq row27658Orientation.signs 32 5 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a05265328271527192702170 box27658_1_gram36_run32_eq (box27658_1_gram36_run64_eq))

def box27658_1_gram36 : Tree 12 := .close 69 0xa175a763a1b2b1a2b2a1b281a3b9a296b2a5a365b593b352a352b152a351b290a950b2a5a152a052a2969270a95097409540a9b6b6a5b184b19390539152a052653282715271927021709540217490534270b0849174425140519740954065bab58450714051854153415041b540b384b084b08380737632857184715471437180715071407132707310
private theorem box27658_1_gram36_checked : box27658_1_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram36_run (by decide +kernel)

private def box27658_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram35_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5b284b08492536532b281425140515341b690b2904350b150b5409540b084b0836573807360738072a05276326132847154718271527150714071327021707310))).map Grid.toRows)
private def box27658_1_gram37_run0 : Option (Grid 12) := box27658_1_gram37_run0Rows.map Grid.ofRows
private theorem box27658_1_gram37_run0_eq : (box27658_1_gram35_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5b284b08492536532b281425140515341b690b2904350b150b5409540b084b0836573807360738072a05276326132847154718271527150714071327021707310)) = box27658_1_gram37_run0 := by decide +kernel

private def box27658_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram37_run0.bind (run row27658Orientation.signs 15 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5))).map Grid.toRows)
private def box27658_1_gram37_run32 : Option (Grid 12) := box27658_1_gram37_run32Rows.map Grid.ofRows
private theorem box27658_1_gram37_run32_eq : (box27658_1_gram37_run0.bind (run row27658Orientation.signs 15 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5)) = box27658_1_gram37_run32 := by decide +kernel

private theorem box27658_1_gram37_run : box27658_1_gram35_right.bind (run row27658Orientation.signs 47 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5b284b08492536532b281425140515341b690b2904350b150b5409540b084b0836573807360738072a05276326132847154718271527150714071327021707310) = box27658_1_gram37_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5b284b08492536532b281425140515341b690b2904350b150b5409540b084b0836573807360738072a05276326132847154718271527150714071327021707310 box27658_1_gram37_run0_eq (box27658_1_gram37_run32_eq)

def box27658_1_gram37 : Tree 12 := .close 47 0x21b6b176b6a5b184b1526152653253414370b740b54065bab296b6a5b0a5b284b08492536532b281425140515341b690b2904350b150b5409540b084b0836573807360738072a05276326132847154718271527150714071327021707310
private theorem box27658_1_gram37_checked : box27658_1_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram37_run (by decide +kernel)

def box27658_1_gram35 : Tree 12 := .split 10 0x21306120b3845074607376324071437032707310 1 7 (-110503864868559) box27658_1_gram36 box27658_1_gram37
private theorem box27658_1_gram35_checked : box27658_1_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram35_run box27658_1_gram35_left_eq box27658_1_gram35_right_eq box27658_1_gram36_checked box27658_1_gram37_checked

def box27658_1_gram33 : Tree 12 := .split 5 0x76929270974091745471 0 7 (74007615705495) box27658_1_gram34 box27658_1_gram35
private theorem box27658_1_gram33_checked : box27658_1_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram33_run box27658_1_gram33_left_eq box27658_1_gram33_right_eq box27658_1_gram34_checked box27658_1_gram35_checked

def box27658_1_gram23 : Tree 12 := .split 0 0x0 1 7 (-116867727128932) box27658_1_gram24 box27658_1_gram33
private theorem box27658_1_gram23_checked : box27658_1_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram23_run box27658_1_gram23_left_eq box27658_1_gram23_right_eq box27658_1_gram24_checked box27658_1_gram33_checked

private def box27658_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram22_right.bind (run row27658Orientation.signs 8 0xb084b083b38443508071507132707310))).map Grid.toRows)
private def box27658_1_gram38_run0 : Option (Grid 12) := box27658_1_gram38_run0Rows.map Grid.ofRows
private theorem box27658_1_gram38_run0_eq : (box27658_1_gram22_right.bind (run row27658Orientation.signs 8 0xb084b083b38443508071507132707310)) = box27658_1_gram38_run0 := by decide +kernel

private theorem box27658_1_gram38_run : box27658_1_gram22_right.bind (run row27658Orientation.signs 8 0xb084b083b38443508071507132707310) = box27658_1_gram38_run0 :=
  box27658_1_gram38_run0_eq

private def box27658_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram38_run0 0 0 1 7 (-116867727128932) false).map Grid.toRows)
private def box27658_1_gram38_left : Option (Grid 12) := box27658_1_gram38_leftRows.map Grid.ofRows
private theorem box27658_1_gram38_left_eq : splitChild? row27658Orientation.signs box27658_1_gram38_run0 0 0 1 7 (-116867727128932) false = box27658_1_gram38_left := by decide +kernel

private def box27658_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram38_run0 0 0 1 7 (-116867727128932) true).map Grid.toRows)
private def box27658_1_gram38_right : Option (Grid 12) := box27658_1_gram38_rightRows.map Grid.ofRows
private theorem box27658_1_gram38_right_eq : splitChild? row27658Orientation.signs box27658_1_gram38_run0 0 0 1 7 (-116867727128932) true = box27658_1_gram38_right := by decide +kernel

private def box27658_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram38_left.bind (run row27658Orientation.signs 32 0x65a36573a3527632a261a35153414310a3b9a9b6b6a5a165b38465735273613243714051534140313270b5407310b0846173217376325471437180715071703132707310))).map Grid.toRows)
private def box27658_1_gram39_run0 : Option (Grid 12) := box27658_1_gram39_run0Rows.map Grid.ofRows
private theorem box27658_1_gram39_run0_eq : (box27658_1_gram38_left.bind (run row27658Orientation.signs 32 0x65a36573a3527632a261a35153414310a3b9a9b6b6a5a165b38465735273613243714051534140313270b5407310b0846173217376325471437180715071703132707310)) = box27658_1_gram39_run0 := by decide +kernel

private def box27658_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram39_run0.bind (run row27658Orientation.signs 2 0x65a36573))).map Grid.toRows)
private def box27658_1_gram39_run32 : Option (Grid 12) := box27658_1_gram39_run32Rows.map Grid.ofRows
private theorem box27658_1_gram39_run32_eq : (box27658_1_gram39_run0.bind (run row27658Orientation.signs 2 0x65a36573)) = box27658_1_gram39_run32 := by decide +kernel

private theorem box27658_1_gram39_run : box27658_1_gram38_left.bind (run row27658Orientation.signs 34 0x65a36573a3527632a261a35153414310a3b9a9b6b6a5a165b38465735273613243714051534140313270b5407310b0846173217376325471437180715071703132707310) = box27658_1_gram39_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x65a36573a3527632a261a35153414310a3b9a9b6b6a5a165b38465735273613243714051534140313270b5407310b0846173217376325471437180715071703132707310 box27658_1_gram39_run0_eq (box27658_1_gram39_run32_eq)

def box27658_1_gram39 : Tree 12 := .close 34 0x65a36573a3527632a261a35153414310a3b9a9b6b6a5a165b38465735273613243714051534140313270b5407310b0846173217376325471437180715071703132707310
private theorem box27658_1_gram39_checked : box27658_1_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram39_run (by decide +kernel)

private def box27658_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram38_right.bind (run row27658Orientation.signs 9 0x65bab584425385415341b540857154714371))).map Grid.toRows)
private def box27658_1_gram40_run0 : Option (Grid 12) := box27658_1_gram40_run0Rows.map Grid.ofRows
private theorem box27658_1_gram40_run0_eq : (box27658_1_gram38_right.bind (run row27658Orientation.signs 9 0x65bab584425385415341b540857154714371)) = box27658_1_gram40_run0 := by decide +kernel

private theorem box27658_1_gram40_run : box27658_1_gram38_right.bind (run row27658Orientation.signs 9 0x65bab584425385415341b540857154714371) = box27658_1_gram40_run0 :=
  box27658_1_gram40_run0_eq

private def box27658_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram40_run0 0 0 0 7 (97738368295837) false).map Grid.toRows)
private def box27658_1_gram40_left : Option (Grid 12) := box27658_1_gram40_leftRows.map Grid.ofRows
private theorem box27658_1_gram40_left_eq : splitChild? row27658Orientation.signs box27658_1_gram40_run0 0 0 0 7 (97738368295837) false = box27658_1_gram40_left := by decide +kernel

private def box27658_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram40_run0 0 0 0 7 (97738368295837) true).map Grid.toRows)
private def box27658_1_gram40_right : Option (Grid 12) := box27658_1_gram40_rightRows.map Grid.ofRows
private theorem box27658_1_gram40_right_eq : splitChild? row27658Orientation.signs box27658_1_gram40_run0 0 0 0 7 (97738368295837) true = box27658_1_gram40_right := by decide +kernel

private def box27658_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram40_left.bind (run row27658Orientation.signs 9 0x403161732173507361727632437132707310))).map Grid.toRows)
private def box27658_1_gram41_run0 : Option (Grid 12) := box27658_1_gram41_run0Rows.map Grid.ofRows
private theorem box27658_1_gram41_run0_eq : (box27658_1_gram40_left.bind (run row27658Orientation.signs 9 0x403161732173507361727632437132707310)) = box27658_1_gram41_run0 := by decide +kernel

private theorem box27658_1_gram41_run : box27658_1_gram40_left.bind (run row27658Orientation.signs 9 0x403161732173507361727632437132707310) = box27658_1_gram41_run0 :=
  box27658_1_gram41_run0_eq

private def box27658_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram41_run0 0 0 1 7 (-110503864868559) false).map Grid.toRows)
private def box27658_1_gram41_left : Option (Grid 12) := box27658_1_gram41_leftRows.map Grid.ofRows
private theorem box27658_1_gram41_left_eq : splitChild? row27658Orientation.signs box27658_1_gram41_run0 0 0 1 7 (-110503864868559) false = box27658_1_gram41_left := by decide +kernel

private def box27658_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_1_gram41_run0 0 0 1 7 (-110503864868559) true).map Grid.toRows)
private def box27658_1_gram41_right : Option (Grid 12) := box27658_1_gram41_rightRows.map Grid.ofRows
private theorem box27658_1_gram41_right_eq : splitChild? row27658Orientation.signs box27658_1_gram41_run0 0 0 1 7 (-110503864868559) true = box27658_1_gram41_right := by decide +kernel

private def box27658_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram41_left.bind (run row27658Orientation.signs 32 0x65a3a352a321a3b9a9b6a296b6a5a1652174b593657392536132a35153414270954065baa9b6b6a5a165b584b3846573527361732173763261328571847154714371507153414031437032707310))).map Grid.toRows)
private def box27658_1_gram42_run0 : Option (Grid 12) := box27658_1_gram42_run0Rows.map Grid.ofRows
private theorem box27658_1_gram42_run0_eq : (box27658_1_gram41_left.bind (run row27658Orientation.signs 32 0x65a3a352a321a3b9a9b6a296b6a5a1652174b593657392536132a35153414270954065baa9b6b6a5a165b584b3846573527361732173763261328571847154714371507153414031437032707310)) = box27658_1_gram42_run0 := by decide +kernel

private def box27658_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram42_run0.bind (run row27658Orientation.signs 7 0x65a3a352a321a3b9a9b6a296b6a5))).map Grid.toRows)
private def box27658_1_gram42_run32 : Option (Grid 12) := box27658_1_gram42_run32Rows.map Grid.ofRows
private theorem box27658_1_gram42_run32_eq : (box27658_1_gram42_run0.bind (run row27658Orientation.signs 7 0x65a3a352a321a3b9a9b6a296b6a5)) = box27658_1_gram42_run32 := by decide +kernel

private theorem box27658_1_gram42_run : box27658_1_gram41_left.bind (run row27658Orientation.signs 39 0x65a3a352a321a3b9a9b6a296b6a5a1652174b593657392536132a35153414270954065baa9b6b6a5a165b584b3846573527361732173763261328571847154714371507153414031437032707310) = box27658_1_gram42_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x65a3a352a321a3b9a9b6a296b6a5a1652174b593657392536132a35153414270954065baa9b6b6a5a165b584b3846573527361732173763261328571847154714371507153414031437032707310 box27658_1_gram42_run0_eq (box27658_1_gram42_run32_eq)

def box27658_1_gram42 : Tree 12 := .close 39 0x65a3a352a321a3b9a9b6a296b6a5a1652174b593657392536132a35153414270954065baa9b6b6a5a165b584b3846573527361732173763261328571847154714371507153414031437032707310
private theorem box27658_1_gram42_checked : box27658_1_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box27658_1_gram42_run (by decide +kernel)

private def box27658_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram41_right.bind (run row27658Orientation.signs 32 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5b593b352a296b2a5a9b6a296b6a5a351b2909270974065baa9b6b6a5b5939053954065bab593905365329540527390535341504140319540b384547143715071))).map Grid.toRows)
private def box27658_1_gram43_run0 : Option (Grid 12) := box27658_1_gram43_run0Rows.map Grid.ofRows
private theorem box27658_1_gram43_run0_eq : (box27658_1_gram41_right.bind (run row27658Orientation.signs 32 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5b593b352a296b2a5a9b6a296b6a5a351b2909270974065baa9b6b6a5b5939053954065bab593905365329540527390535341504140319540b384547143715071)) = box27658_1_gram43_run0 := by decide +kernel

private def box27658_1_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram43_run0.bind (run row27658Orientation.signs 9 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5))).map Grid.toRows)
private def box27658_1_gram43_run32 : Option (Grid 12) := box27658_1_gram43_run32Rows.map Grid.ofRows
private theorem box27658_1_gram43_run32_eq : (box27658_1_gram43_run0.bind (run row27658Orientation.signs 9 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5)) = box27658_1_gram43_run32 := by decide +kernel

private theorem box27658_1_gram43_run : box27658_1_gram41_right.bind (run row27658Orientation.signs 41 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5b593b352a296b2a5a9b6a296b6a5a351b2909270974065baa9b6b6a5b5939053954065bab593905365329540527390535341504140319540b384547143715071) = box27658_1_gram43_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5b593b352a296b2a5a9b6a296b6a5a351b2909270974065baa9b6b6a5b5939053954065bab593905365329540527390535341504140319540b384547143715071 box27658_1_gram43_run0_eq (box27658_1_gram43_run32_eq)

def box27658_1_gram43 : Tree 12 := .close 41 0x52a6a253a3b9a9b6b6a5b593b35265bab2a5b593b352a296b2a5a9b6a296b6a5a351b2909270974065baa9b6b6a5b5939053954065bab593905365329540527390535341504140319540b384547143715071
private theorem box27658_1_gram43_checked : box27658_1_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram43_run (by decide +kernel)

def box27658_1_gram41 : Tree 12 := .split 9 0x403161732173507361727632437132707310 1 7 (-110503864868559) box27658_1_gram42 box27658_1_gram43
private theorem box27658_1_gram41_checked : box27658_1_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27658_1_gram41_run box27658_1_gram41_left_eq box27658_1_gram41_right_eq box27658_1_gram42_checked box27658_1_gram43_checked

private def box27658_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_1_gram40_right.bind (run row27658Orientation.signs 30 0xa263a253a352a3b9a9b6a296b376b6a592536532a3515341b5409540a9b6b6a5a165b084657352736173763243718071507153414031437032707310))).map Grid.toRows)
private def box27658_1_gram44_run0 : Option (Grid 12) := box27658_1_gram44_run0Rows.map Grid.ofRows
private theorem box27658_1_gram44_run0_eq : (box27658_1_gram40_right.bind (run row27658Orientation.signs 30 0xa263a253a352a3b9a9b6a296b376b6a592536532a3515341b5409540a9b6b6a5a165b084657352736173763243718071507153414031437032707310)) = box27658_1_gram44_run0 := by decide +kernel

private theorem box27658_1_gram44_run : box27658_1_gram40_right.bind (run row27658Orientation.signs 30 0xa263a253a352a3b9a9b6a296b376b6a592536532a3515341b5409540a9b6b6a5a165b084657352736173763243718071507153414031437032707310) = box27658_1_gram44_run0 :=
  box27658_1_gram44_run0_eq

def box27658_1_gram44 : Tree 12 := .close 30 0xa263a253a352a3b9a9b6a296b376b6a592536532a3515341b5409540a9b6b6a5a165b084657352736173763243718071507153414031437032707310
private theorem box27658_1_gram44_checked : box27658_1_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27658_1_gram44_run (by decide +kernel)

def box27658_1_gram40 : Tree 12 := .split 9 0x65bab584425385415341b540857154714371 0 7 (97738368295837) box27658_1_gram41 box27658_1_gram44
private theorem box27658_1_gram40_checked : box27658_1_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram40_run box27658_1_gram40_left_eq box27658_1_gram40_right_eq box27658_1_gram41_checked box27658_1_gram44_checked

def box27658_1_gram38 : Tree 12 := .split 8 0xb084b083b38443508071507132707310 1 7 (-116867727128932) box27658_1_gram39 box27658_1_gram40
private theorem box27658_1_gram38_checked : box27658_1_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram38_run box27658_1_gram38_left_eq box27658_1_gram38_right_eq box27658_1_gram39_checked box27658_1_gram40_checked

def box27658_1_gram22 : Tree 12 := .split 2 0x85415471 0 7 (85872992000666) box27658_1_gram23 box27658_1_gram38
private theorem box27658_1_gram22_checked : box27658_1_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram22_run box27658_1_gram22_left_eq box27658_1_gram22_right_eq box27658_1_gram23_checked box27658_1_gram38_checked

def box27658_1_gram16 : Tree 12 := .split 2 0x80717130 1 7 (-129595451649678) box27658_1_gram17 box27658_1_gram22
theorem box27658_1_gram16_checked : box27658_1_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_1_gram16_run box27658_1_gram16_left_eq box27658_1_gram16_right_eq box27658_1_gram17_checked box27658_1_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
