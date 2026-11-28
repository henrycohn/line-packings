module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram6_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_9_gram7_run0 : Option (Grid 12) := box11439_9_gram7_run0Rows.map Grid.ofRows
private theorem box11439_9_gram7_run0_eq : (box11439_9_gram6_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_9_gram7_run0 := by decide +kernel

private theorem box11439_9_gram7_run : box11439_9_gram6_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_9_gram7_run0 :=
  box11439_9_gram7_run0_eq

private def box11439_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram7_run0 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box11439_9_gram7_left : Option (Grid 12) := box11439_9_gram7_leftRows.map Grid.ofRows
private theorem box11439_9_gram7_left_eq : splitChild? row11439Orientation.signs box11439_9_gram7_run0 0 0 3 10 (-161441033371360) false = box11439_9_gram7_left := by decide +kernel

private def box11439_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram7_run0 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box11439_9_gram7_right : Option (Grid 12) := box11439_9_gram7_rightRows.map Grid.ofRows
private theorem box11439_9_gram7_right_eq : splitChild? row11439Orientation.signs box11439_9_gram7_run0 0 0 3 10 (-161441033371360) true = box11439_9_gram7_right := by decide +kernel

private def box11439_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram7_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_9_gram8_run0 : Option (Grid 12) := box11439_9_gram8_run0Rows.map Grid.ofRows
private theorem box11439_9_gram8_run0_eq : (box11439_9_gram7_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_9_gram8_run0 := by decide +kernel

private theorem box11439_9_gram8_run : box11439_9_gram7_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_9_gram8_run0 :=
  box11439_9_gram8_run0_eq

private def box11439_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram8_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram8_left : Option (Grid 12) := box11439_9_gram8_leftRows.map Grid.ofRows
private theorem box11439_9_gram8_left_eq : splitChild? row11439Orientation.signs box11439_9_gram8_run0 0 0 0 5 (68367291040059) false = box11439_9_gram8_left := by decide +kernel

private def box11439_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram8_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram8_right : Option (Grid 12) := box11439_9_gram8_rightRows.map Grid.ofRows
private theorem box11439_9_gram8_right_eq : splitChild? row11439Orientation.signs box11439_9_gram8_run0 0 0 0 5 (68367291040059) true = box11439_9_gram8_right := by decide +kernel

private def box11439_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram8_left.bind (run row11439Orientation.signs 22 0xa271213051203210a783a1528732a27182318150213051203210a18381502130512032108230213032102150))).map Grid.toRows)
private def box11439_9_gram9_run0 : Option (Grid 12) := box11439_9_gram9_run0Rows.map Grid.ofRows
private theorem box11439_9_gram9_run0_eq : (box11439_9_gram8_left.bind (run row11439Orientation.signs 22 0xa271213051203210a783a1528732a27182318150213051203210a18381502130512032108230213032102150)) = box11439_9_gram9_run0 := by decide +kernel

private theorem box11439_9_gram9_run : box11439_9_gram8_left.bind (run row11439Orientation.signs 22 0xa271213051203210a783a1528732a27182318150213051203210a18381502130512032108230213032102150) = box11439_9_gram9_run0 :=
  box11439_9_gram9_run0_eq

private def box11439_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram9_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram9_left : Option (Grid 12) := box11439_9_gram9_leftRows.map Grid.ofRows
private theorem box11439_9_gram9_left_eq : splitChild? row11439Orientation.signs box11439_9_gram9_run0 0 0 3 5 (-92379220116637) false = box11439_9_gram9_left := by decide +kernel

private def box11439_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram9_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram9_right : Option (Grid 12) := box11439_9_gram9_rightRows.map Grid.ofRows
private theorem box11439_9_gram9_right_eq : splitChild? row11439Orientation.signs box11439_9_gram9_run0 0 0 3 5 (-92379220116637) true = box11439_9_gram9_right := by decide +kernel

private def box11439_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram9_left.bind (run row11439Orientation.signs 32 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183a083807350738753705385327032a0718231215071302130321072a5a78351837083a0738753a15287327032a27182318150215072a585a351837083a7538753))).map Grid.toRows)
private def box11439_9_gram10_run0 : Option (Grid 12) := box11439_9_gram10_run0Rows.map Grid.ofRows
private theorem box11439_9_gram10_run0_eq : (box11439_9_gram9_left.bind (run row11439Orientation.signs 32 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183a083807350738753705385327032a0718231215071302130321072a5a78351837083a0738753a15287327032a27182318150215072a585a351837083a7538753)) = box11439_9_gram10_run0 := by decide +kernel

private def box11439_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram10_run0.bind (run row11439Orientation.signs 32 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183))).map Grid.toRows)
private def box11439_9_gram10_run32 : Option (Grid 12) := box11439_9_gram10_run32Rows.map Grid.ofRows
private theorem box11439_9_gram10_run32_eq : (box11439_9_gram10_run0.bind (run row11439Orientation.signs 32 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183)) = box11439_9_gram10_run32 := by decide +kernel

private def box11439_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram10_run32.bind (run row11439Orientation.signs 1 0xa875))).map Grid.toRows)
private def box11439_9_gram10_run64 : Option (Grid 12) := box11439_9_gram10_run64Rows.map Grid.ofRows
private theorem box11439_9_gram10_run64_eq : (box11439_9_gram10_run32.bind (run row11439Orientation.signs 1 0xa875)) = box11439_9_gram10_run64 := by decide +kernel

private theorem box11439_9_gram10_run : box11439_9_gram9_left.bind (run row11439Orientation.signs 65 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183a083807350738753705385327032a0718231215071302130321072a5a78351837083a0738753a15287327032a27182318150215072a585a351837083a7538753) = box11439_9_gram10_run64 :=
  run_from_eq row11439Orientation.signs 32 33 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183a083807350738753705385327032a0718231215071302130321072a5a78351837083a0738753a15287327032a27182318150215072a585a351837083a7538753 box11439_9_gram10_run0_eq (run_from_eq row11439Orientation.signs 32 1 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183 box11439_9_gram10_run32_eq (box11439_9_gram10_run64_eq))

def box11439_9_gram10 : Tree 12 := .close 65 0xa875a78385738753a751872185a0713021305120321053a82187a08787a582a572a5a78387538732853281327032a751823185a02150713021305120321082a55183a083807350738753705385327032a0718231215071302130321072a5a78351837083a0738753a15287327032a27182318150215072a585a351837083a7538753
private theorem box11439_9_gram10_checked : box11439_9_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram10_run (by decide +kernel)

private def box11439_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram9_right.bind (run row11439Orientation.signs 12 0x82a585a38532823121505130213053203210503121505130))).map Grid.toRows)
private def box11439_9_gram11_run0 : Option (Grid 12) := box11439_9_gram11_run0Rows.map Grid.ofRows
private theorem box11439_9_gram11_run0_eq : (box11439_9_gram9_right.bind (run row11439Orientation.signs 12 0x82a585a38532823121505130213053203210503121505130)) = box11439_9_gram11_run0 := by decide +kernel

private theorem box11439_9_gram11_run : box11439_9_gram9_right.bind (run row11439Orientation.signs 12 0x82a585a38532823121505130213053203210503121505130) = box11439_9_gram11_run0 :=
  box11439_9_gram11_run0_eq

def box11439_9_gram11 : Tree 12 := .close 12 0x82a585a38532823121505130213053203210503121505130
private theorem box11439_9_gram11_checked : box11439_9_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram11_run (by decide +kernel)

def box11439_9_gram9 : Tree 12 := .split 22 0xa271213051203210a783a1528732a27182318150213051203210a18381502130512032108230213032102150 3 5 (-92379220116637) box11439_9_gram10 box11439_9_gram11
private theorem box11439_9_gram9_checked : box11439_9_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram9_run box11439_9_gram9_left_eq box11439_9_gram9_right_eq box11439_9_gram10_checked box11439_9_gram11_checked

private def box11439_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram8_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_9_gram12_run0 : Option (Grid 12) := box11439_9_gram12_run0Rows.map Grid.ofRows
private theorem box11439_9_gram12_run0_eq : (box11439_9_gram8_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_9_gram12_run0 := by decide +kernel

private theorem box11439_9_gram12_run : box11439_9_gram8_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_9_gram12_run0 :=
  box11439_9_gram12_run0_eq

private def box11439_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram12_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram12_left : Option (Grid 12) := box11439_9_gram12_leftRows.map Grid.ofRows
private theorem box11439_9_gram12_left_eq : splitChild? row11439Orientation.signs box11439_9_gram12_run0 0 0 3 5 (-92379220116637) false = box11439_9_gram12_left := by decide +kernel

private def box11439_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram12_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram12_right : Option (Grid 12) := box11439_9_gram12_rightRows.map Grid.ofRows
private theorem box11439_9_gram12_right_eq : splitChild? row11439Orientation.signs box11439_9_gram12_run0 0 0 3 5 (-92379220116637) true = box11439_9_gram12_right := by decide +kernel

private def box11439_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram12_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_9_gram13_run0 : Option (Grid 12) := box11439_9_gram13_run0Rows.map Grid.ofRows
private theorem box11439_9_gram13_run0_eq : (box11439_9_gram12_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_9_gram13_run0 := by decide +kernel

private theorem box11439_9_gram13_run : box11439_9_gram12_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_9_gram13_run0 :=
  box11439_9_gram13_run0_eq

def box11439_9_gram13 : Tree 12 := .close 2 0x53a88530
private theorem box11439_9_gram13_checked : box11439_9_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram13_run (by decide +kernel)

private theorem box11439_9_gram14_run : box11439_9_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram12_right

private def box11439_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram12_right 0 0 3 10 (-184461637789601) false).map Grid.toRows)
private def box11439_9_gram14_left : Option (Grid 12) := box11439_9_gram14_leftRows.map Grid.ofRows
private theorem box11439_9_gram14_left_eq : splitChild? row11439Orientation.signs box11439_9_gram12_right 0 0 3 10 (-184461637789601) false = box11439_9_gram14_left := by decide +kernel

private def box11439_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram12_right 0 0 3 10 (-184461637789601) true).map Grid.toRows)
private def box11439_9_gram14_right : Option (Grid 12) := box11439_9_gram14_rightRows.map Grid.ofRows
private theorem box11439_9_gram14_right_eq : splitChild? row11439Orientation.signs box11439_9_gram12_right 0 0 3 10 (-184461637789601) true = box11439_9_gram14_right := by decide +kernel

private def box11439_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram14_left.bind (run row11439Orientation.signs 16 0x215021303210518361a3a1836072815021505183708387538053815063a585a3))).map Grid.toRows)
private def box11439_9_gram15_run0 : Option (Grid 12) := box11439_9_gram15_run0Rows.map Grid.ofRows
private theorem box11439_9_gram15_run0_eq : (box11439_9_gram14_left.bind (run row11439Orientation.signs 16 0x215021303210518361a3a1836072815021505183708387538053815063a585a3)) = box11439_9_gram15_run0 := by decide +kernel

private theorem box11439_9_gram15_run : box11439_9_gram14_left.bind (run row11439Orientation.signs 16 0x215021303210518361a3a1836072815021505183708387538053815063a585a3) = box11439_9_gram15_run0 :=
  box11439_9_gram15_run0_eq

private def box11439_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram15_run0 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11439_9_gram15_left : Option (Grid 12) := box11439_9_gram15_leftRows.map Grid.ofRows
private theorem box11439_9_gram15_left_eq : splitChild? row11439Orientation.signs box11439_9_gram15_run0 0 0 0 5 (90892233129131) false = box11439_9_gram15_left := by decide +kernel

private def box11439_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram15_run0 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11439_9_gram15_right : Option (Grid 12) := box11439_9_gram15_rightRows.map Grid.ofRows
private theorem box11439_9_gram15_right_eq : splitChild? row11439Orientation.signs box11439_9_gram15_run0 0 0 0 5 (90892233129131) true = box11439_9_gram15_right := by decide +kernel

private def box11439_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram15_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a48653643263a56452653263a16571a27143214250713021306120512032107032603263a140314321215021306120321051836032435081502150513021303210))).map Grid.toRows)
private def box11439_9_gram16_run0 : Option (Grid 12) := box11439_9_gram16_run0Rows.map Grid.ofRows
private theorem box11439_9_gram16_run0_eq : (box11439_9_gram15_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a48653643263a56452653263a16571a27143214250713021306120512032107032603263a140314321215021306120321051836032435081502150513021303210)) = box11439_9_gram16_run0 := by decide +kernel

private def box11439_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram16_run0.bind (run row11439Orientation.signs 18 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a4))).map Grid.toRows)
private def box11439_9_gram16_run32 : Option (Grid 12) := box11439_9_gram16_run32Rows.map Grid.ofRows
private theorem box11439_9_gram16_run32_eq : (box11439_9_gram16_run0.bind (run row11439Orientation.signs 18 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a4)) = box11439_9_gram16_run32 := by decide +kernel

private theorem box11439_9_gram16_run : box11439_9_gram15_left.bind (run row11439Orientation.signs 50 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a48653643263a56452653263a16571a27143214250713021306120512032107032603263a140314321215021306120321051836032435081502150513021303210) = box11439_9_gram16_run32 :=
  run_from_eq row11439Orientation.signs 32 18 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a48653643263a56452653263a16571a27143214250713021306120512032107032603263a140314321215021306120321051836032435081502150513021303210 box11439_9_gram16_run0_eq (box11439_9_gram16_run32_eq)

def box11439_9_gram16 : Tree 12 := .close 50 0x3182813282312130321082a62183865082a6865365826532603282312130321082a663a48653643263a56452653263a16571a27143214250713021306120512032107032603263a140314321215021306120321051836032435081502150513021303210
private theorem box11439_9_gram16_checked : box11439_9_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram16_run (by decide +kernel)

private def box11439_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_9_gram17_run0 : Option (Grid 12) := box11439_9_gram17_run0Rows.map Grid.ofRows
private theorem box11439_9_gram17_run0_eq : (box11439_9_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_9_gram17_run0 := by decide +kernel

private theorem box11439_9_gram17_run : box11439_9_gram15_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_9_gram17_run0 :=
  box11439_9_gram17_run0_eq

def box11439_9_gram17 : Tree 12 := .close 2 0xa3858530
private theorem box11439_9_gram17_checked : box11439_9_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram17_run (by decide +kernel)

def box11439_9_gram15 : Tree 12 := .split 16 0x215021303210518361a3a1836072815021505183708387538053815063a585a3 0 5 (90892233129131) box11439_9_gram16 box11439_9_gram17
private theorem box11439_9_gram15_checked : box11439_9_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram15_run box11439_9_gram15_left_eq box11439_9_gram15_right_eq box11439_9_gram16_checked box11439_9_gram17_checked

private def box11439_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram14_right.bind (run row11439Orientation.signs 22 0x213040a12150823032102154a18351835083a0736072a052a2718130a183708387538053815093a885a3a753))).map Grid.toRows)
private def box11439_9_gram18_run0 : Option (Grid 12) := box11439_9_gram18_run0Rows.map Grid.ofRows
private theorem box11439_9_gram18_run0_eq : (box11439_9_gram14_right.bind (run row11439Orientation.signs 22 0x213040a12150823032102154a18351835083a0736072a052a2718130a183708387538053815093a885a3a753)) = box11439_9_gram18_run0 := by decide +kernel

private theorem box11439_9_gram18_run : box11439_9_gram14_right.bind (run row11439Orientation.signs 22 0x213040a12150823032102154a18351835083a0736072a052a2718130a183708387538053815093a885a3a753) = box11439_9_gram18_run0 :=
  box11439_9_gram18_run0_eq

private def box11439_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram18_run0 0 0 0 5 (89740717528801) false).map Grid.toRows)
private def box11439_9_gram18_left : Option (Grid 12) := box11439_9_gram18_leftRows.map Grid.ofRows
private theorem box11439_9_gram18_left_eq : splitChild? row11439Orientation.signs box11439_9_gram18_run0 0 0 0 5 (89740717528801) false = box11439_9_gram18_left := by decide +kernel

private def box11439_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram18_run0 0 0 0 5 (89740717528801) true).map Grid.toRows)
private def box11439_9_gram18_right : Option (Grid 12) := box11439_9_gram18_rightRows.map Grid.ofRows
private theorem box11439_9_gram18_right_eq : splitChild? row11439Orientation.signs box11439_9_gram18_run0 0 0 0 5 (89740717528801) true = box11439_9_gram18_right := by decide +kernel

private def box11439_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram18_left.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1432140219280425021306420612051203210a47590547453a25365a2743240a1a2718231432140217130213032106172a0527032a27142503250215021303210))).map Grid.toRows)
private def box11439_9_gram19_run0 : Option (Grid 12) := box11439_9_gram19_run0Rows.map Grid.ofRows
private theorem box11439_9_gram19_run0_eq : (box11439_9_gram18_left.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1432140219280425021306420612051203210a47590547453a25365a2743240a1a2718231432140217130213032106172a0527032a27142503250215021303210)) = box11439_9_gram19_run0 := by decide +kernel

private def box11439_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram19_run0.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1))).map Grid.toRows)
private def box11439_9_gram19_run32 : Option (Grid 12) := box11439_9_gram19_run32Rows.map Grid.ofRows
private theorem box11439_9_gram19_run32_eq : (box11439_9_gram19_run0.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1)) = box11439_9_gram19_run32 := by decide +kernel

private def box11439_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram19_run32.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4))).map Grid.toRows)
private def box11439_9_gram19_run64 : Option (Grid 12) := box11439_9_gram19_run64Rows.map Grid.ofRows
private theorem box11439_9_gram19_run64_eq : (box11439_9_gram19_run32.bind (run row11439Orientation.signs 32 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4)) = box11439_9_gram19_run64 := by decide +kernel

private def box11439_9_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram19_run64.bind (run row11439Orientation.signs 24 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a06150213063203210))).map Grid.toRows)
private def box11439_9_gram19_run96 : Option (Grid 12) := box11439_9_gram19_run96Rows.map Grid.ofRows
private theorem box11439_9_gram19_run96_eq : (box11439_9_gram19_run64.bind (run row11439Orientation.signs 24 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a06150213063203210)) = box11439_9_gram19_run96 := by decide +kernel

private theorem box11439_9_gram19_run : box11439_9_gram18_left.bind (run row11439Orientation.signs 120 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1432140219280425021306420612051203210a47590547453a25365a2743240a1a2718231432140217130213032106172a0527032a27142503250215021303210) = box11439_9_gram19_run96 :=
  run_from_eq row11439Orientation.signs 32 88 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1432140219280425021306420612051203210a47590547453a25365a2743240a1a2718231432140217130213032106172a0527032a27142503250215021303210 box11439_9_gram19_run0_eq (run_from_eq row11439Orientation.signs 32 56 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1 box11439_9_gram19_run32_eq (run_from_eq row11439Orientation.signs 32 24 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4 box11439_9_gram19_run64_eq (box11439_9_gram19_run96_eq)))

def box11439_9_gram19 : Tree 12 := .close 120 0x21646154649342935183218392639643658293826382853264328132613263a142a18231432185a0615021306320321060a892b682a6b276a4752183807387537453924386a293826132603276a1a251a0518231432185a065a08650425061502130632061205120321060a882a663a4a7838073865392436582a1528732653264327032603240a1a251a05182314321402186504250213051203210a47563a474538253a043a1526532643263a140a1432140219280425021306420612051203210a47590547453a25365a2743240a1a2718231432140217130213032106172a0527032a27142503250215021303210
private theorem box11439_9_gram19_checked : box11439_9_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram19_run (by decide +kernel)

private def box11439_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram18_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530))).map Grid.toRows)
private def box11439_9_gram20_run0 : Option (Grid 12) := box11439_9_gram20_run0Rows.map Grid.ofRows
private theorem box11439_9_gram20_run0_eq : (box11439_9_gram18_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530)) = box11439_9_gram20_run0 := by decide +kernel

private theorem box11439_9_gram20_run : box11439_9_gram18_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530) = box11439_9_gram20_run0 :=
  box11439_9_gram20_run0_eq

def box11439_9_gram20 : Tree 12 := .close 5 0x80a5a0838053a0528530
private theorem box11439_9_gram20_checked : box11439_9_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram20_run (by decide +kernel)

def box11439_9_gram18 : Tree 12 := .split 22 0x213040a12150823032102154a18351835083a0736072a052a2718130a183708387538053815093a885a3a753 0 5 (89740717528801) box11439_9_gram19 box11439_9_gram20
private theorem box11439_9_gram18_checked : box11439_9_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram18_run box11439_9_gram18_left_eq box11439_9_gram18_right_eq box11439_9_gram19_checked box11439_9_gram20_checked

def box11439_9_gram14 : Tree 12 := .split 0 0x0 3 10 (-184461637789601) box11439_9_gram15 box11439_9_gram18
private theorem box11439_9_gram14_checked : box11439_9_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram14_run box11439_9_gram14_left_eq box11439_9_gram14_right_eq box11439_9_gram15_checked box11439_9_gram18_checked

def box11439_9_gram12 : Tree 12 := .split 1 0x5130 3 5 (-92379220116637) box11439_9_gram13 box11439_9_gram14
private theorem box11439_9_gram12_checked : box11439_9_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram12_run box11439_9_gram12_left_eq box11439_9_gram12_right_eq box11439_9_gram13_checked box11439_9_gram14_checked

def box11439_9_gram8 : Tree 12 := .split 1 0x85a3 0 5 (68367291040059) box11439_9_gram9 box11439_9_gram12
private theorem box11439_9_gram8_checked : box11439_9_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram8_run box11439_9_gram8_left_eq box11439_9_gram8_right_eq box11439_9_gram9_checked box11439_9_gram12_checked

private def box11439_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram7_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753))).map Grid.toRows)
private def box11439_9_gram21_run0 : Option (Grid 12) := box11439_9_gram21_run0Rows.map Grid.ofRows
private theorem box11439_9_gram21_run0_eq : (box11439_9_gram7_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753)) = box11439_9_gram21_run0 := by decide +kernel

private theorem box11439_9_gram21_run : box11439_9_gram7_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753) = box11439_9_gram21_run0 :=
  box11439_9_gram21_run0_eq

private def box11439_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram21_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram21_left : Option (Grid 12) := box11439_9_gram21_leftRows.map Grid.ofRows
private theorem box11439_9_gram21_left_eq : splitChild? row11439Orientation.signs box11439_9_gram21_run0 0 0 0 5 (68367291040059) false = box11439_9_gram21_left := by decide +kernel

private def box11439_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram21_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram21_right : Option (Grid 12) := box11439_9_gram21_rightRows.map Grid.ofRows
private theorem box11439_9_gram21_right_eq : splitChild? row11439Orientation.signs box11439_9_gram21_run0 0 0 0 5 (68367291040059) true = box11439_9_gram21_right := by decide +kernel

private def box11439_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram21_left.bind (run row11439Orientation.signs 32 0x52a1a25121305120321021a551a2a152a25121305120321021a5a152a271a72121305120321021a5a152a271a7212150213051203210a154a18351838150213051203210213032102150))).map Grid.toRows)
private def box11439_9_gram22_run0 : Option (Grid 12) := box11439_9_gram22_run0Rows.map Grid.ofRows
private theorem box11439_9_gram22_run0_eq : (box11439_9_gram21_left.bind (run row11439Orientation.signs 32 0x52a1a25121305120321021a551a2a152a25121305120321021a5a152a271a72121305120321021a5a152a271a7212150213051203210a154a18351838150213051203210213032102150)) = box11439_9_gram22_run0 := by decide +kernel

private def box11439_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram22_run0.bind (run row11439Orientation.signs 5 0x52a1a251213051203210))).map Grid.toRows)
private def box11439_9_gram22_run32 : Option (Grid 12) := box11439_9_gram22_run32Rows.map Grid.ofRows
private theorem box11439_9_gram22_run32_eq : (box11439_9_gram22_run0.bind (run row11439Orientation.signs 5 0x52a1a251213051203210)) = box11439_9_gram22_run32 := by decide +kernel

private theorem box11439_9_gram22_run : box11439_9_gram21_left.bind (run row11439Orientation.signs 37 0x52a1a25121305120321021a551a2a152a25121305120321021a5a152a271a72121305120321021a5a152a271a7212150213051203210a154a18351838150213051203210213032102150) = box11439_9_gram22_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x52a1a25121305120321021a551a2a152a25121305120321021a5a152a271a72121305120321021a5a152a271a7212150213051203210a154a18351838150213051203210213032102150 box11439_9_gram22_run0_eq (box11439_9_gram22_run32_eq)

def box11439_9_gram22 : Tree 12 := .close 37 0x52a1a25121305120321021a551a2a152a25121305120321021a5a152a271a72121305120321021a5a152a271a7212150213051203210a154a18351838150213051203210213032102150
private theorem box11439_9_gram22_checked : box11439_9_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram22_run (by decide +kernel)

private def box11439_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram21_right.bind (run row11439Orientation.signs 4 0x8230213032707053))).map Grid.toRows)
private def box11439_9_gram23_run0 : Option (Grid 12) := box11439_9_gram23_run0Rows.map Grid.ofRows
private theorem box11439_9_gram23_run0_eq : (box11439_9_gram21_right.bind (run row11439Orientation.signs 4 0x8230213032707053)) = box11439_9_gram23_run0 := by decide +kernel

private theorem box11439_9_gram23_run : box11439_9_gram21_right.bind (run row11439Orientation.signs 4 0x8230213032707053) = box11439_9_gram23_run0 :=
  box11439_9_gram23_run0_eq

private def box11439_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram23_run0 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram23_left : Option (Grid 12) := box11439_9_gram23_leftRows.map Grid.ofRows
private theorem box11439_9_gram23_left_eq : splitChild? row11439Orientation.signs box11439_9_gram23_run0 0 0 3 5 (-92379220116637) false = box11439_9_gram23_left := by decide +kernel

private def box11439_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram23_run0 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram23_right : Option (Grid 12) := box11439_9_gram23_rightRows.map Grid.ofRows
private theorem box11439_9_gram23_right_eq : splitChild? row11439Orientation.signs box11439_9_gram23_run0 0 0 3 5 (-92379220116637) true = box11439_9_gram23_right := by decide +kernel

private def box11439_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram23_left.bind (run row11439Orientation.signs 32 0x80a5a085a08350828052827187a085a081708230713021303210218782a570a570838753a043a052a27140318150431085a3a183a073a753405340314350815085305130))).map Grid.toRows)
private def box11439_9_gram24_run0 : Option (Grid 12) := box11439_9_gram24_run0Rows.map Grid.ofRows
private theorem box11439_9_gram24_run0_eq : (box11439_9_gram23_left.bind (run row11439Orientation.signs 32 0x80a5a085a08350828052827187a085a081708230713021303210218782a570a570838753a043a052a27140318150431085a3a183a073a753405340314350815085305130)) = box11439_9_gram24_run0 := by decide +kernel

private def box11439_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram24_run0.bind (run row11439Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box11439_9_gram24_run32 : Option (Grid 12) := box11439_9_gram24_run32Rows.map Grid.ofRows
private theorem box11439_9_gram24_run32_eq : (box11439_9_gram24_run0.bind (run row11439Orientation.signs 2 0x80a5a085)) = box11439_9_gram24_run32 := by decide +kernel

private theorem box11439_9_gram24_run : box11439_9_gram23_left.bind (run row11439Orientation.signs 34 0x80a5a085a08350828052827187a085a081708230713021303210218782a570a570838753a043a052a27140318150431085a3a183a073a753405340314350815085305130) = box11439_9_gram24_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x80a5a085a08350828052827187a085a081708230713021303210218782a570a570838753a043a052a27140318150431085a3a183a073a753405340314350815085305130 box11439_9_gram24_run0_eq (box11439_9_gram24_run32_eq)

def box11439_9_gram24 : Tree 12 := .close 34 0x80a5a085a08350828052827187a085a081708230713021303210218782a570a570838753a043a052a27140318150431085a3a183a073a753405340314350815085305130
private theorem box11439_9_gram24_checked : box11439_9_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram24_run (by decide +kernel)

private def box11439_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram23_right.bind (run row11439Orientation.signs 8 0x21305183327081707083875385a37053))).map Grid.toRows)
private def box11439_9_gram25_run0 : Option (Grid 12) := box11439_9_gram25_run0Rows.map Grid.ofRows
private theorem box11439_9_gram25_run0_eq : (box11439_9_gram23_right.bind (run row11439Orientation.signs 8 0x21305183327081707083875385a37053)) = box11439_9_gram25_run0 := by decide +kernel

private theorem box11439_9_gram25_run : box11439_9_gram23_right.bind (run row11439Orientation.signs 8 0x21305183327081707083875385a37053) = box11439_9_gram25_run0 :=
  box11439_9_gram25_run0_eq

private def box11439_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram25_run0 0 0 3 10 (-138420428953119) false).map Grid.toRows)
private def box11439_9_gram25_left : Option (Grid 12) := box11439_9_gram25_leftRows.map Grid.ofRows
private theorem box11439_9_gram25_left_eq : splitChild? row11439Orientation.signs box11439_9_gram25_run0 0 0 3 10 (-138420428953119) false = box11439_9_gram25_left := by decide +kernel

private def box11439_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram25_run0 0 0 3 10 (-138420428953119) true).map Grid.toRows)
private def box11439_9_gram25_right : Option (Grid 12) := box11439_9_gram25_rightRows.map Grid.ofRows
private theorem box11439_9_gram25_right_eq : splitChild? row11439Orientation.signs box11439_9_gram25_run0 0 0 3 10 (-138420428953119) true = box11439_9_gram25_right := by decide +kernel

private def box11439_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram25_left.bind (run row11439Orientation.signs 32 0xa1727130213032107032a2712130321021402130321072a540a1a271a150214021303210a183518340a1215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753))).map Grid.toRows)
private def box11439_9_gram26_run0 : Option (Grid 12) := box11439_9_gram26_run0Rows.map Grid.ofRows
private theorem box11439_9_gram26_run0_eq : (box11439_9_gram25_left.bind (run row11439Orientation.signs 32 0xa1727130213032107032a2712130321021402130321072a540a1a271a150214021303210a183518340a1215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753)) = box11439_9_gram26_run0 := by decide +kernel

private def box11439_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram26_run0.bind (run row11439Orientation.signs 7 0xa1727130213032107032a2712130))).map Grid.toRows)
private def box11439_9_gram26_run32 : Option (Grid 12) := box11439_9_gram26_run32Rows.map Grid.ofRows
private theorem box11439_9_gram26_run32_eq : (box11439_9_gram26_run0.bind (run row11439Orientation.signs 7 0xa1727130213032107032a2712130)) = box11439_9_gram26_run32 := by decide +kernel

private theorem box11439_9_gram26_run : box11439_9_gram25_left.bind (run row11439Orientation.signs 39 0xa1727130213032107032a2712130321021402130321072a540a1a271a150214021303210a183518340a1215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753) = box11439_9_gram26_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0xa1727130213032107032a2712130321021402130321072a540a1a271a150214021303210a183518340a1215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753 box11439_9_gram26_run0_eq (box11439_9_gram26_run32_eq)

private def box11439_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram26_run32 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11439_9_gram26_left : Option (Grid 12) := box11439_9_gram26_leftRows.map Grid.ofRows
private theorem box11439_9_gram26_left_eq : splitChild? row11439Orientation.signs box11439_9_gram26_run32 0 0 0 5 (90892233129131) false = box11439_9_gram26_left := by decide +kernel

private def box11439_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram26_run32 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11439_9_gram26_right : Option (Grid 12) := box11439_9_gram26_rightRows.map Grid.ofRows
private theorem box11439_9_gram26_right_eq : splitChild? row11439Orientation.signs box11439_9_gram26_run32 0 0 0 5 (90892233129131) true = box11439_9_gram26_right := by decide +kernel

private def box11439_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram26_left.bind (run row11439Orientation.signs 32 0x10a3a183a043a342a142a04242a140a1a241a42143214021a15021502130512042103210a4757453a04340a1432151a0425021502130a7103210a4757453a053a05274327032a7214321402151a042503250215021303210))).map Grid.toRows)
private def box11439_9_gram27_run0 : Option (Grid 12) := box11439_9_gram27_run0Rows.map Grid.ofRows
private theorem box11439_9_gram27_run0_eq : (box11439_9_gram26_left.bind (run row11439Orientation.signs 32 0x10a3a183a043a342a142a04242a140a1a241a42143214021a15021502130512042103210a4757453a04340a1432151a0425021502130a7103210a4757453a053a05274327032a7214321402151a042503250215021303210)) = box11439_9_gram27_run0 := by decide +kernel

private def box11439_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram27_run0.bind (run row11439Orientation.signs 12 0x10a3a183a043a342a142a04242a140a1a241a42143214021))).map Grid.toRows)
private def box11439_9_gram27_run32 : Option (Grid 12) := box11439_9_gram27_run32Rows.map Grid.ofRows
private theorem box11439_9_gram27_run32_eq : (box11439_9_gram27_run0.bind (run row11439Orientation.signs 12 0x10a3a183a043a342a142a04242a140a1a241a42143214021)) = box11439_9_gram27_run32 := by decide +kernel

private theorem box11439_9_gram27_run : box11439_9_gram26_left.bind (run row11439Orientation.signs 44 0x10a3a183a043a342a142a04242a140a1a241a42143214021a15021502130512042103210a4757453a04340a1432151a0425021502130a7103210a4757453a053a05274327032a7214321402151a042503250215021303210) = box11439_9_gram27_run32 :=
  run_from_eq row11439Orientation.signs 32 12 0x10a3a183a043a342a142a04242a140a1a241a42143214021a15021502130512042103210a4757453a04340a1432151a0425021502130a7103210a4757453a053a05274327032a7214321402151a042503250215021303210 box11439_9_gram27_run0_eq (box11439_9_gram27_run32_eq)

def box11439_9_gram27 : Tree 12 := .close 44 0x10a3a183a043a342a142a04242a140a1a241a42143214021a15021502130512042103210a4757453a04340a1432151a0425021502130a7103210a4757453a053a05274327032a7214321402151a042503250215021303210
private theorem box11439_9_gram27_checked : box11439_9_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram27_run (by decide +kernel)

private def box11439_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram26_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_9_gram28_run0 : Option (Grid 12) := box11439_9_gram28_run0Rows.map Grid.ofRows
private theorem box11439_9_gram28_run0_eq : (box11439_9_gram26_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_9_gram28_run0 := by decide +kernel

private theorem box11439_9_gram28_run : box11439_9_gram26_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_9_gram28_run0 :=
  box11439_9_gram28_run0_eq

def box11439_9_gram28 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_9_gram28_checked : box11439_9_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram28_run (by decide +kernel)

def box11439_9_gram26 : Tree 12 := .split 39 0xa1727130213032107032a2712130321021402130321072a540a1a271a150214021303210a183518340a1215081302130a1835183a073a052a27132708150a1835183708387538053815085a3a753 0 5 (90892233129131) box11439_9_gram27 box11439_9_gram28
private theorem box11439_9_gram26_checked : box11439_9_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram26_run box11439_9_gram26_left_eq box11439_9_gram26_right_eq box11439_9_gram27_checked box11439_9_gram28_checked

private def box11439_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram25_right.bind (run row11439Orientation.signs 12 0xa172a1525132a271a130213032a5a052a271a183a073a753))).map Grid.toRows)
private def box11439_9_gram29_run0 : Option (Grid 12) := box11439_9_gram29_run0Rows.map Grid.ofRows
private theorem box11439_9_gram29_run0_eq : (box11439_9_gram25_right.bind (run row11439Orientation.signs 12 0xa172a1525132a271a130213032a5a052a271a183a073a753)) = box11439_9_gram29_run0 := by decide +kernel

private theorem box11439_9_gram29_run : box11439_9_gram25_right.bind (run row11439Orientation.signs 12 0xa172a1525132a271a130213032a5a052a271a183a073a753) = box11439_9_gram29_run0 :=
  box11439_9_gram29_run0_eq

def box11439_9_gram29 : Tree 12 := .close 12 0xa172a1525132a271a130213032a5a052a271a183a073a753
private theorem box11439_9_gram29_checked : box11439_9_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram29_run (by decide +kernel)

def box11439_9_gram25 : Tree 12 := .split 8 0x21305183327081707083875385a37053 3 10 (-138420428953119) box11439_9_gram26 box11439_9_gram29
private theorem box11439_9_gram25_checked : box11439_9_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram25_run box11439_9_gram25_left_eq box11439_9_gram25_right_eq box11439_9_gram26_checked box11439_9_gram29_checked

def box11439_9_gram23 : Tree 12 := .split 4 0x8230213032707053 3 5 (-92379220116637) box11439_9_gram24 box11439_9_gram25
private theorem box11439_9_gram23_checked : box11439_9_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram23_run box11439_9_gram23_left_eq box11439_9_gram23_right_eq box11439_9_gram24_checked box11439_9_gram25_checked

def box11439_9_gram21 : Tree 12 := .split 4 0x708387a385a3a753 0 5 (68367291040059) box11439_9_gram22 box11439_9_gram23
private theorem box11439_9_gram21_checked : box11439_9_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram21_run box11439_9_gram21_left_eq box11439_9_gram21_right_eq box11439_9_gram22_checked box11439_9_gram23_checked

def box11439_9_gram7 : Tree 12 := .split 1 0x4253 3 10 (-161441033371360) box11439_9_gram8 box11439_9_gram21
theorem box11439_9_gram7_checked : box11439_9_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram7_run box11439_9_gram7_left_eq box11439_9_gram7_right_eq box11439_9_gram8_checked box11439_9_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
