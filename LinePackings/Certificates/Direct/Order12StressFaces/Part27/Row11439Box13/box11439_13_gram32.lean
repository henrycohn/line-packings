module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

/-! # Gram checks for row 11439 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_13_gram32_run : box11439_13_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram4_right

private def box11439_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram4_right 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram32_left : Option (Grid 12) := box11439_13_gram32_leftRows.map Grid.ofRows
private theorem box11439_13_gram32_left_eq : splitChild? row11439Orientation.signs box11439_13_gram4_right 0 0 3 5 (-71452509214338) false = box11439_13_gram32_left := by decide +kernel

private def box11439_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram4_right 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram32_right : Option (Grid 12) := box11439_13_gram32_rightRows.map Grid.ofRows
private theorem box11439_13_gram32_right_eq : splitChild? row11439Orientation.signs box11439_13_gram4_right 0 0 3 5 (-71452509214338) true = box11439_13_gram32_right := by decide +kernel

private def box11439_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253))).map Grid.toRows)
private def box11439_13_gram33_run0 : Option (Grid 12) := box11439_13_gram33_run0Rows.map Grid.ofRows
private theorem box11439_13_gram33_run0_eq : (box11439_13_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253)) = box11439_13_gram33_run0 := by decide +kernel

private theorem box11439_13_gram33_run : box11439_13_gram32_left.bind (run row11439Orientation.signs 3 0x85a3a7534253) = box11439_13_gram33_run0 :=
  box11439_13_gram33_run0_eq

private def box11439_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram33_run0 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram33_left : Option (Grid 12) := box11439_13_gram33_leftRows.map Grid.ofRows
private theorem box11439_13_gram33_left_eq : splitChild? row11439Orientation.signs box11439_13_gram33_run0 0 0 0 5 (70745119805688) false = box11439_13_gram33_left := by decide +kernel

private def box11439_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram33_run0 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram33_right : Option (Grid 12) := box11439_13_gram33_rightRows.map Grid.ofRows
private theorem box11439_13_gram33_right_eq : splitChild? row11439Orientation.signs box11439_13_gram33_run0 0 0 0 5 (70745119805688) true = box11439_13_gram33_right := by decide +kernel

private def box11439_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram33_left.bind (run row11439Orientation.signs 30 0xa1522130321021a551202130321021a551202130321021a551202130321021a5a2715120a152a27121303210a1838150213051203210213032102150))).map Grid.toRows)
private def box11439_13_gram34_run0 : Option (Grid 12) := box11439_13_gram34_run0Rows.map Grid.ofRows
private theorem box11439_13_gram34_run0_eq : (box11439_13_gram33_left.bind (run row11439Orientation.signs 30 0xa1522130321021a551202130321021a551202130321021a551202130321021a5a2715120a152a27121303210a1838150213051203210213032102150)) = box11439_13_gram34_run0 := by decide +kernel

private theorem box11439_13_gram34_run : box11439_13_gram33_left.bind (run row11439Orientation.signs 30 0xa1522130321021a551202130321021a551202130321021a551202130321021a5a2715120a152a27121303210a1838150213051203210213032102150) = box11439_13_gram34_run0 :=
  box11439_13_gram34_run0_eq

private def box11439_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram34_run0 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box11439_13_gram34_left : Option (Grid 12) := box11439_13_gram34_leftRows.map Grid.ofRows
private theorem box11439_13_gram34_left_eq : splitChild? row11439Orientation.signs box11439_13_gram34_run0 0 0 3 10 (-140980850685607) false = box11439_13_gram34_left := by decide +kernel

private def box11439_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram34_run0 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box11439_13_gram34_right : Option (Grid 12) := box11439_13_gram34_rightRows.map Grid.ofRows
private theorem box11439_13_gram34_right_eq : splitChild? row11439Orientation.signs box11439_13_gram34_run0 0 0 3 10 (-140980850685607) true = box11439_13_gram34_right := by decide +kernel

private def box11439_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram34_left.bind (run row11439Orientation.signs 9 0x52a1a2512130321021a551a3a183a152a251))).map Grid.toRows)
private def box11439_13_gram35_run0 : Option (Grid 12) := box11439_13_gram35_run0Rows.map Grid.ofRows
private theorem box11439_13_gram35_run0_eq : (box11439_13_gram34_left.bind (run row11439Orientation.signs 9 0x52a1a2512130321021a551a3a183a152a251)) = box11439_13_gram35_run0 := by decide +kernel

private theorem box11439_13_gram35_run : box11439_13_gram34_left.bind (run row11439Orientation.signs 9 0x52a1a2512130321021a551a3a183a152a251) = box11439_13_gram35_run0 :=
  box11439_13_gram35_run0_eq

def box11439_13_gram35 : Tree 12 := .close 9 0x52a1a2512130321021a551a3a183a152a251
private theorem box11439_13_gram35_checked : box11439_13_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram35_run (by decide +kernel)

private def box11439_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram34_right.bind (run row11439Orientation.signs 7 0x312021a551a3a183a152a2515120))).map Grid.toRows)
private def box11439_13_gram36_run0 : Option (Grid 12) := box11439_13_gram36_run0Rows.map Grid.ofRows
private theorem box11439_13_gram36_run0_eq : (box11439_13_gram34_right.bind (run row11439Orientation.signs 7 0x312021a551a3a183a152a2515120)) = box11439_13_gram36_run0 := by decide +kernel

private theorem box11439_13_gram36_run : box11439_13_gram34_right.bind (run row11439Orientation.signs 7 0x312021a551a3a183a152a2515120) = box11439_13_gram36_run0 :=
  box11439_13_gram36_run0_eq

def box11439_13_gram36 : Tree 12 := .close 7 0x312021a551a3a183a152a2515120
private theorem box11439_13_gram36_checked : box11439_13_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram36_run (by decide +kernel)

def box11439_13_gram34 : Tree 12 := .split 30 0xa1522130321021a551202130321021a551202130321021a551202130321021a5a2715120a152a27121303210a1838150213051203210213032102150 3 10 (-140980850685607) box11439_13_gram35 box11439_13_gram36
private theorem box11439_13_gram34_checked : box11439_13_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram34_run box11439_13_gram34_left_eq box11439_13_gram34_right_eq box11439_13_gram35_checked box11439_13_gram36_checked

private def box11439_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram33_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_13_gram37_run0 : Option (Grid 12) := box11439_13_gram37_run0Rows.map Grid.ofRows
private theorem box11439_13_gram37_run0_eq : (box11439_13_gram33_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_13_gram37_run0 := by decide +kernel

private theorem box11439_13_gram37_run : box11439_13_gram33_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_13_gram37_run0 :=
  box11439_13_gram37_run0_eq

private def box11439_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram37_run0 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box11439_13_gram37_left : Option (Grid 12) := box11439_13_gram37_leftRows.map Grid.ofRows
private theorem box11439_13_gram37_left_eq : splitChild? row11439Orientation.signs box11439_13_gram37_run0 0 0 3 10 (-140980850685607) false = box11439_13_gram37_left := by decide +kernel

private def box11439_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram37_run0 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box11439_13_gram37_right : Option (Grid 12) := box11439_13_gram37_rightRows.map Grid.ofRows
private theorem box11439_13_gram37_right_eq : splitChild? row11439Orientation.signs box11439_13_gram37_run0 0 0 3 10 (-140980850685607) true = box11439_13_gram37_right := by decide +kernel

private def box11439_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram37_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_13_gram38_run0 : Option (Grid 12) := box11439_13_gram38_run0Rows.map Grid.ofRows
private theorem box11439_13_gram38_run0_eq : (box11439_13_gram37_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753)) = box11439_13_gram38_run0 := by decide +kernel

private theorem box11439_13_gram38_run : box11439_13_gram37_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753) = box11439_13_gram38_run0 :=
  box11439_13_gram38_run0_eq

private def box11439_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram38_run0 0 0 3 5 (-93337617770343) false).map Grid.toRows)
private def box11439_13_gram38_left : Option (Grid 12) := box11439_13_gram38_leftRows.map Grid.ofRows
private theorem box11439_13_gram38_left_eq : splitChild? row11439Orientation.signs box11439_13_gram38_run0 0 0 3 5 (-93337617770343) false = box11439_13_gram38_left := by decide +kernel

private def box11439_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram38_run0 0 0 3 5 (-93337617770343) true).map Grid.toRows)
private def box11439_13_gram38_right : Option (Grid 12) := box11439_13_gram38_rightRows.map Grid.ofRows
private theorem box11439_13_gram38_right_eq : splitChild? row11439Orientation.signs box11439_13_gram38_run0 0 0 3 5 (-93337617770343) true = box11439_13_gram38_right := by decide +kernel

private def box11439_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram38_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530))).map Grid.toRows)
private def box11439_13_gram39_run0 : Option (Grid 12) := box11439_13_gram39_run0Rows.map Grid.ofRows
private theorem box11439_13_gram39_run0_eq : (box11439_13_gram38_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530)) = box11439_13_gram39_run0 := by decide +kernel

private theorem box11439_13_gram39_run : box11439_13_gram38_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530) = box11439_13_gram39_run0 :=
  box11439_13_gram39_run0_eq

def box11439_13_gram39 : Tree 12 := .close 6 0x50a8a085a083a07380538530
private theorem box11439_13_gram39_checked : box11439_13_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram39_run (by decide +kernel)

private def box11439_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram38_right.bind (run row11439Orientation.signs 9 0xa1835183a07381308053815085a3a7537053))).map Grid.toRows)
private def box11439_13_gram40_run0 : Option (Grid 12) := box11439_13_gram40_run0Rows.map Grid.ofRows
private theorem box11439_13_gram40_run0_eq : (box11439_13_gram38_right.bind (run row11439Orientation.signs 9 0xa1835183a07381308053815085a3a7537053)) = box11439_13_gram40_run0 := by decide +kernel

private theorem box11439_13_gram40_run : box11439_13_gram38_right.bind (run row11439Orientation.signs 9 0xa1835183a07381308053815085a3a7537053) = box11439_13_gram40_run0 :=
  box11439_13_gram40_run0_eq

private def box11439_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram40_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram40_left : Option (Grid 12) := box11439_13_gram40_leftRows.map Grid.ofRows
private theorem box11439_13_gram40_left_eq : splitChild? row11439Orientation.signs box11439_13_gram40_run0 0 0 0 5 (92276533657368) false = box11439_13_gram40_left := by decide +kernel

private def box11439_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram40_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram40_right : Option (Grid 12) := box11439_13_gram40_rightRows.map Grid.ofRows
private theorem box11439_13_gram40_right_eq : splitChild? row11439Orientation.signs box11439_13_gram40_run0 0 0 0 5 (92276533657368) true = box11439_13_gram40_right := by decide +kernel

private def box11439_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram40_left.bind (run row11439Orientation.signs 32 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a04250713021305120a710321072a5a04374327032432140214250a150215021305120a710321070838753703240a1402185a051a0a25021303210a0538053a052a2712150))).map Grid.toRows)
private def box11439_13_gram41_run0 : Option (Grid 12) := box11439_13_gram41_run0Rows.map Grid.ofRows
private theorem box11439_13_gram41_run0_eq : (box11439_13_gram40_left.bind (run row11439Orientation.signs 32 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a04250713021305120a710321072a5a04374327032432140214250a150215021305120a710321070838753703240a1402185a051a0a25021303210a0538053a052a2712150)) = box11439_13_gram41_run0 := by decide +kernel

private def box11439_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram41_run0.bind (run row11439Orientation.signs 23 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a042507130))).map Grid.toRows)
private def box11439_13_gram41_run32 : Option (Grid 12) := box11439_13_gram41_run32Rows.map Grid.ofRows
private theorem box11439_13_gram41_run32_eq : (box11439_13_gram41_run0.bind (run row11439Orientation.signs 23 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a042507130)) = box11439_13_gram41_run32 := by decide +kernel

private theorem box11439_13_gram41_run : box11439_13_gram40_left.bind (run row11439Orientation.signs 55 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a04250713021305120a710321072a5a04374327032432140214250a150215021305120a710321070838753703240a1402185a051a0a25021303210a0538053a052a2712150) = box11439_13_gram41_run32 :=
  run_from_eq row11439Orientation.signs 32 23 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a04250713021305120a710321072a5a04374327032432140214250a150215021305120a710321070838753703240a1402185a051a0a25021303210a0538053a052a2712150 box11439_13_gram41_run0_eq (box11439_13_gram41_run32_eq)

def box11439_13_gram41 : Tree 12 := .close 55 0x52a1a241213051203210a47521a442a1a24121502130a71042103210a4757453a1527032a271432151a04250713021305120a710321072a5a04374327032432140214250a150215021305120a710321070838753703240a1402185a051a0a25021303210a0538053a052a2712150
private theorem box11439_13_gram41_checked : box11439_13_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram41_run (by decide +kernel)

private def box11439_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram40_right.bind (run row11439Orientation.signs 6 0xa085a0838053a052a2718530))).map Grid.toRows)
private def box11439_13_gram42_run0 : Option (Grid 12) := box11439_13_gram42_run0Rows.map Grid.ofRows
private theorem box11439_13_gram42_run0_eq : (box11439_13_gram40_right.bind (run row11439Orientation.signs 6 0xa085a0838053a052a2718530)) = box11439_13_gram42_run0 := by decide +kernel

private theorem box11439_13_gram42_run : box11439_13_gram40_right.bind (run row11439Orientation.signs 6 0xa085a0838053a052a2718530) = box11439_13_gram42_run0 :=
  box11439_13_gram42_run0_eq

def box11439_13_gram42 : Tree 12 := .close 6 0xa085a0838053a052a2718530
private theorem box11439_13_gram42_checked : box11439_13_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram42_run (by decide +kernel)

def box11439_13_gram40 : Tree 12 := .split 9 0xa1835183a07381308053815085a3a7537053 0 5 (92276533657368) box11439_13_gram41 box11439_13_gram42
private theorem box11439_13_gram40_checked : box11439_13_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram40_run box11439_13_gram40_left_eq box11439_13_gram40_right_eq box11439_13_gram41_checked box11439_13_gram42_checked

def box11439_13_gram38 : Tree 12 := .split 10 0xa052a27121303270a1837083815087a385a3a753 3 5 (-93337617770343) box11439_13_gram39 box11439_13_gram40
private theorem box11439_13_gram38_checked : box11439_13_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram38_run box11439_13_gram38_left_eq box11439_13_gram38_right_eq box11439_13_gram39_checked box11439_13_gram40_checked

private def box11439_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram37_right.bind (run row11439Orientation.signs 6 0xa1837083815087a385a3a753))).map Grid.toRows)
private def box11439_13_gram43_run0 : Option (Grid 12) := box11439_13_gram43_run0Rows.map Grid.ofRows
private theorem box11439_13_gram43_run0_eq : (box11439_13_gram37_right.bind (run row11439Orientation.signs 6 0xa1837083815087a385a3a753)) = box11439_13_gram43_run0 := by decide +kernel

private theorem box11439_13_gram43_run : box11439_13_gram37_right.bind (run row11439Orientation.signs 6 0xa1837083815087a385a3a753) = box11439_13_gram43_run0 :=
  box11439_13_gram43_run0_eq

private def box11439_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram43_run0 0 0 3 5 (-93337617770343) false).map Grid.toRows)
private def box11439_13_gram43_left : Option (Grid 12) := box11439_13_gram43_leftRows.map Grid.ofRows
private theorem box11439_13_gram43_left_eq : splitChild? row11439Orientation.signs box11439_13_gram43_run0 0 0 3 5 (-93337617770343) false = box11439_13_gram43_left := by decide +kernel

private def box11439_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram43_run0 0 0 3 5 (-93337617770343) true).map Grid.toRows)
private def box11439_13_gram43_right : Option (Grid 12) := box11439_13_gram43_rightRows.map Grid.ofRows
private theorem box11439_13_gram43_right_eq : splitChild? row11439Orientation.signs box11439_13_gram43_run0 0 0 3 5 (-93337617770343) true = box11439_13_gram43_right := by decide +kernel

private def box11439_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram43_left.bind (run row11439Orientation.signs 22 0x71a2a17272a1a271a15071302130321021a7a1835183a08370835083a0738073a75387537053815085305130))).map Grid.toRows)
private def box11439_13_gram44_run0 : Option (Grid 12) := box11439_13_gram44_run0Rows.map Grid.ofRows
private theorem box11439_13_gram44_run0_eq : (box11439_13_gram43_left.bind (run row11439Orientation.signs 22 0x71a2a17272a1a271a15071302130321021a7a1835183a08370835083a0738073a75387537053815085305130)) = box11439_13_gram44_run0 := by decide +kernel

private theorem box11439_13_gram44_run : box11439_13_gram43_left.bind (run row11439Orientation.signs 22 0x71a2a17272a1a271a15071302130321021a7a1835183a08370835083a0738073a75387537053815085305130) = box11439_13_gram44_run0 :=
  box11439_13_gram44_run0_eq

def box11439_13_gram44 : Tree 12 := .close 22 0x71a2a17272a1a271a15071302130321021a7a1835183a08370835083a0738073a75387537053815085305130
private theorem box11439_13_gram44_checked : box11439_13_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram44_run (by decide +kernel)

private def box11439_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram43_right.bind (run row11439Orientation.signs 27 0x72a1a170a1307130213021a732a570a5a183a073a052a2718170213070a5a1837083a07380738753a052a2713270815085a3a7537053))).map Grid.toRows)
private def box11439_13_gram45_run0 : Option (Grid 12) := box11439_13_gram45_run0Rows.map Grid.ofRows
private theorem box11439_13_gram45_run0_eq : (box11439_13_gram43_right.bind (run row11439Orientation.signs 27 0x72a1a170a1307130213021a732a570a5a183a073a052a2718170213070a5a1837083a07380738753a052a2713270815085a3a7537053)) = box11439_13_gram45_run0 := by decide +kernel

private theorem box11439_13_gram45_run : box11439_13_gram43_right.bind (run row11439Orientation.signs 27 0x72a1a170a1307130213021a732a570a5a183a073a052a2718170213070a5a1837083a07380738753a052a2713270815085a3a7537053) = box11439_13_gram45_run0 :=
  box11439_13_gram45_run0_eq

def box11439_13_gram45 : Tree 12 := .close 27 0x72a1a170a1307130213021a732a570a5a183a073a052a2718170213070a5a1837083a07380738753a052a2713270815085a3a7537053
private theorem box11439_13_gram45_checked : box11439_13_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram45_run (by decide +kernel)

def box11439_13_gram43 : Tree 12 := .split 6 0xa1837083815087a385a3a753 3 5 (-93337617770343) box11439_13_gram44 box11439_13_gram45
private theorem box11439_13_gram43_checked : box11439_13_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram43_run box11439_13_gram43_left_eq box11439_13_gram43_right_eq box11439_13_gram44_checked box11439_13_gram45_checked

def box11439_13_gram37 : Tree 12 := .split 1 0x5130 3 10 (-140980850685607) box11439_13_gram38 box11439_13_gram43
private theorem box11439_13_gram37_checked : box11439_13_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram37_run box11439_13_gram37_left_eq box11439_13_gram37_right_eq box11439_13_gram38_checked box11439_13_gram43_checked

def box11439_13_gram33 : Tree 12 := .split 3 0x85a3a7534253 0 5 (70745119805688) box11439_13_gram34 box11439_13_gram37
private theorem box11439_13_gram33_checked : box11439_13_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram33_run box11439_13_gram33_left_eq box11439_13_gram33_right_eq box11439_13_gram34_checked box11439_13_gram37_checked

private theorem box11439_13_gram46_run : box11439_13_gram32_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram32_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram32_right

private def box11439_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram32_right 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram46_left : Option (Grid 12) := box11439_13_gram46_leftRows.map Grid.ofRows
private theorem box11439_13_gram46_left_eq : splitChild? row11439Orientation.signs box11439_13_gram32_right 0 0 0 5 (70745119805688) false = box11439_13_gram46_left := by decide +kernel

private def box11439_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram32_right 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram46_right : Option (Grid 12) := box11439_13_gram46_rightRows.map Grid.ofRows
private theorem box11439_13_gram46_right_eq : splitChild? row11439Orientation.signs box11439_13_gram32_right 0 0 0 5 (70745119805688) true = box11439_13_gram46_right := by decide +kernel

private def box11439_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram46_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_13_gram47_run0 : Option (Grid 12) := box11439_13_gram47_run0Rows.map Grid.ofRows
private theorem box11439_13_gram47_run0_eq : (box11439_13_gram46_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_13_gram47_run0 := by decide +kernel

private theorem box11439_13_gram47_run : box11439_13_gram46_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_13_gram47_run0 :=
  box11439_13_gram47_run0_eq

def box11439_13_gram47 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_13_gram47_checked : box11439_13_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram47_run (by decide +kernel)

private theorem box11439_13_gram48_run : box11439_13_gram46_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram46_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram46_right

private def box11439_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram46_right 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box11439_13_gram48_left : Option (Grid 12) := box11439_13_gram48_leftRows.map Grid.ofRows
private theorem box11439_13_gram48_left_eq : splitChild? row11439Orientation.signs box11439_13_gram46_right 0 0 3 10 (-140980850685607) false = box11439_13_gram48_left := by decide +kernel

private def box11439_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram46_right 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box11439_13_gram48_right : Option (Grid 12) := box11439_13_gram48_rightRows.map Grid.ofRows
private theorem box11439_13_gram48_right_eq : splitChild? row11439Orientation.signs box11439_13_gram46_right 0 0 3 10 (-140980850685607) true = box11439_13_gram48_right := by decide +kernel

private def box11439_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram48_left.bind (run row11439Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box11439_13_gram49_run0 : Option (Grid 12) := box11439_13_gram49_run0Rows.map Grid.ofRows
private theorem box11439_13_gram49_run0_eq : (box11439_13_gram48_left.bind (run row11439Orientation.signs 1 0x93a8)) = box11439_13_gram49_run0 := by decide +kernel

private theorem box11439_13_gram49_run : box11439_13_gram48_left.bind (run row11439Orientation.signs 1 0x93a8) = box11439_13_gram49_run0 :=
  box11439_13_gram49_run0_eq

private def box11439_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram49_run0 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram49_left : Option (Grid 12) := box11439_13_gram49_leftRows.map Grid.ofRows
private theorem box11439_13_gram49_left_eq : splitChild? row11439Orientation.signs box11439_13_gram49_run0 0 0 3 5 (-49567400658333) false = box11439_13_gram49_left := by decide +kernel

private def box11439_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram49_run0 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram49_right : Option (Grid 12) := box11439_13_gram49_rightRows.map Grid.ofRows
private theorem box11439_13_gram49_right_eq : splitChild? row11439Orientation.signs box11439_13_gram49_run0 0 0 3 5 (-49567400658333) true = box11439_13_gram49_right := by decide +kernel

private def box11439_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram49_left.bind (run row11439Orientation.signs 32 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130321021502130321051838253817282302130321021502130321051838170215021305183708380738753a05232708150a27676a582a585a3a753425370535130))).map Grid.toRows)
private def box11439_13_gram50_run0 : Option (Grid 12) := box11439_13_gram50_run0Rows.map Grid.ofRows
private theorem box11439_13_gram50_run0_eq : (box11439_13_gram49_left.bind (run row11439Orientation.signs 32 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130321021502130321051838253817282302130321021502130321051838170215021305183708380738753a05232708150a27676a582a585a3a753425370535130)) = box11439_13_gram50_run0 := by decide +kernel

private def box11439_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram50_run0.bind (run row11439Orientation.signs 32 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130))).map Grid.toRows)
private def box11439_13_gram50_run32 : Option (Grid 12) := box11439_13_gram50_run32Rows.map Grid.ofRows
private theorem box11439_13_gram50_run32_eq : (box11439_13_gram50_run0.bind (run row11439Orientation.signs 32 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130)) = box11439_13_gram50_run32 := by decide +kernel

private def box11439_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram50_run32.bind (run row11439Orientation.signs 4 0x63a5518364526532))).map Grid.toRows)
private def box11439_13_gram50_run64 : Option (Grid 12) := box11439_13_gram50_run64Rows.map Grid.ofRows
private theorem box11439_13_gram50_run64_eq : (box11439_13_gram50_run32.bind (run row11439Orientation.signs 4 0x63a5518364526532)) = box11439_13_gram50_run64 := by decide +kernel

private theorem box11439_13_gram50_run : box11439_13_gram49_left.bind (run row11439Orientation.signs 68 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130321021502130321051838253817282302130321021502130321051838170215021305183708380738753a05232708150a27676a582a585a3a753425370535130) = box11439_13_gram50_run64 :=
  run_from_eq row11439Orientation.signs 32 36 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130321021502130321051838253817282302130321021502130321051838170215021305183708380738753a05232708150a27676a582a585a3a753425370535130 box11439_13_gram50_run0_eq (run_from_eq row11439Orientation.signs 32 4 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130 box11439_13_gram50_run32_eq (box11439_13_gram50_run64_eq))

private def box11439_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram50_run64 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram50_left : Option (Grid 12) := box11439_13_gram50_leftRows.map Grid.ofRows
private theorem box11439_13_gram50_left_eq : splitChild? row11439Orientation.signs box11439_13_gram50_run64 0 0 0 5 (92276533657368) false = box11439_13_gram50_left := by decide +kernel

private def box11439_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram50_run64 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram50_right : Option (Grid 12) := box11439_13_gram50_rightRows.map Grid.ofRows
private theorem box11439_13_gram50_right_eq : splitChild? row11439Orientation.signs box11439_13_gram50_run64 0 0 0 5 (92276533657368) true = box11439_13_gram50_right := by decide +kernel

private def box11439_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram50_left.bind (run row11439Orientation.signs 13 0x52a1512021a55183a253a1522130532051203210213032102150))).map Grid.toRows)
private def box11439_13_gram51_run0 : Option (Grid 12) := box11439_13_gram51_run0Rows.map Grid.ofRows
private theorem box11439_13_gram51_run0_eq : (box11439_13_gram50_left.bind (run row11439Orientation.signs 13 0x52a1512021a55183a253a1522130532051203210213032102150)) = box11439_13_gram51_run0 := by decide +kernel

private theorem box11439_13_gram51_run : box11439_13_gram50_left.bind (run row11439Orientation.signs 13 0x52a1512021a55183a253a1522130532051203210213032102150) = box11439_13_gram51_run0 :=
  box11439_13_gram51_run0_eq

def box11439_13_gram51 : Tree 12 := .close 13 0x52a1512021a55183a253a1522130532051203210213032102150
private theorem box11439_13_gram51_checked : box11439_13_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram51_run (by decide +kernel)

private def box11439_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram50_right.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a042502130321063a860a863a48653a053a04365326432603240a14321825042502130321063a4825380534053a152a052643243214250325081502150513021303210))).map Grid.toRows)
private def box11439_13_gram52_run0 : Option (Grid 12) := box11439_13_gram52_run0Rows.map Grid.ofRows
private theorem box11439_13_gram52_run0_eq : (box11439_13_gram50_right.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a042502130321063a860a863a48653a053a04365326432603240a14321825042502130321063a4825380534053a152a052643243214250325081502150513021303210)) = box11439_13_gram52_run0 := by decide +kernel

private def box11439_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram52_run0.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a04250))).map Grid.toRows)
private def box11439_13_gram52_run32 : Option (Grid 12) := box11439_13_gram52_run32Rows.map Grid.ofRows
private theorem box11439_13_gram52_run32_eq : (box11439_13_gram52_run0.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a04250)) = box11439_13_gram52_run32 := by decide +kernel

private def box11439_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram52_run32.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0))).map Grid.toRows)
private def box11439_13_gram52_run64 : Option (Grid 12) := box11439_13_gram52_run64Rows.map Grid.ofRows
private theorem box11439_13_gram52_run64_eq : (box11439_13_gram52_run32.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0)) = box11439_13_gram52_run64 := by decide +kernel

private def box11439_13_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram52_run64.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a052805260524321))).map Grid.toRows)
private def box11439_13_gram52_run96 : Option (Grid 12) := box11439_13_gram52_run96Rows.map Grid.ofRows
private theorem box11439_13_gram52_run96_eq : (box11439_13_gram52_run64.bind (run row11439Orientation.signs 32 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a052805260524321)) = box11439_13_gram52_run96 := by decide +kernel

private def box11439_13_gram52_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram52_run96.bind (run row11439Orientation.signs 15 0x219491649154649395639263916364534253964392439143658293825182))).map Grid.toRows)
private def box11439_13_gram52_run128 : Option (Grid 12) := box11439_13_gram52_run128Rows.map Grid.ofRows
private theorem box11439_13_gram52_run128_eq : (box11439_13_gram52_run96.bind (run row11439Orientation.signs 15 0x219491649154649395639263916364534253964392439143658293825182)) = box11439_13_gram52_run128 := by decide +kernel

private theorem box11439_13_gram52_run : box11439_13_gram50_right.bind (run row11439Orientation.signs 143 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a042502130321063a860a863a48653a053a04365326432603240a14321825042502130321063a4825380534053a152a052643243214250325081502150513021303210) = box11439_13_gram52_run128 :=
  run_from_eq row11439Orientation.signs 32 111 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a042502130321063a860a863a48653a053a04365326432603240a14321825042502130321063a4825380534053a152a052643243214250325081502150513021303210 box11439_13_gram52_run0_eq (run_from_eq row11439Orientation.signs 32 79 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a04250 box11439_13_gram52_run32_eq (run_from_eq row11439Orientation.signs 32 47 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0 box11439_13_gram52_run64_eq (run_from_eq row11439Orientation.signs 32 15 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a052805260524321 box11439_13_gram52_run96_eq (box11439_13_gram52_run128_eq))))

def box11439_13_gram52 : Tree 12 := .close 143 0x219491649154649395639263916364534253964392439143658293825182615251328231432186a065a064a061a051a0218082504250a15051302130852065206320321063a860a892b682a6b2762183a08392435082a05280526052432186a065a082504250215021308520321060a882a651832183a08350828052605286a085a065a08250813021308520321060a882a62183a0838052605286a065a0321060a882a68052605286a065a086502130321060a882a6865360526532924165a021502130321063a860a863a486539143605265326432432165a051a042502130321063a860a863a48653a053a04365326432603240a14321825042502130321063a4825380534053a152a052643243214250325081502150513021303210
private theorem box11439_13_gram52_checked : box11439_13_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram52_run (by decide +kernel)

def box11439_13_gram50 : Tree 12 := .split 68 0x63a551836452653240a121304210321063a565a28172a15240a1215021303210a1835183a073a2538172213032102150213032105183825381722150213032105183825381722130321021502130321051838253817282302130321021502130321051838170215021305183708380738753a05232708150a27676a582a585a3a753425370535130 0 5 (92276533657368) box11439_13_gram51 box11439_13_gram52
private theorem box11439_13_gram50_checked : box11439_13_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram50_run box11439_13_gram50_left_eq box11439_13_gram50_right_eq box11439_13_gram51_checked box11439_13_gram52_checked

private def box11439_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram49_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram53_run0 : Option (Grid 12) := box11439_13_gram53_run0Rows.map Grid.ofRows
private theorem box11439_13_gram53_run0_eq : (box11439_13_gram49_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram53_run0 := by decide +kernel

private theorem box11439_13_gram53_run : box11439_13_gram49_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram53_run0 :=
  box11439_13_gram53_run0_eq

def box11439_13_gram53 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram53_checked : box11439_13_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram53_run (by decide +kernel)

def box11439_13_gram49 : Tree 12 := .split 1 0x93a8 3 5 (-49567400658333) box11439_13_gram50 box11439_13_gram53
private theorem box11439_13_gram49_checked : box11439_13_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram49_run box11439_13_gram49_left_eq box11439_13_gram49_right_eq box11439_13_gram50_checked box11439_13_gram53_checked

private theorem box11439_13_gram54_run : box11439_13_gram48_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram48_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram48_right

private def box11439_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram48_right 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram54_left : Option (Grid 12) := box11439_13_gram54_leftRows.map Grid.ofRows
private theorem box11439_13_gram54_left_eq : splitChild? row11439Orientation.signs box11439_13_gram48_right 0 0 3 5 (-49567400658333) false = box11439_13_gram54_left := by decide +kernel

private def box11439_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram48_right 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram54_right : Option (Grid 12) := box11439_13_gram54_rightRows.map Grid.ofRows
private theorem box11439_13_gram54_right_eq : splitChild? row11439Orientation.signs box11439_13_gram48_right 0 0 3 5 (-49567400658333) true = box11439_13_gram54_right := by decide +kernel

private def box11439_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram54_left.bind (run row11439Orientation.signs 32 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172215021303210518381722130321021505183817240314350823021303210215021305183a07332708170708380738753a052a27676a582a585a3a75342537053))).map Grid.toRows)
private def box11439_13_gram55_run0 : Option (Grid 12) := box11439_13_gram55_run0Rows.map Grid.ofRows
private theorem box11439_13_gram55_run0_eq : (box11439_13_gram54_left.bind (run row11439Orientation.signs 32 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172215021303210518381722130321021505183817240314350823021303210215021305183a07332708170708380738753a052a27676a582a585a3a75342537053)) = box11439_13_gram55_run0 := by decide +kernel

private def box11439_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram55_run0.bind (run row11439Orientation.signs 18 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172))).map Grid.toRows)
private def box11439_13_gram55_run32 : Option (Grid 12) := box11439_13_gram55_run32Rows.map Grid.ofRows
private theorem box11439_13_gram55_run32_eq : (box11439_13_gram55_run0.bind (run row11439Orientation.signs 18 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172)) = box11439_13_gram55_run32 := by decide +kernel

private theorem box11439_13_gram55_run : box11439_13_gram54_left.bind (run row11439Orientation.signs 50 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172215021303210518381722130321021505183817240314350823021303210215021305183a07332708170708380738753a052a27676a582a585a3a75342537053) = box11439_13_gram55_run32 :=
  run_from_eq row11439Orientation.signs 32 18 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172215021303210518381722130321021505183817240314350823021303210215021305183a07332708170708380738753a052a27676a582a585a3a75342537053 box11439_13_gram55_run0_eq (box11439_13_gram55_run32_eq)

private def box11439_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram55_run32 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram55_left : Option (Grid 12) := box11439_13_gram55_leftRows.map Grid.ofRows
private theorem box11439_13_gram55_left_eq : splitChild? row11439Orientation.signs box11439_13_gram55_run32 0 0 0 5 (92276533657368) false = box11439_13_gram55_left := by decide +kernel

private def box11439_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram55_run32 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram55_right : Option (Grid 12) := box11439_13_gram55_rightRows.map Grid.ofRows
private theorem box11439_13_gram55_right_eq : splitChild? row11439Orientation.signs box11439_13_gram55_run32 0 0 0 5 (92276533657368) true = box11439_13_gram55_right := by decide +kernel

private def box11439_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram55_left.bind (run row11439Orientation.signs 5 0x312032a5a25332502150))).map Grid.toRows)
private def box11439_13_gram56_run0 : Option (Grid 12) := box11439_13_gram56_run0Rows.map Grid.ofRows
private theorem box11439_13_gram56_run0_eq : (box11439_13_gram55_left.bind (run row11439Orientation.signs 5 0x312032a5a25332502150)) = box11439_13_gram56_run0 := by decide +kernel

private theorem box11439_13_gram56_run : box11439_13_gram55_left.bind (run row11439Orientation.signs 5 0x312032a5a25332502150) = box11439_13_gram56_run0 :=
  box11439_13_gram56_run0_eq

def box11439_13_gram56 : Tree 12 := .close 5 0x312032a5a25332502150
private theorem box11439_13_gram56_checked : box11439_13_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram56_run (by decide +kernel)

private def box11439_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram55_right.bind (run row11439Orientation.signs 28 0xa430432032a5a053a043a05240a1a241432142503250215021303210a18351834053a052a271403143214350425081502150513021303210))).map Grid.toRows)
private def box11439_13_gram57_run0 : Option (Grid 12) := box11439_13_gram57_run0Rows.map Grid.ofRows
private theorem box11439_13_gram57_run0_eq : (box11439_13_gram55_right.bind (run row11439Orientation.signs 28 0xa430432032a5a053a043a05240a1a241432142503250215021303210a18351834053a052a271403143214350425081502150513021303210)) = box11439_13_gram57_run0 := by decide +kernel

private theorem box11439_13_gram57_run : box11439_13_gram55_right.bind (run row11439Orientation.signs 28 0xa430432032a5a053a043a05240a1a241432142503250215021303210a18351834053a052a271403143214350425081502150513021303210) = box11439_13_gram57_run0 :=
  box11439_13_gram57_run0_eq

def box11439_13_gram57 : Tree 12 := .close 28 0xa430432032a5a053a043a05240a1a241432142503250215021303210a18351834053a052a271403143214350425081502150513021303210
private theorem box11439_13_gram57_checked : box11439_13_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram57_run (by decide +kernel)

def box11439_13_gram55 : Tree 12 := .split 50 0xa1835183817240a121303210a18381722150213032105183817221502130321051838172215021303210518381722130321021505183817240314350823021303210215021305183a07332708170708380738753a052a27676a582a585a3a75342537053 0 5 (92276533657368) box11439_13_gram56 box11439_13_gram57
private theorem box11439_13_gram55_checked : box11439_13_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram55_run box11439_13_gram55_left_eq box11439_13_gram55_right_eq box11439_13_gram56_checked box11439_13_gram57_checked

private def box11439_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram54_right.bind (run row11439Orientation.signs 23 0x10a3a183a0538172a152a05251325021213053205120321032a5a253823021303210a27682a585a3a75321505130))).map Grid.toRows)
private def box11439_13_gram58_run0 : Option (Grid 12) := box11439_13_gram58_run0Rows.map Grid.ofRows
private theorem box11439_13_gram58_run0_eq : (box11439_13_gram54_right.bind (run row11439Orientation.signs 23 0x10a3a183a0538172a152a05251325021213053205120321032a5a253823021303210a27682a585a3a75321505130)) = box11439_13_gram58_run0 := by decide +kernel

private theorem box11439_13_gram58_run : box11439_13_gram54_right.bind (run row11439Orientation.signs 23 0x10a3a183a0538172a152a05251325021213053205120321032a5a253823021303210a27682a585a3a75321505130) = box11439_13_gram58_run0 :=
  box11439_13_gram58_run0_eq

def box11439_13_gram58 : Tree 12 := .close 23 0x10a3a183a0538172a152a05251325021213053205120321032a5a253823021303210a27682a585a3a75321505130
private theorem box11439_13_gram58_checked : box11439_13_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram58_run (by decide +kernel)

def box11439_13_gram54 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram55 box11439_13_gram58
private theorem box11439_13_gram54_checked : box11439_13_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram54_run box11439_13_gram54_left_eq box11439_13_gram54_right_eq box11439_13_gram55_checked box11439_13_gram58_checked

def box11439_13_gram48 : Tree 12 := .split 0 0x0 3 10 (-140980850685607) box11439_13_gram49 box11439_13_gram54
private theorem box11439_13_gram48_checked : box11439_13_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram48_run box11439_13_gram48_left_eq box11439_13_gram48_right_eq box11439_13_gram49_checked box11439_13_gram54_checked

def box11439_13_gram46 : Tree 12 := .split 0 0x0 0 5 (70745119805688) box11439_13_gram47 box11439_13_gram48
private theorem box11439_13_gram46_checked : box11439_13_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram46_run box11439_13_gram46_left_eq box11439_13_gram46_right_eq box11439_13_gram47_checked box11439_13_gram48_checked

def box11439_13_gram32 : Tree 12 := .split 0 0x0 3 5 (-71452509214338) box11439_13_gram33 box11439_13_gram46
theorem box11439_13_gram32_checked : box11439_13_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram32_run box11439_13_gram32_left_eq box11439_13_gram32_right_eq box11439_13_gram33_checked box11439_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
