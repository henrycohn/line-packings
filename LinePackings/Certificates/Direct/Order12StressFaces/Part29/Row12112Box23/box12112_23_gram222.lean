module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram222_run : box12112_23_gram221_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram221_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram221_left

private def box12112_23_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_left 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram222_left : Option (Grid 12) := box12112_23_gram222_leftRows.map Grid.ofRows
private theorem box12112_23_gram222_left_eq : splitChild? row12112Orientation.signs box12112_23_gram221_left 0 0 2 3 (38978760866757) false = box12112_23_gram222_left := by decide +kernel

private def box12112_23_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_left 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram222_right : Option (Grid 12) := box12112_23_gram222_rightRows.map Grid.ofRows
private theorem box12112_23_gram222_right_eq : splitChild? row12112Orientation.signs box12112_23_gram221_left 0 0 2 3 (38978760866757) true = box12112_23_gram222_right := by decide +kernel

private def box12112_23_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram222_left.bind (run row12112Orientation.signs 5 0x76837283865265322130))).map Grid.toRows)
private def box12112_23_gram223_run0 : Option (Grid 12) := box12112_23_gram223_run0Rows.map Grid.ofRows
private theorem box12112_23_gram223_run0_eq : (box12112_23_gram222_left.bind (run row12112Orientation.signs 5 0x76837283865265322130)) = box12112_23_gram223_run0 := by decide +kernel

private theorem box12112_23_gram223_run : box12112_23_gram222_left.bind (run row12112Orientation.signs 5 0x76837283865265322130) = box12112_23_gram223_run0 :=
  box12112_23_gram223_run0_eq

private def box12112_23_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram223_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram223_left : Option (Grid 12) := box12112_23_gram223_leftRows.map Grid.ofRows
private theorem box12112_23_gram223_left_eq : splitChild? row12112Orientation.signs box12112_23_gram223_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram223_left := by decide +kernel

private def box12112_23_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram223_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram223_right : Option (Grid 12) := box12112_23_gram223_rightRows.map Grid.ofRows
private theorem box12112_23_gram223_right_eq : splitChild? row12112Orientation.signs box12112_23_gram223_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram223_right := by decide +kernel

private def box12112_23_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram223_left.bind (run row12112Orientation.signs 3 0x756376326132))).map Grid.toRows)
private def box12112_23_gram224_run0 : Option (Grid 12) := box12112_23_gram224_run0Rows.map Grid.ofRows
private theorem box12112_23_gram224_run0_eq : (box12112_23_gram223_left.bind (run row12112Orientation.signs 3 0x756376326132)) = box12112_23_gram224_run0 := by decide +kernel

private theorem box12112_23_gram224_run : box12112_23_gram223_left.bind (run row12112Orientation.signs 3 0x756376326132) = box12112_23_gram224_run0 :=
  box12112_23_gram224_run0_eq

private def box12112_23_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram224_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram224_left : Option (Grid 12) := box12112_23_gram224_leftRows.map Grid.ofRows
private theorem box12112_23_gram224_left_eq : splitChild? row12112Orientation.signs box12112_23_gram224_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram224_left := by decide +kernel

private def box12112_23_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram224_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram224_right : Option (Grid 12) := box12112_23_gram224_rightRows.map Grid.ofRows
private theorem box12112_23_gram224_right_eq : splitChild? row12112Orientation.signs box12112_23_gram224_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram224_right := by decide +kernel

private def box12112_23_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_23_gram225_run0 : Option (Grid 12) := box12112_23_gram225_run0Rows.map Grid.ofRows
private theorem box12112_23_gram225_run0_eq : (box12112_23_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_23_gram225_run0 := by decide +kernel

private theorem box12112_23_gram225_run : box12112_23_gram224_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_23_gram225_run0 :=
  box12112_23_gram225_run0_eq

private def box12112_23_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram225_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram225_left : Option (Grid 12) := box12112_23_gram225_leftRows.map Grid.ofRows
private theorem box12112_23_gram225_left_eq : splitChild? row12112Orientation.signs box12112_23_gram225_run0 0 0 2 3 (32510292184609) false = box12112_23_gram225_left := by decide +kernel

private def box12112_23_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram225_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram225_right : Option (Grid 12) := box12112_23_gram225_rightRows.map Grid.ofRows
private theorem box12112_23_gram225_right_eq : splitChild? row12112Orientation.signs box12112_23_gram225_run0 0 0 2 3 (32510292184609) true = box12112_23_gram225_right := by decide +kernel

private def box12112_23_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram225_left.bind (run row12112Orientation.signs 8 0xb37676327132b1657283865265322130))).map Grid.toRows)
private def box12112_23_gram226_run0 : Option (Grid 12) := box12112_23_gram226_run0Rows.map Grid.ofRows
private theorem box12112_23_gram226_run0_eq : (box12112_23_gram225_left.bind (run row12112Orientation.signs 8 0xb37676327132b1657283865265322130)) = box12112_23_gram226_run0 := by decide +kernel

private theorem box12112_23_gram226_run : box12112_23_gram225_left.bind (run row12112Orientation.signs 8 0xb37676327132b1657283865265322130) = box12112_23_gram226_run0 :=
  box12112_23_gram226_run0_eq

private def box12112_23_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram226_run0 0 0 3 6 (-22584324645244) false).map Grid.toRows)
private def box12112_23_gram226_left : Option (Grid 12) := box12112_23_gram226_leftRows.map Grid.ofRows
private theorem box12112_23_gram226_left_eq : splitChild? row12112Orientation.signs box12112_23_gram226_run0 0 0 3 6 (-22584324645244) false = box12112_23_gram226_left := by decide +kernel

private def box12112_23_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram226_run0 0 0 3 6 (-22584324645244) true).map Grid.toRows)
private def box12112_23_gram226_right : Option (Grid 12) := box12112_23_gram226_rightRows.map Grid.ofRows
private theorem box12112_23_gram226_right_eq : splitChild? row12112Orientation.signs box12112_23_gram226_run0 0 0 3 6 (-22584324645244) true = box12112_23_gram226_right := by decide +kernel

private def box12112_23_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram226_left.bind (run row12112Orientation.signs 29 0xb132b263b063b372b263b372b263b372b263b372b263b372b263b372b263b372a051a194b263b3729172a0529286b26351635062863261326032))).map Grid.toRows)
private def box12112_23_gram227_run0 : Option (Grid 12) := box12112_23_gram227_run0Rows.map Grid.ofRows
private theorem box12112_23_gram227_run0_eq : (box12112_23_gram226_left.bind (run row12112Orientation.signs 29 0xb132b263b063b372b263b372b263b372b263b372b263b372b263b372b263b372a051a194b263b3729172a0529286b26351635062863261326032)) = box12112_23_gram227_run0 := by decide +kernel

private theorem box12112_23_gram227_run : box12112_23_gram226_left.bind (run row12112Orientation.signs 29 0xb132b263b063b372b263b372b263b372b263b372b263b372b263b372b263b372a051a194b263b3729172a0529286b26351635062863261326032) = box12112_23_gram227_run0 :=
  box12112_23_gram227_run0_eq

private def box12112_23_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram227_run0 0 0 2 8 (-156983188563170) false).map Grid.toRows)
private def box12112_23_gram227_left : Option (Grid 12) := box12112_23_gram227_leftRows.map Grid.ofRows
private theorem box12112_23_gram227_left_eq : splitChild? row12112Orientation.signs box12112_23_gram227_run0 0 0 2 8 (-156983188563170) false = box12112_23_gram227_left := by decide +kernel

private def box12112_23_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram227_run0 0 0 2 8 (-156983188563170) true).map Grid.toRows)
private def box12112_23_gram227_right : Option (Grid 12) := box12112_23_gram227_rightRows.map Grid.ofRows
private theorem box12112_23_gram227_right_eq : splitChild? row12112Orientation.signs box12112_23_gram227_run0 0 0 2 8 (-156983188563170) true = box12112_23_gram227_right := by decide +kernel

private def box12112_23_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram227_left.bind (run row12112Orientation.signs 32 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b26381635163b063b3726532a051a150a0b861979176a8b576837283b563516353825082b83286328032))).map Grid.toRows)
private def box12112_23_gram228_run0 : Option (Grid 12) := box12112_23_gram228_run0Rows.map Grid.ofRows
private theorem box12112_23_gram228_run0_eq : (box12112_23_gram227_left.bind (run row12112Orientation.signs 32 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b26381635163b063b3726532a051a150a0b861979176a8b576837283b563516353825082b83286328032)) = box12112_23_gram228_run0 := by decide +kernel

private def box12112_23_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram228_run0.bind (run row12112Orientation.signs 1 0xb152))).map Grid.toRows)
private def box12112_23_gram228_run32 : Option (Grid 12) := box12112_23_gram228_run32Rows.map Grid.ofRows
private theorem box12112_23_gram228_run32_eq : (box12112_23_gram228_run0.bind (run row12112Orientation.signs 1 0xb152)) = box12112_23_gram228_run32 := by decide +kernel

private theorem box12112_23_gram228_run : box12112_23_gram227_left.bind (run row12112Orientation.signs 33 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b26381635163b063b3726532a051a150a0b861979176a8b576837283b563516353825082b83286328032) = box12112_23_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b26381635163b063b3726532a051a150a0b861979176a8b576837283b563516353825082b83286328032 box12112_23_gram228_run0_eq (box12112_23_gram228_run32_eq)

def box12112_23_gram228 : Tree 12 := .close 33 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b26381635163b063b3726532a051a150a0b861979176a8b576837283b563516353825082b83286328032
private theorem box12112_23_gram228_checked : box12112_23_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram228_run (by decide +kernel)

private def box12112_23_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram227_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265327132928672835382))).map Grid.toRows)
private def box12112_23_gram229_run0 : Option (Grid 12) := box12112_23_gram229_run0Rows.map Grid.ofRows
private theorem box12112_23_gram229_run0_eq : (box12112_23_gram227_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265327132928672835382)) = box12112_23_gram229_run0 := by decide +kernel

private theorem box12112_23_gram229_run : box12112_23_gram227_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265327132928672835382) = box12112_23_gram229_run0 :=
  box12112_23_gram229_run0_eq

def box12112_23_gram229 : Tree 12 := .close 12 0xb1a5a194b563b1635163b372917265327132928672835382
private theorem box12112_23_gram229_checked : box12112_23_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram229_run (by decide +kernel)

def box12112_23_gram227 : Tree 12 := .split 29 0xb132b263b063b372b263b372b263b372b263b372b263b372b263b372b263b372a051a194b263b3729172a0529286b26351635062863261326032 2 8 (-156983188563170) box12112_23_gram228 box12112_23_gram229
private theorem box12112_23_gram227_checked : box12112_23_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram227_run box12112_23_gram227_left_eq box12112_23_gram227_right_eq box12112_23_gram228_checked box12112_23_gram229_checked

private def box12112_23_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram226_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372a052b263506261326032))).map Grid.toRows)
private def box12112_23_gram230_run0 : Option (Grid 12) := box12112_23_gram230_run0Rows.map Grid.ofRows
private theorem box12112_23_gram230_run0_eq : (box12112_23_gram226_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372a052b263506261326032)) = box12112_23_gram230_run0 := by decide +kernel

private theorem box12112_23_gram230_run : box12112_23_gram226_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372a052b263506261326032) = box12112_23_gram230_run0 :=
  box12112_23_gram230_run0_eq

private def box12112_23_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram230_run0 0 0 2 8 (-156983188563170) false).map Grid.toRows)
private def box12112_23_gram230_left : Option (Grid 12) := box12112_23_gram230_leftRows.map Grid.ofRows
private theorem box12112_23_gram230_left_eq : splitChild? row12112Orientation.signs box12112_23_gram230_run0 0 0 2 8 (-156983188563170) false = box12112_23_gram230_left := by decide +kernel

private def box12112_23_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram230_run0 0 0 2 8 (-156983188563170) true).map Grid.toRows)
private def box12112_23_gram230_right : Option (Grid 12) := box12112_23_gram230_rightRows.map Grid.ofRows
private theorem box12112_23_gram230_right_eq : splitChild? row12112Orientation.signs box12112_23_gram230_run0 0 0 2 8 (-156983188563170) true = box12112_23_gram230_right := by decide +kernel

private def box12112_23_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram230_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b5635163b1729172b8326532a150a0b89286a8b5b56381635163b06353825082b372b83286328032))).map Grid.toRows)
private def box12112_23_gram231_run0 : Option (Grid 12) := box12112_23_gram231_run0Rows.map Grid.ofRows
private theorem box12112_23_gram231_run0_eq : (box12112_23_gram230_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b5635163b1729172b8326532a150a0b89286a8b5b56381635163b06353825082b372b83286328032)) = box12112_23_gram231_run0 := by decide +kernel

private theorem box12112_23_gram231_run : box12112_23_gram230_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b5635163b1729172b8326532a150a0b89286a8b5b56381635163b06353825082b372b83286328032) = box12112_23_gram231_run0 :=
  box12112_23_gram231_run0_eq

def box12112_23_gram231 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5a194b5635163b1729172b8326532a150a0b89286a8b5b56381635163b06353825082b372b83286328032
private theorem box12112_23_gram231_checked : box12112_23_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram231_run (by decide +kernel)

private def box12112_23_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram230_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635163b372b172917265329286728353828632))).map Grid.toRows)
private def box12112_23_gram232_run0 : Option (Grid 12) := box12112_23_gram232_run0Rows.map Grid.ofRows
private theorem box12112_23_gram232_run0_eq : (box12112_23_gram230_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635163b372b172917265329286728353828632)) = box12112_23_gram232_run0 := by decide +kernel

private theorem box12112_23_gram232_run : box12112_23_gram230_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5635163b372b172917265329286728353828632) = box12112_23_gram232_run0 :=
  box12112_23_gram232_run0_eq

def box12112_23_gram232 : Tree 12 := .close 12 0xb1a5a194b5635163b372b172917265329286728353828632
private theorem box12112_23_gram232_checked : box12112_23_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram232_run (by decide +kernel)

def box12112_23_gram230 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372a052b263506261326032 2 8 (-156983188563170) box12112_23_gram231 box12112_23_gram232
private theorem box12112_23_gram230_checked : box12112_23_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram230_run box12112_23_gram230_left_eq box12112_23_gram230_right_eq box12112_23_gram231_checked box12112_23_gram232_checked

def box12112_23_gram226 : Tree 12 := .split 8 0xb37676327132b1657283865265322130 3 6 (-22584324645244) box12112_23_gram227 box12112_23_gram230
private theorem box12112_23_gram226_checked : box12112_23_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram226_run box12112_23_gram226_left_eq box12112_23_gram226_right_eq box12112_23_gram227_checked box12112_23_gram230_checked

private def box12112_23_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram225_right.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271907190318196928691839362815286328132613251327032603292712130))).map Grid.toRows)
private def box12112_23_gram233_run0 : Option (Grid 12) := box12112_23_gram233_run0Rows.map Grid.ofRows
private theorem box12112_23_gram233_run0_eq : (box12112_23_gram225_right.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271907190318196928691839362815286328132613251327032603292712130)) = box12112_23_gram233_run0 := by decide +kernel

private theorem box12112_23_gram233_run : box12112_23_gram225_right.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271907190318196928691839362815286328132613251327032603292712130) = box12112_23_gram233_run0 :=
  box12112_23_gram233_run0_eq

def box12112_23_gram233 : Tree 12 := .close 25 0x6194649164818490918393629062408184919271907190318196928691839362815286328132613251327032603292712130
private theorem box12112_23_gram233_checked : box12112_23_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram233_run (by decide +kernel)

def box12112_23_gram225 : Tree 12 := .split 4 0x7285753272835082 2 3 (32510292184609) box12112_23_gram226 box12112_23_gram233
private theorem box12112_23_gram225_checked : box12112_23_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram225_run box12112_23_gram225_left_eq box12112_23_gram225_right_eq box12112_23_gram226_checked box12112_23_gram233_checked

private def box12112_23_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram224_right.bind (run row12112Orientation.signs 27 0xa8b5a285b873b372b832b532b263b372b263b372b263b372b263b372b263b163b372917271329286b276768372838163538250828632))).map Grid.toRows)
private def box12112_23_gram234_run0 : Option (Grid 12) := box12112_23_gram234_run0Rows.map Grid.ofRows
private theorem box12112_23_gram234_run0_eq : (box12112_23_gram224_right.bind (run row12112Orientation.signs 27 0xa8b5a285b873b372b832b532b263b372b263b372b263b372b263b372b263b163b372917271329286b276768372838163538250828632)) = box12112_23_gram234_run0 := by decide +kernel

private theorem box12112_23_gram234_run : box12112_23_gram224_right.bind (run row12112Orientation.signs 27 0xa8b5a285b873b372b832b532b263b372b263b372b263b372b263b372b263b163b372917271329286b276768372838163538250828632) = box12112_23_gram234_run0 :=
  box12112_23_gram234_run0_eq

private def box12112_23_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram234_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram234_left : Option (Grid 12) := box12112_23_gram234_leftRows.map Grid.ofRows
private theorem box12112_23_gram234_left_eq : splitChild? row12112Orientation.signs box12112_23_gram234_run0 0 0 2 3 (32510292184609) false = box12112_23_gram234_left := by decide +kernel

private def box12112_23_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram234_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram234_right : Option (Grid 12) := box12112_23_gram234_rightRows.map Grid.ofRows
private theorem box12112_23_gram234_right_eq : splitChild? row12112Orientation.signs box12112_23_gram234_run0 0 0 2 3 (32510292184609) true = box12112_23_gram234_right := by decide +kernel

private def box12112_23_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram234_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b263538281322130))).map Grid.toRows)
private def box12112_23_gram235_run0 : Option (Grid 12) := box12112_23_gram235_run0Rows.map Grid.ofRows
private theorem box12112_23_gram235_run0_eq : (box12112_23_gram234_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b263538281322130)) = box12112_23_gram235_run0 := by decide +kernel

private theorem box12112_23_gram235_run : box12112_23_gram234_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b263538281322130) = box12112_23_gram235_run0 :=
  box12112_23_gram235_run0_eq

def box12112_23_gram235 : Tree 12 := .close 19 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b263538281322130
private theorem box12112_23_gram235_checked : box12112_23_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram235_run (by decide +kernel)

private def box12112_23_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram234_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a19491838073b563b0635382a18293625062b832b5326532b132813251327032603292712130))).map Grid.toRows)
private def box12112_23_gram236_run0 : Option (Grid 12) := box12112_23_gram236_run0Rows.map Grid.ofRows
private theorem box12112_23_gram236_run0_eq : (box12112_23_gram234_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a19491838073b563b0635382a18293625062b832b5326532b132813251327032603292712130)) = box12112_23_gram236_run0 := by decide +kernel

private theorem box12112_23_gram236_run : box12112_23_gram234_right.bind (run row12112Orientation.signs 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a19491838073b563b0635382a18293625062b832b5326532b132813251327032603292712130) = box12112_23_gram236_run0 :=
  box12112_23_gram236_run0_eq

def box12112_23_gram236 : Tree 12 := .close 28 0xa152a2b1a251a15051baa0b8a0b6a8b5b1a5a19491838073b563b0635382a18293625062b832b5326532b132813251327032603292712130
private theorem box12112_23_gram236_checked : box12112_23_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram236_run (by decide +kernel)

def box12112_23_gram234 : Tree 12 := .split 27 0xa8b5a285b873b372b832b532b263b372b263b372b263b372b263b372b263b163b372917271329286b276768372838163538250828632 2 3 (32510292184609) box12112_23_gram235 box12112_23_gram236
private theorem box12112_23_gram234_checked : box12112_23_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram234_run box12112_23_gram234_left_eq box12112_23_gram234_right_eq box12112_23_gram235_checked box12112_23_gram236_checked

def box12112_23_gram224 : Tree 12 := .split 3 0x756376326132 2 8 (-151290085734444) box12112_23_gram225 box12112_23_gram234
private theorem box12112_23_gram224_checked : box12112_23_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram224_run box12112_23_gram224_left_eq box12112_23_gram224_right_eq box12112_23_gram225_checked box12112_23_gram234_checked

private def box12112_23_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram223_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_23_gram237_run0 : Option (Grid 12) := box12112_23_gram237_run0Rows.map Grid.ofRows
private theorem box12112_23_gram237_run0_eq : (box12112_23_gram223_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_23_gram237_run0 := by decide +kernel

private theorem box12112_23_gram237_run : box12112_23_gram223_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_23_gram237_run0 :=
  box12112_23_gram237_run0_eq

private def box12112_23_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram237_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram237_left : Option (Grid 12) := box12112_23_gram237_leftRows.map Grid.ofRows
private theorem box12112_23_gram237_left_eq : splitChild? row12112Orientation.signs box12112_23_gram237_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram237_left := by decide +kernel

private def box12112_23_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram237_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram237_right : Option (Grid 12) := box12112_23_gram237_rightRows.map Grid.ofRows
private theorem box12112_23_gram237_right_eq : splitChild? row12112Orientation.signs box12112_23_gram237_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram237_right := by decide +kernel

private def box12112_23_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram237_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_23_gram238_run0 : Option (Grid 12) := box12112_23_gram238_run0Rows.map Grid.ofRows
private theorem box12112_23_gram238_run0_eq : (box12112_23_gram237_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_23_gram238_run0 := by decide +kernel

private theorem box12112_23_gram238_run : box12112_23_gram237_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_23_gram238_run0 :=
  box12112_23_gram238_run0_eq

private def box12112_23_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram238_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram238_left : Option (Grid 12) := box12112_23_gram238_leftRows.map Grid.ofRows
private theorem box12112_23_gram238_left_eq : splitChild? row12112Orientation.signs box12112_23_gram238_run0 0 0 2 3 (32510292184609) false = box12112_23_gram238_left := by decide +kernel

private def box12112_23_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram238_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram238_right : Option (Grid 12) := box12112_23_gram238_rightRows.map Grid.ofRows
private theorem box12112_23_gram238_right_eq : splitChild? row12112Orientation.signs box12112_23_gram238_run0 0 0 2 3 (32510292184609) true = box12112_23_gram238_right := by decide +kernel

private def box12112_23_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram238_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab4324251431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372b263b372917271324210b276728381635163863276326532613251322130))).map Grid.toRows)
private def box12112_23_gram239_run0 : Option (Grid 12) := box12112_23_gram239_run0Rows.map Grid.ofRows
private theorem box12112_23_gram239_run0_eq : (box12112_23_gram238_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab4324251431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372b263b372917271324210b276728381635163863276326532613251322130)) = box12112_23_gram239_run0 := by decide +kernel

private def box12112_23_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram239_run0.bind (run row12112Orientation.signs 18 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab432))).map Grid.toRows)
private def box12112_23_gram239_run32 : Option (Grid 12) := box12112_23_gram239_run32Rows.map Grid.ofRows
private theorem box12112_23_gram239_run32_eq : (box12112_23_gram239_run0.bind (run row12112Orientation.signs 18 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab432)) = box12112_23_gram239_run32 := by decide +kernel

private theorem box12112_23_gram239_run : box12112_23_gram238_left.bind (run row12112Orientation.signs 50 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab4324251431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372b263b372917271324210b276728381635163863276326532613251322130) = box12112_23_gram239_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab4324251431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372b263b372917271324210b276728381635163863276326532613251322130 box12112_23_gram239_run0_eq (box12112_23_gram239_run32_eq)

def box12112_23_gram239 : Tree 12 := .close 50 0x81966194917474b2b4327432743164314231431043b24251405154bab432425154bab4324251431054bab563b263b372405154bab563b263b372b263b372b263b372b263b372b263b372917271324210b276728381635163863276326532613251322130
private theorem box12112_23_gram239_checked : box12112_23_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram239_run (by decide +kernel)

private def box12112_23_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram238_right.bind (run row12112Orientation.signs 32 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491b37672859183936290627632753292719071a251819692867285a194728391839362906286528152863275326532813271326132513280327032603292712130))).map Grid.toRows)
private def box12112_23_gram240_run0 : Option (Grid 12) := box12112_23_gram240_run0Rows.map Grid.ofRows
private theorem box12112_23_gram240_run0_eq : (box12112_23_gram238_right.bind (run row12112Orientation.signs 32 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491b37672859183936290627632753292719071a251819692867285a194728391839362906286528152863275326532813271326132513280327032603292712130)) = box12112_23_gram240_run0 := by decide +kernel

private def box12112_23_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram240_run0.bind (run row12112Orientation.signs 25 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491))).map Grid.toRows)
private def box12112_23_gram240_run32 : Option (Grid 12) := box12112_23_gram240_run32Rows.map Grid.ofRows
private theorem box12112_23_gram240_run32_eq : (box12112_23_gram240_run0.bind (run row12112Orientation.signs 25 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491)) = box12112_23_gram240_run32 := by decide +kernel

private theorem box12112_23_gram240_run : box12112_23_gram238_right.bind (run row12112Orientation.signs 57 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491b37672859183936290627632753292719071a251819692867285a194728391839362906286528152863275326532813271326132513280327032603292712130) = box12112_23_gram240_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491b37672859183936290627632753292719071a251819692867285a194728391839362906286528152863275326532813271326132513280327032603292712130 box12112_23_gram240_run0_eq (box12112_23_gram240_run32_eq)

def box12112_23_gram240 : Tree 12 := .close 57 0xb263b243b3724372b3424271432174bab2634263b372b432713242814361a7218490648043104210b263b3724081b2638491b37672859183936290627632753292719071a251819692867285a194728391839362906286528152863275326532813271326132513280327032603292712130
private theorem box12112_23_gram240_checked : box12112_23_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram240_run (by decide +kernel)

def box12112_23_gram238 : Tree 12 := .split 4 0x7285753272835082 2 3 (32510292184609) box12112_23_gram239 box12112_23_gram240
private theorem box12112_23_gram238_checked : box12112_23_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram238_run box12112_23_gram238_left_eq box12112_23_gram238_right_eq box12112_23_gram239_checked box12112_23_gram240_checked

private def box12112_23_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram237_right.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b372b832a8b5b563b263b372b832b263b163b372b263b372917265327132b27676837283816353828632))).map Grid.toRows)
private def box12112_23_gram241_run0 : Option (Grid 12) := box12112_23_gram241_run0Rows.map Grid.ofRows
private theorem box12112_23_gram241_run0_eq : (box12112_23_gram237_right.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b372b832a8b5b563b263b372b832b263b163b372b263b372917265327132b27676837283816353828632)) = box12112_23_gram241_run0 := by decide +kernel

private theorem box12112_23_gram241_run : box12112_23_gram237_right.bind (run row12112Orientation.signs 25 0xa8b5a285b873b563b372b832a8b5b563b263b372b832b263b163b372b263b372917265327132b27676837283816353828632) = box12112_23_gram241_run0 :=
  box12112_23_gram241_run0_eq

private def box12112_23_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram241_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram241_left : Option (Grid 12) := box12112_23_gram241_leftRows.map Grid.ofRows
private theorem box12112_23_gram241_left_eq : splitChild? row12112Orientation.signs box12112_23_gram241_run0 0 0 2 3 (32510292184609) false = box12112_23_gram241_left := by decide +kernel

private def box12112_23_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram241_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram241_right : Option (Grid 12) := box12112_23_gram241_rightRows.map Grid.ofRows
private theorem box12112_23_gram241_right_eq : splitChild? row12112Orientation.signs box12112_23_gram241_run0 0 0 2 3 (32510292184609) true = box12112_23_gram241_right := by decide +kernel

private def box12112_23_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram241_left.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5a7b5b873b5635163b3727532728353826532b13281322130))).map Grid.toRows)
private def box12112_23_gram242_run0 : Option (Grid 12) := box12112_23_gram242_run0Rows.map Grid.ofRows
private theorem box12112_23_gram242_run0_eq : (box12112_23_gram241_left.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5a7b5b873b5635163b3727532728353826532b13281322130)) = box12112_23_gram242_run0 := by decide +kernel

private theorem box12112_23_gram242_run : box12112_23_gram241_left.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5a7b5b873b5635163b3727532728353826532b13281322130) = box12112_23_gram242_run0 :=
  box12112_23_gram242_run0_eq

def box12112_23_gram242 : Tree 12 := .close 16 0x51baa1b8a187a8b5a7b5b873b5635163b3727532728353826532b13281322130
private theorem box12112_23_gram242_checked : box12112_23_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram242_run (by decide +kernel)

private def box12112_23_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram241_right.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382a18293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram243_run0 : Option (Grid 12) := box12112_23_gram243_run0Rows.map Grid.ofRows
private theorem box12112_23_gram243_run0_eq : (box12112_23_gram241_right.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382a18293626532b1328132513292712130)) = box12112_23_gram243_run0 := by decide +kernel

private theorem box12112_23_gram243_run : box12112_23_gram241_right.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382a18293626532b1328132513292712130) = box12112_23_gram243_run0 :=
  box12112_23_gram243_run0_eq

def box12112_23_gram243 : Tree 12 := .close 14 0x51bab1a5a1949183b5635382a18293626532b1328132513292712130
private theorem box12112_23_gram243_checked : box12112_23_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram243_run (by decide +kernel)

def box12112_23_gram241 : Tree 12 := .split 25 0xa8b5a285b873b563b372b832a8b5b563b263b372b832b263b163b372b263b372917265327132b27676837283816353828632 2 3 (32510292184609) box12112_23_gram242 box12112_23_gram243
private theorem box12112_23_gram241_checked : box12112_23_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram241_run box12112_23_gram241_left_eq box12112_23_gram241_right_eq box12112_23_gram242_checked box12112_23_gram243_checked

def box12112_23_gram237 : Tree 12 := .split 4 0x7563865265326132 2 8 (-151290085734444) box12112_23_gram238 box12112_23_gram241
private theorem box12112_23_gram237_checked : box12112_23_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram237_run box12112_23_gram237_left_eq box12112_23_gram237_right_eq box12112_23_gram238_checked box12112_23_gram241_checked

def box12112_23_gram223 : Tree 12 := .split 5 0x76837283865265322130 3 6 (-16666236474296) box12112_23_gram224 box12112_23_gram237
private theorem box12112_23_gram223_checked : box12112_23_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram223_run box12112_23_gram223_left_eq box12112_23_gram223_right_eq box12112_23_gram224_checked box12112_23_gram237_checked

private def box12112_23_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram222_right.bind (run row12112Orientation.signs 8 0x92717285753275217283726351322130))).map Grid.toRows)
private def box12112_23_gram244_run0 : Option (Grid 12) := box12112_23_gram244_run0Rows.map Grid.ofRows
private theorem box12112_23_gram244_run0_eq : (box12112_23_gram222_right.bind (run row12112Orientation.signs 8 0x92717285753275217283726351322130)) = box12112_23_gram244_run0 := by decide +kernel

private theorem box12112_23_gram244_run : box12112_23_gram222_right.bind (run row12112Orientation.signs 8 0x92717285753275217283726351322130) = box12112_23_gram244_run0 :=
  box12112_23_gram244_run0_eq

private def box12112_23_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram244_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram244_left : Option (Grid 12) := box12112_23_gram244_leftRows.map Grid.ofRows
private theorem box12112_23_gram244_left_eq : splitChild? row12112Orientation.signs box12112_23_gram244_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram244_left := by decide +kernel

private def box12112_23_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram244_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram244_right : Option (Grid 12) := box12112_23_gram244_rightRows.map Grid.ofRows
private theorem box12112_23_gram244_right_eq : splitChild? row12112Orientation.signs box12112_23_gram244_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram244_right := by decide +kernel

private def box12112_23_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram244_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032))).map Grid.toRows)
private def box12112_23_gram245_run0 : Option (Grid 12) := box12112_23_gram245_run0Rows.map Grid.ofRows
private theorem box12112_23_gram245_run0_eq : (box12112_23_gram244_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032)) = box12112_23_gram245_run0 := by decide +kernel

private theorem box12112_23_gram245_run : box12112_23_gram244_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032) = box12112_23_gram245_run0 :=
  box12112_23_gram245_run0_eq

private def box12112_23_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram245_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram245_left : Option (Grid 12) := box12112_23_gram245_leftRows.map Grid.ofRows
private theorem box12112_23_gram245_left_eq : splitChild? row12112Orientation.signs box12112_23_gram245_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram245_left := by decide +kernel

private def box12112_23_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram245_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram245_right : Option (Grid 12) := box12112_23_gram245_rightRows.map Grid.ofRows
private theorem box12112_23_gram245_right_eq : splitChild? row12112Orientation.signs box12112_23_gram245_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram245_right := by decide +kernel

private def box12112_23_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram245_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_23_gram246_run0 : Option (Grid 12) := box12112_23_gram246_run0Rows.map Grid.ofRows
private theorem box12112_23_gram246_run0_eq : (box12112_23_gram245_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_23_gram246_run0 := by decide +kernel

private theorem box12112_23_gram246_run : box12112_23_gram245_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_23_gram246_run0 :=
  box12112_23_gram246_run0_eq

def box12112_23_gram246 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_23_gram246_checked : box12112_23_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram246_run (by decide +kernel)

private def box12112_23_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram245_right.bind (run row12112Orientation.signs 13 0x9183936271329271728591839362753271329286728586528132))).map Grid.toRows)
private def box12112_23_gram247_run0 : Option (Grid 12) := box12112_23_gram247_run0Rows.map Grid.ofRows
private theorem box12112_23_gram247_run0_eq : (box12112_23_gram245_right.bind (run row12112Orientation.signs 13 0x9183936271329271728591839362753271329286728586528132)) = box12112_23_gram247_run0 := by decide +kernel

private theorem box12112_23_gram247_run : box12112_23_gram245_right.bind (run row12112Orientation.signs 13 0x9183936271329271728591839362753271329286728586528132) = box12112_23_gram247_run0 :=
  box12112_23_gram247_run0_eq

private def box12112_23_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram247_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram247_left : Option (Grid 12) := box12112_23_gram247_leftRows.map Grid.ofRows
private theorem box12112_23_gram247_left_eq : splitChild? row12112Orientation.signs box12112_23_gram247_run0 0 0 2 3 (45447229548904) false = box12112_23_gram247_left := by decide +kernel

private def box12112_23_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram247_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram247_right : Option (Grid 12) := box12112_23_gram247_rightRows.map Grid.ofRows
private theorem box12112_23_gram247_right_eq : splitChild? row12112Orientation.signs box12112_23_gram247_run0 0 0 2 3 (45447229548904) true = box12112_23_gram247_right := by decide +kernel

private def box12112_23_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram247_left.bind (run row12112Orientation.signs 27 0x619464818690648090868692849192719071819692867283918393629062865281528052653281327132613251327032603250322130))).map Grid.toRows)
private def box12112_23_gram248_run0 : Option (Grid 12) := box12112_23_gram248_run0Rows.map Grid.ofRows
private theorem box12112_23_gram248_run0_eq : (box12112_23_gram247_left.bind (run row12112Orientation.signs 27 0x619464818690648090868692849192719071819692867283918393629062865281528052653281327132613251327032603250322130)) = box12112_23_gram248_run0 := by decide +kernel

private theorem box12112_23_gram248_run : box12112_23_gram247_left.bind (run row12112Orientation.signs 27 0x619464818690648090868692849192719071819692867283918393629062865281528052653281327132613251327032603250322130) = box12112_23_gram248_run0 :=
  box12112_23_gram248_run0_eq

def box12112_23_gram248 : Tree 12 := .close 27 0x619464818690648090868692849192719071819692867283918393629062865281528052653281327132613251327032603250322130
private theorem box12112_23_gram248_checked : box12112_23_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram248_run (by decide +kernel)

private def box12112_23_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram247_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_23_gram249_run0 : Option (Grid 12) := box12112_23_gram249_run0Rows.map Grid.ofRows
private theorem box12112_23_gram249_run0_eq : (box12112_23_gram247_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_23_gram249_run0 := by decide +kernel

private theorem box12112_23_gram249_run : box12112_23_gram247_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_23_gram249_run0 :=
  box12112_23_gram249_run0_eq

def box12112_23_gram249 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_23_gram249_checked : box12112_23_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram249_run (by decide +kernel)

def box12112_23_gram247 : Tree 12 := .split 13 0x9183936271329271728591839362753271329286728586528132 2 3 (45447229548904) box12112_23_gram248 box12112_23_gram249
private theorem box12112_23_gram247_checked : box12112_23_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram247_run box12112_23_gram247_left_eq box12112_23_gram247_right_eq box12112_23_gram248_checked box12112_23_gram249_checked

def box12112_23_gram245 : Tree 12 := .split 7 0x8673506393628632653261326032 2 8 (-151290085734444) box12112_23_gram246 box12112_23_gram247
private theorem box12112_23_gram245_checked : box12112_23_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram245_run box12112_23_gram245_left_eq box12112_23_gram245_right_eq box12112_23_gram246_checked box12112_23_gram247_checked

private def box12112_23_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram244_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_23_gram250_run0 : Option (Grid 12) := box12112_23_gram250_run0Rows.map Grid.ofRows
private theorem box12112_23_gram250_run0_eq : (box12112_23_gram244_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_23_gram250_run0 := by decide +kernel

private theorem box12112_23_gram250_run : box12112_23_gram244_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_23_gram250_run0 :=
  box12112_23_gram250_run0_eq

private def box12112_23_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram250_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram250_left : Option (Grid 12) := box12112_23_gram250_leftRows.map Grid.ofRows
private theorem box12112_23_gram250_left_eq : splitChild? row12112Orientation.signs box12112_23_gram250_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram250_left := by decide +kernel

private def box12112_23_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram250_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram250_right : Option (Grid 12) := box12112_23_gram250_rightRows.map Grid.ofRows
private theorem box12112_23_gram250_right_eq : splitChild? row12112Orientation.signs box12112_23_gram250_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram250_right := by decide +kernel

private def box12112_23_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram250_left.bind (run row12112Orientation.signs 16 0x6194648186216198819686929172849192719286728391837183815286328132))).map Grid.toRows)
private def box12112_23_gram251_run0 : Option (Grid 12) := box12112_23_gram251_run0Rows.map Grid.ofRows
private theorem box12112_23_gram251_run0_eq : (box12112_23_gram250_left.bind (run row12112Orientation.signs 16 0x6194648186216198819686929172849192719286728391837183815286328132)) = box12112_23_gram251_run0 := by decide +kernel

private theorem box12112_23_gram251_run : box12112_23_gram250_left.bind (run row12112Orientation.signs 16 0x6194648186216198819686929172849192719286728391837183815286328132) = box12112_23_gram251_run0 :=
  box12112_23_gram251_run0_eq

def box12112_23_gram251 : Tree 12 := .close 16 0x6194648186216198819686929172849192719286728391837183815286328132
private theorem box12112_23_gram251_checked : box12112_23_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram251_run (by decide +kernel)

private def box12112_23_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram250_right.bind (run row12112Orientation.signs 3 0x728575327285))).map Grid.toRows)
private def box12112_23_gram252_run0 : Option (Grid 12) := box12112_23_gram252_run0Rows.map Grid.ofRows
private theorem box12112_23_gram252_run0_eq : (box12112_23_gram250_right.bind (run row12112Orientation.signs 3 0x728575327285)) = box12112_23_gram252_run0 := by decide +kernel

private theorem box12112_23_gram252_run : box12112_23_gram250_right.bind (run row12112Orientation.signs 3 0x728575327285) = box12112_23_gram252_run0 :=
  box12112_23_gram252_run0_eq

private def box12112_23_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram252_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram252_left : Option (Grid 12) := box12112_23_gram252_leftRows.map Grid.ofRows
private theorem box12112_23_gram252_left_eq : splitChild? row12112Orientation.signs box12112_23_gram252_run0 0 0 2 3 (45447229548904) false = box12112_23_gram252_left := by decide +kernel

private def box12112_23_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram252_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram252_right : Option (Grid 12) := box12112_23_gram252_rightRows.map Grid.ofRows
private theorem box12112_23_gram252_right_eq : splitChild? row12112Orientation.signs box12112_23_gram252_run0 0 0 2 3 (45447229548904) true = box12112_23_gram252_right := by decide +kernel

private def box12112_23_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram252_left.bind (run row12112Orientation.signs 28 0x32a5a365a6b3a2b3b263a653a253b372a321a3b7b263b372a371a721b263b3727132a251b276a19472839183936276326532813251322130))).map Grid.toRows)
private def box12112_23_gram253_run0 : Option (Grid 12) := box12112_23_gram253_run0Rows.map Grid.ofRows
private theorem box12112_23_gram253_run0_eq : (box12112_23_gram252_left.bind (run row12112Orientation.signs 28 0x32a5a365a6b3a2b3b263a653a253b372a321a3b7b263b372a371a721b263b3727132a251b276a19472839183936276326532813251322130)) = box12112_23_gram253_run0 := by decide +kernel

private theorem box12112_23_gram253_run : box12112_23_gram252_left.bind (run row12112Orientation.signs 28 0x32a5a365a6b3a2b3b263a653a253b372a321a3b7b263b372a371a721b263b3727132a251b276a19472839183936276326532813251322130) = box12112_23_gram253_run0 :=
  box12112_23_gram253_run0_eq

def box12112_23_gram253 : Tree 12 := .close 28 0x32a5a365a6b3a2b3b263a653a253b372a321a3b7b263b372a371a721b263b3727132a251b276a19472839183936276326532813251322130
private theorem box12112_23_gram253_checked : box12112_23_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram253_run (by decide +kernel)

private def box12112_23_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram252_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691838652815286326532813261322130))).map Grid.toRows)
private def box12112_23_gram254_run0 : Option (Grid 12) := box12112_23_gram254_run0Rows.map Grid.ofRows
private theorem box12112_23_gram254_run0_eq : (box12112_23_gram252_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691838652815286326532813261322130)) = box12112_23_gram254_run0 := by decide +kernel

private theorem box12112_23_gram254_run : box12112_23_gram252_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691838652815286326532813261322130) = box12112_23_gram254_run0 :=
  box12112_23_gram254_run0_eq

def box12112_23_gram254 : Tree 12 := .close 13 0x6198819686916198819691838652815286326532813261322130
private theorem box12112_23_gram254_checked : box12112_23_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram254_run (by decide +kernel)

def box12112_23_gram252 : Tree 12 := .split 3 0x728575327285 2 3 (45447229548904) box12112_23_gram253 box12112_23_gram254
private theorem box12112_23_gram252_checked : box12112_23_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram252_run box12112_23_gram252_left_eq box12112_23_gram252_right_eq box12112_23_gram253_checked box12112_23_gram254_checked

def box12112_23_gram250 : Tree 12 := .split 3 0x867393626132 2 8 (-151290085734444) box12112_23_gram251 box12112_23_gram252
private theorem box12112_23_gram250_checked : box12112_23_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram250_run box12112_23_gram250_left_eq box12112_23_gram250_right_eq box12112_23_gram251_checked box12112_23_gram252_checked

def box12112_23_gram244 : Tree 12 := .split 8 0x92717285753275217283726351322130 3 6 (-16666236474296) box12112_23_gram245 box12112_23_gram250
private theorem box12112_23_gram244_checked : box12112_23_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram244_run box12112_23_gram244_left_eq box12112_23_gram244_right_eq box12112_23_gram245_checked box12112_23_gram250_checked

def box12112_23_gram222 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram223 box12112_23_gram244
theorem box12112_23_gram222_checked : box12112_23_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram222_run box12112_23_gram222_left_eq box12112_23_gram222_right_eq box12112_23_gram223_checked box12112_23_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
