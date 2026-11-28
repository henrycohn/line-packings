module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram148_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894))).map Grid.toRows)
private def box12134_10_gram222_run0 : Option (Grid 12) := box12134_10_gram222_run0Rows.map Grid.ofRows
private theorem box12134_10_gram222_run0_eq : (box12134_10_gram148_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894)) = box12134_10_gram222_run0 := by decide +kernel

private theorem box12134_10_gram222_run : box12134_10_gram148_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894) = box12134_10_gram222_run0 :=
  box12134_10_gram222_run0_eq

private def box12134_10_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram222_run0 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram222_left : Option (Grid 12) := box12134_10_gram222_leftRows.map Grid.ofRows
private theorem box12134_10_gram222_left_eq : splitChild? row12134Orientation.signs box12134_10_gram222_run0 0 0 3 9 (161990188302143) false = box12134_10_gram222_left := by decide +kernel

private def box12134_10_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram222_run0 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram222_right : Option (Grid 12) := box12134_10_gram222_rightRows.map Grid.ofRows
private theorem box12134_10_gram222_right_eq : splitChild? row12134Orientation.signs box12134_10_gram222_run0 0 0 3 9 (161990188302143) true = box12134_10_gram222_right := by decide +kernel

private theorem box12134_10_gram223_run : box12134_10_gram222_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram222_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram222_left

private def box12134_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram222_left 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram223_left : Option (Grid 12) := box12134_10_gram223_leftRows.map Grid.ofRows
private theorem box12134_10_gram223_left_eq : splitChild? row12134Orientation.signs box12134_10_gram222_left 0 0 3 10 (-70267208676881) false = box12134_10_gram223_left := by decide +kernel

private def box12134_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram222_left 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram223_right : Option (Grid 12) := box12134_10_gram223_rightRows.map Grid.ofRows
private theorem box12134_10_gram223_right_eq : splitChild? row12134Orientation.signs box12134_10_gram222_left 0 0 3 10 (-70267208676881) true = box12134_10_gram223_right := by decide +kernel

private theorem box12134_10_gram224_run : box12134_10_gram223_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram223_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram223_left

private def box12134_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram223_left 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram224_left : Option (Grid 12) := box12134_10_gram224_leftRows.map Grid.ofRows
private theorem box12134_10_gram224_left_eq : splitChild? row12134Orientation.signs box12134_10_gram223_left 0 0 9 10 (161990188302143) false = box12134_10_gram224_left := by decide +kernel

private def box12134_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram223_left 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram224_right : Option (Grid 12) := box12134_10_gram224_rightRows.map Grid.ofRows
private theorem box12134_10_gram224_right_eq : splitChild? row12134Orientation.signs box12134_10_gram223_left 0 0 9 10 (161990188302143) true = box12134_10_gram224_right := by decide +kernel

private def box12134_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram224_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram225_run0 : Option (Grid 12) := box12134_10_gram225_run0Rows.map Grid.ofRows
private theorem box12134_10_gram225_run0_eq : (box12134_10_gram224_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram225_run0 := by decide +kernel

private theorem box12134_10_gram225_run : box12134_10_gram224_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram225_run0 :=
  box12134_10_gram225_run0_eq

private def box12134_10_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram225_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram225_left : Option (Grid 12) := box12134_10_gram225_leftRows.map Grid.ofRows
private theorem box12134_10_gram225_left_eq : splitChild? row12134Orientation.signs box12134_10_gram225_run0 0 0 3 9 (139059443395827) false = box12134_10_gram225_left := by decide +kernel

private def box12134_10_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram225_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram225_right : Option (Grid 12) := box12134_10_gram225_rightRows.map Grid.ofRows
private theorem box12134_10_gram225_right_eq : splitChild? row12134Orientation.signs box12134_10_gram225_run0 0 0 3 9 (139059443395827) true = box12134_10_gram225_right := by decide +kernel

private def box12134_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram225_left.bind (run row12134Orientation.signs 4 0x817387a3a8938193))).map Grid.toRows)
private def box12134_10_gram226_run0 : Option (Grid 12) := box12134_10_gram226_run0Rows.map Grid.ofRows
private theorem box12134_10_gram226_run0_eq : (box12134_10_gram225_left.bind (run row12134Orientation.signs 4 0x817387a3a8938193)) = box12134_10_gram226_run0 := by decide +kernel

private theorem box12134_10_gram226_run : box12134_10_gram225_left.bind (run row12134Orientation.signs 4 0x817387a3a8938193) = box12134_10_gram226_run0 :=
  box12134_10_gram226_run0_eq

private def box12134_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram226_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram226_left : Option (Grid 12) := box12134_10_gram226_leftRows.map Grid.ofRows
private theorem box12134_10_gram226_left_eq : splitChild? row12134Orientation.signs box12134_10_gram226_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram226_left := by decide +kernel

private def box12134_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram226_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram226_right : Option (Grid 12) := box12134_10_gram226_rightRows.map Grid.ofRows
private theorem box12134_10_gram226_right_eq : splitChild? row12134Orientation.signs box12134_10_gram226_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram226_right := by decide +kernel

private def box12134_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram226_left.bind (run row12134Orientation.signs 12 0xa041a031403143ba4398a19491838173a0737081847187a3))).map Grid.toRows)
private def box12134_10_gram227_run0 : Option (Grid 12) := box12134_10_gram227_run0Rows.map Grid.ofRows
private theorem box12134_10_gram227_run0_eq : (box12134_10_gram226_left.bind (run row12134Orientation.signs 12 0xa041a031403143ba4398a19491838173a0737081847187a3)) = box12134_10_gram227_run0 := by decide +kernel

private theorem box12134_10_gram227_run : box12134_10_gram226_left.bind (run row12134Orientation.signs 12 0xa041a031403143ba4398a19491838173a0737081847187a3) = box12134_10_gram227_run0 :=
  box12134_10_gram227_run0_eq

def box12134_10_gram227 : Tree 12 := .close 12 0xa041a031403143ba4398a19491838173a0737081847187a3
private theorem box12134_10_gram227_checked : box12134_10_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram226_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram227_run (by decide +kernel)

private def box12134_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram226_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893))).map Grid.toRows)
private def box12134_10_gram228_run0 : Option (Grid 12) := box12134_10_gram228_run0Rows.map Grid.ofRows
private theorem box12134_10_gram228_run0_eq : (box12134_10_gram226_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893)) = box12134_10_gram228_run0 := by decide +kernel

private theorem box12134_10_gram228_run : box12134_10_gram226_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893) = box12134_10_gram228_run0 :=
  box12134_10_gram228_run0_eq

def box12134_10_gram228 : Tree 12 := .close 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893
private theorem box12134_10_gram228_checked : box12134_10_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram226_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram228_run (by decide +kernel)

def box12134_10_gram226 : Tree 12 := .split 4 0x817387a3a8938193 3 10 (-93197953583197) box12134_10_gram227 box12134_10_gram228
private theorem box12134_10_gram226_checked : box12134_10_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram225_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram226_run box12134_10_gram226_left_eq box12134_10_gram226_right_eq box12134_10_gram227_checked box12134_10_gram228_checked

private def box12134_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram225_right.bind (run row12134Orientation.signs 32 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398a0938173a07370818471903187a3918381734031a890439887a3a093a0737081847187319031a89090a38193a09391838173a0737081903187a3a89381939183))).map Grid.toRows)
private def box12134_10_gram229_run0 : Option (Grid 12) := box12134_10_gram229_run0Rows.map Grid.ofRows
private theorem box12134_10_gram229_run0_eq : (box12134_10_gram225_right.bind (run row12134Orientation.signs 32 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398a0938173a07370818471903187a3918381734031a890439887a3a093a0737081847187319031a89090a38193a09391838173a0737081903187a3a89381939183)) = box12134_10_gram229_run0 := by decide +kernel

private def box12134_10_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram229_run0.bind (run row12134Orientation.signs 19 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398))).map Grid.toRows)
private def box12134_10_gram229_run32 : Option (Grid 12) := box12134_10_gram229_run32Rows.map Grid.ofRows
private theorem box12134_10_gram229_run32_eq : (box12134_10_gram229_run0.bind (run row12134Orientation.signs 19 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398)) = box12134_10_gram229_run32 := by decide +kernel

private theorem box12134_10_gram229_run : box12134_10_gram225_right.bind (run row12134Orientation.signs 51 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398a0938173a07370818471903187a3918381734031a890439887a3a093a0737081847187319031a89090a38193a09391838173a0737081903187a3a89381939183) = box12134_10_gram229_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398a0938173a07370818471903187a3918381734031a890439887a3a093a0737081847187319031a89090a38193a09391838173a0737081903187a3a89381939183 box12134_10_gram229_run0_eq (box12134_10_gram229_run32_eq)

def box12134_10_gram229 : Tree 12 := .close 51 0x30a1a390a13090a4a194a09491838173a073708140314310439887a384714031a89043104398a0938173a07370818471903187a3918381734031a890439887a3a093a0737081847187319031a89090a38193a09391838173a0737081903187a3a89381939183
private theorem box12134_10_gram229_checked : box12134_10_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram225_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram229_run (by decide +kernel)

def box12134_10_gram225 : Tree 12 := .split 1 0xb4a9 3 9 (139059443395827) box12134_10_gram226 box12134_10_gram229
private theorem box12134_10_gram225_checked : box12134_10_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram224_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram225_run box12134_10_gram225_left_eq box12134_10_gram225_right_eq box12134_10_gram226_checked box12134_10_gram229_checked

private def box12134_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram224_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893))).map Grid.toRows)
private def box12134_10_gram230_run0 : Option (Grid 12) := box12134_10_gram230_run0Rows.map Grid.ofRows
private theorem box12134_10_gram230_run0_eq : (box12134_10_gram224_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893)) = box12134_10_gram230_run0 := by decide +kernel

private theorem box12134_10_gram230_run : box12134_10_gram224_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893) = box12134_10_gram230_run0 :=
  box12134_10_gram230_run0_eq

def box12134_10_gram230 : Tree 12 := .close 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893
private theorem box12134_10_gram230_checked : box12134_10_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram224_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram230_run (by decide +kernel)

def box12134_10_gram224 : Tree 12 := .split 0 0x0 9 10 (161990188302143) box12134_10_gram225 box12134_10_gram230
private theorem box12134_10_gram224_checked : box12134_10_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram223_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram224_run box12134_10_gram224_left_eq box12134_10_gram224_right_eq box12134_10_gram225_checked box12134_10_gram230_checked

private def box12134_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram223_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_10_gram231_run0 : Option (Grid 12) := box12134_10_gram231_run0Rows.map Grid.ofRows
private theorem box12134_10_gram231_run0_eq : (box12134_10_gram223_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_10_gram231_run0 := by decide +kernel

private theorem box12134_10_gram231_run : box12134_10_gram223_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_10_gram231_run0 :=
  box12134_10_gram231_run0_eq

private def box12134_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram231_run0 0 0 9 10 (161304361317431) false).map Grid.toRows)
private def box12134_10_gram231_left : Option (Grid 12) := box12134_10_gram231_leftRows.map Grid.ofRows
private theorem box12134_10_gram231_left_eq : splitChild? row12134Orientation.signs box12134_10_gram231_run0 0 0 9 10 (161304361317431) false = box12134_10_gram231_left := by decide +kernel

private def box12134_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram231_run0 0 0 9 10 (161304361317431) true).map Grid.toRows)
private def box12134_10_gram231_right : Option (Grid 12) := box12134_10_gram231_rightRows.map Grid.ofRows
private theorem box12134_10_gram231_right_eq : splitChild? row12134Orientation.signs box12134_10_gram231_run0 0 0 9 10 (161304361317431) true = box12134_10_gram231_right := by decide +kernel

private theorem box12134_10_gram232_run : box12134_10_gram231_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram231_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram231_left

private def box12134_10_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram231_left 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram232_left : Option (Grid 12) := box12134_10_gram232_leftRows.map Grid.ofRows
private theorem box12134_10_gram232_left_eq : splitChild? row12134Orientation.signs box12134_10_gram231_left 0 0 3 9 (139059443395827) false = box12134_10_gram232_left := by decide +kernel

private def box12134_10_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram231_left 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram232_right : Option (Grid 12) := box12134_10_gram232_rightRows.map Grid.ofRows
private theorem box12134_10_gram232_right_eq : splitChild? row12134Orientation.signs box12134_10_gram231_left 0 0 3 9 (139059443395827) true = box12134_10_gram232_right := by decide +kernel

private def box12134_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram232_left.bind (run row12134Orientation.signs 28 0x3041439191a4a130a09490a3a093a07391434031431090a4708487a3a8938493a093a073403190a4a39443104031431040314310403143a9))).map Grid.toRows)
private def box12134_10_gram233_run0 : Option (Grid 12) := box12134_10_gram233_run0Rows.map Grid.ofRows
private theorem box12134_10_gram233_run0_eq : (box12134_10_gram232_left.bind (run row12134Orientation.signs 28 0x3041439191a4a130a09490a3a093a07391434031431090a4708487a3a8938493a093a073403190a4a39443104031431040314310403143a9)) = box12134_10_gram233_run0 := by decide +kernel

private theorem box12134_10_gram233_run : box12134_10_gram232_left.bind (run row12134Orientation.signs 28 0x3041439191a4a130a09490a3a093a07391434031431090a4708487a3a8938493a093a073403190a4a39443104031431040314310403143a9) = box12134_10_gram233_run0 :=
  box12134_10_gram233_run0_eq

def box12134_10_gram233 : Tree 12 := .close 28 0x3041439191a4a130a09490a3a093a07391434031431090a4708487a3a8938493a093a073403190a4a39443104031431040314310403143a9
private theorem box12134_10_gram233_checked : box12134_10_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram232_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram233_run (by decide +kernel)

private def box12134_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram232_right.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_10_gram234_run0 : Option (Grid 12) := box12134_10_gram234_run0Rows.map Grid.ofRows
private theorem box12134_10_gram234_run0_eq : (box12134_10_gram232_right.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_10_gram234_run0 := by decide +kernel

private theorem box12134_10_gram234_run : box12134_10_gram232_right.bind (run row12134Orientation.signs 2 0x81939031) = box12134_10_gram234_run0 :=
  box12134_10_gram234_run0_eq

private def box12134_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram234_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram234_left : Option (Grid 12) := box12134_10_gram234_leftRows.map Grid.ofRows
private theorem box12134_10_gram234_left_eq : splitChild? row12134Orientation.signs box12134_10_gram234_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram234_left := by decide +kernel

private def box12134_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram234_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram234_right : Option (Grid 12) := box12134_10_gram234_rightRows.map Grid.ofRows
private theorem box12134_10_gram234_right_eq : splitChild? row12134Orientation.signs box12134_10_gram234_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram234_right := by decide +kernel

private def box12134_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram234_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893))).map Grid.toRows)
private def box12134_10_gram235_run0 : Option (Grid 12) := box12134_10_gram235_run0Rows.map Grid.ofRows
private theorem box12134_10_gram235_run0_eq : (box12134_10_gram234_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893)) = box12134_10_gram235_run0 := by decide +kernel

private theorem box12134_10_gram235_run : box12134_10_gram234_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893) = box12134_10_gram235_run0 :=
  box12134_10_gram235_run0_eq

private def box12134_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram235_run0 0 0 9 10 (138716529903471) false).map Grid.toRows)
private def box12134_10_gram235_left : Option (Grid 12) := box12134_10_gram235_leftRows.map Grid.ofRows
private theorem box12134_10_gram235_left_eq : splitChild? row12134Orientation.signs box12134_10_gram235_run0 0 0 9 10 (138716529903471) false = box12134_10_gram235_left := by decide +kernel

private def box12134_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram235_run0 0 0 9 10 (138716529903471) true).map Grid.toRows)
private def box12134_10_gram235_right : Option (Grid 12) := box12134_10_gram235_rightRows.map Grid.ofRows
private theorem box12134_10_gram235_right_eq : splitChild? row12134Orientation.signs box12134_10_gram235_run0 0 0 9 10 (138716529903471) true = box12134_10_gram235_right := by decide +kernel

private def box12134_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram235_left.bind (run row12134Orientation.signs 10 0x431040a990a4a094a074403143bab4a943a990a3))).map Grid.toRows)
private def box12134_10_gram236_run0 : Option (Grid 12) := box12134_10_gram236_run0Rows.map Grid.ofRows
private theorem box12134_10_gram236_run0_eq : (box12134_10_gram235_left.bind (run row12134Orientation.signs 10 0x431040a990a4a094a074403143bab4a943a990a3)) = box12134_10_gram236_run0 := by decide +kernel

private theorem box12134_10_gram236_run : box12134_10_gram235_left.bind (run row12134Orientation.signs 10 0x431040a990a4a094a074403143bab4a943a990a3) = box12134_10_gram236_run0 :=
  box12134_10_gram236_run0_eq

def box12134_10_gram236 : Tree 12 := .close 10 0x431040a990a4a094a074403143bab4a943a990a3
private theorem box12134_10_gram236_checked : box12134_10_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram236_run (by decide +kernel)

private def box12134_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram235_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram237_run0 : Option (Grid 12) := box12134_10_gram237_run0Rows.map Grid.ofRows
private theorem box12134_10_gram237_run0_eq : (box12134_10_gram235_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893)) = box12134_10_gram237_run0 := by decide +kernel

private theorem box12134_10_gram237_run : box12134_10_gram235_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893) = box12134_10_gram237_run0 :=
  box12134_10_gram237_run0_eq

def box12134_10_gram237 : Tree 12 := .close 11 0xa09490a3a093a0737081403143bab4a943a987a3a893
private theorem box12134_10_gram237_checked : box12134_10_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram237_run (by decide +kernel)

def box12134_10_gram235 : Tree 12 := .split 5 0xa0737081b3a787a3a893 9 10 (138716529903471) box12134_10_gram236 box12134_10_gram237
private theorem box12134_10_gram235_checked : box12134_10_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram234_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram235_run box12134_10_gram235_left_eq box12134_10_gram235_right_eq box12134_10_gram236_checked box12134_10_gram237_checked

private def box12134_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram234_right.bind (run row12134Orientation.signs 19 0xa09490a3a073a943708140314310a394819340314310a093403143a9439190319174978387a3))).map Grid.toRows)
private def box12134_10_gram238_run0 : Option (Grid 12) := box12134_10_gram238_run0Rows.map Grid.ofRows
private theorem box12134_10_gram238_run0_eq : (box12134_10_gram234_right.bind (run row12134Orientation.signs 19 0xa09490a3a073a943708140314310a394819340314310a093403143a9439190319174978387a3)) = box12134_10_gram238_run0 := by decide +kernel

private theorem box12134_10_gram238_run : box12134_10_gram234_right.bind (run row12134Orientation.signs 19 0xa09490a3a073a943708140314310a394819340314310a093403143a9439190319174978387a3) = box12134_10_gram238_run0 :=
  box12134_10_gram238_run0_eq

def box12134_10_gram238 : Tree 12 := .close 19 0xa09490a3a073a943708140314310a394819340314310a093403143a9439190319174978387a3
private theorem box12134_10_gram238_checked : box12134_10_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram234_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram238_run (by decide +kernel)

def box12134_10_gram234 : Tree 12 := .split 2 0x81939031 3 10 (-47336463770566) box12134_10_gram235 box12134_10_gram238
private theorem box12134_10_gram234_checked : box12134_10_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram232_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram234_run box12134_10_gram234_left_eq box12134_10_gram234_right_eq box12134_10_gram235_checked box12134_10_gram238_checked

def box12134_10_gram232 : Tree 12 := .split 0 0x0 3 9 (139059443395827) box12134_10_gram233 box12134_10_gram234
private theorem box12134_10_gram232_checked : box12134_10_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram231_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram232_run box12134_10_gram232_left_eq box12134_10_gram232_right_eq box12134_10_gram233_checked box12134_10_gram234_checked

private def box12134_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram231_right.bind (run row12134Orientation.signs 32 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a4403195804310509890a4a08140314310a09390414031431040314310819343914031a194917443919731a0859174973197a5a8959174973195ba97a595a491a4a194))).map Grid.toRows)
private def box12134_10_gram239_run0 : Option (Grid 12) := box12134_10_gram239_run0Rows.map Grid.ofRows
private theorem box12134_10_gram239_run0_eq : (box12134_10_gram231_right.bind (run row12134Orientation.signs 32 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a4403195804310509890a4a08140314310a09390414031431040314310819343914031a194917443919731a0859174973197a5a8959174973195ba97a595a491a4a194)) = box12134_10_gram239_run0 := by decide +kernel

private def box12134_10_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram239_run0.bind (run row12134Orientation.signs 32 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a44031))).map Grid.toRows)
private def box12134_10_gram239_run32 : Option (Grid 12) := box12134_10_gram239_run32Rows.map Grid.ofRows
private theorem box12134_10_gram239_run32_eq : (box12134_10_gram239_run0.bind (run row12134Orientation.signs 32 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a44031)) = box12134_10_gram239_run32 := by decide +kernel

private theorem box12134_10_gram239_run : box12134_10_gram231_right.bind (run row12134Orientation.signs 64 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a4403195804310509890a4a08140314310a09390414031431040314310819343914031a194917443919731a0859174973197a5a8959174973195ba97a595a491a4a194) = box12134_10_gram239_run32 :=
  run_from_eq row12134Orientation.signs 32 32 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a4403195804310509890a4a08140314310a09390414031431040314310819343914031a194917443919731a0859174973197a5a8959174973195ba97a595a491a4a194 box12134_10_gram239_run0_eq (box12134_10_gram239_run32_eq)

private def box12134_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram239_run32 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram239_left : Option (Grid 12) := box12134_10_gram239_leftRows.map Grid.ofRows
private theorem box12134_10_gram239_left_eq : splitChild? row12134Orientation.signs box12134_10_gram239_run32 0 0 3 9 (139059443395827) false = box12134_10_gram239_left := by decide +kernel

private def box12134_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram239_run32 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram239_right : Option (Grid 12) := box12134_10_gram239_rightRows.map Grid.ofRows
private theorem box12134_10_gram239_right_eq : splitChild? row12134Orientation.signs box12134_10_gram239_run32 0 0 3 9 (139059443395827) true = box12134_10_gram239_right := by decide +kernel

private def box12134_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram239_left.bind (run row12134Orientation.signs 23 0xa094a983a053905340314390a850431053a995a850a85398a89590a4a094a08480a38493a093a983403195804310))).map Grid.toRows)
private def box12134_10_gram240_run0 : Option (Grid 12) := box12134_10_gram240_run0Rows.map Grid.ofRows
private theorem box12134_10_gram240_run0_eq : (box12134_10_gram239_left.bind (run row12134Orientation.signs 23 0xa094a983a053905340314390a850431053a995a850a85398a89590a4a094a08480a38493a093a983403195804310)) = box12134_10_gram240_run0 := by decide +kernel

private theorem box12134_10_gram240_run : box12134_10_gram239_left.bind (run row12134Orientation.signs 23 0xa094a983a053905340314390a850431053a995a850a85398a89590a4a094a08480a38493a093a983403195804310) = box12134_10_gram240_run0 :=
  box12134_10_gram240_run0_eq

def box12134_10_gram240 : Tree 12 := .close 23 0xa094a983a053905340314390a850431053a995a850a85398a89590a4a094a08480a38493a093a983403195804310
private theorem box12134_10_gram240_checked : box12134_10_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram239_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram240_run (by decide +kernel)

private def box12134_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram239_right.bind (run row12134Orientation.signs 8 0x90a5a09490a3a9834031439095804310))).map Grid.toRows)
private def box12134_10_gram241_run0 : Option (Grid 12) := box12134_10_gram241_run0Rows.map Grid.ofRows
private theorem box12134_10_gram241_run0_eq : (box12134_10_gram239_right.bind (run row12134Orientation.signs 8 0x90a5a09490a3a9834031439095804310)) = box12134_10_gram241_run0 := by decide +kernel

private theorem box12134_10_gram241_run : box12134_10_gram239_right.bind (run row12134Orientation.signs 8 0x90a5a09490a3a9834031439095804310) = box12134_10_gram241_run0 :=
  box12134_10_gram241_run0_eq

def box12134_10_gram241 : Tree 12 := .close 8 0x90a5a09490a3a9834031439095804310
private theorem box12134_10_gram241_checked : box12134_10_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram239_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram241_run (by decide +kernel)

def box12134_10_gram239 : Tree 12 := .split 64 0xa895a085908590a44391a081403195805098a895a08590a4a19491748193439195804310509897a5a895a08590a49174a08140319580431097a5a89590a4403195804310509890a4a08140314310a09390414031431040314310819343914031a194917443919731a0859174973197a5a8959174973195ba97a595a491a4a194 3 9 (139059443395827) box12134_10_gram240 box12134_10_gram241
private theorem box12134_10_gram239_checked : box12134_10_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram231_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram239_run box12134_10_gram239_left_eq box12134_10_gram239_right_eq box12134_10_gram240_checked box12134_10_gram241_checked

def box12134_10_gram231 : Tree 12 := .split 1 0xa983 9 10 (161304361317431) box12134_10_gram232 box12134_10_gram239
private theorem box12134_10_gram231_checked : box12134_10_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram223_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram231_run box12134_10_gram231_left_eq box12134_10_gram231_right_eq box12134_10_gram232_checked box12134_10_gram239_checked

def box12134_10_gram223 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12134_10_gram224 box12134_10_gram231
private theorem box12134_10_gram223_checked : box12134_10_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram222_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram223_run box12134_10_gram223_left_eq box12134_10_gram223_right_eq box12134_10_gram224_checked box12134_10_gram231_checked

private def box12134_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram222_right.bind (run row12134Orientation.signs 4 0x9031539881939183))).map Grid.toRows)
private def box12134_10_gram242_run0 : Option (Grid 12) := box12134_10_gram242_run0Rows.map Grid.ofRows
private theorem box12134_10_gram242_run0_eq : (box12134_10_gram222_right.bind (run row12134Orientation.signs 4 0x9031539881939183)) = box12134_10_gram242_run0 := by decide +kernel

private theorem box12134_10_gram242_run : box12134_10_gram222_right.bind (run row12134Orientation.signs 4 0x9031539881939183) = box12134_10_gram242_run0 :=
  box12134_10_gram242_run0_eq

private def box12134_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram242_run0 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram242_left : Option (Grid 12) := box12134_10_gram242_leftRows.map Grid.ofRows
private theorem box12134_10_gram242_left_eq : splitChild? row12134Orientation.signs box12134_10_gram242_run0 0 0 3 10 (-70267208676881) false = box12134_10_gram242_left := by decide +kernel

private def box12134_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram242_run0 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram242_right : Option (Grid 12) := box12134_10_gram242_rightRows.map Grid.ofRows
private theorem box12134_10_gram242_right_eq : splitChild? row12134Orientation.signs box12134_10_gram242_run0 0 0 3 10 (-70267208676881) true = box12134_10_gram242_right := by decide +kernel

private def box12134_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram242_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983))).map Grid.toRows)
private def box12134_10_gram243_run0 : Option (Grid 12) := box12134_10_gram243_run0Rows.map Grid.ofRows
private theorem box12134_10_gram243_run0_eq : (box12134_10_gram242_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983)) = box12134_10_gram243_run0 := by decide +kernel

private theorem box12134_10_gram243_run : box12134_10_gram242_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983) = box12134_10_gram243_run0 :=
  box12134_10_gram243_run0_eq

private def box12134_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram243_run0 0 0 9 10 (151324207421275) false).map Grid.toRows)
private def box12134_10_gram243_left : Option (Grid 12) := box12134_10_gram243_leftRows.map Grid.ofRows
private theorem box12134_10_gram243_left_eq : splitChild? row12134Orientation.signs box12134_10_gram243_run0 0 0 9 10 (151324207421275) false = box12134_10_gram243_left := by decide +kernel

private def box12134_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram243_run0 0 0 9 10 (151324207421275) true).map Grid.toRows)
private def box12134_10_gram243_right : Option (Grid 12) := box12134_10_gram243_rightRows.map Grid.ofRows
private theorem box12134_10_gram243_right_eq : splitChild? row12134Orientation.signs box12134_10_gram243_run0 0 0 9 10 (151324207421275) true = box12134_10_gram243_right := by decide +kernel

private def box12134_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram243_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram244_run0 : Option (Grid 12) := box12134_10_gram244_run0Rows.map Grid.ofRows
private theorem box12134_10_gram244_run0_eq : (box12134_10_gram243_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram244_run0 := by decide +kernel

private theorem box12134_10_gram244_run : box12134_10_gram243_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram244_run0 :=
  box12134_10_gram244_run0_eq

private def box12134_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram244_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram244_left : Option (Grid 12) := box12134_10_gram244_leftRows.map Grid.ofRows
private theorem box12134_10_gram244_left_eq : splitChild? row12134Orientation.signs box12134_10_gram244_run0 0 0 3 9 (184920933208458) false = box12134_10_gram244_left := by decide +kernel

private def box12134_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram244_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram244_right : Option (Grid 12) := box12134_10_gram244_rightRows.map Grid.ofRows
private theorem box12134_10_gram244_right_eq : splitChild? row12134Orientation.signs box12134_10_gram244_run0 0 0 3 9 (184920933208458) true = box12134_10_gram244_right := by decide +kernel

private def box12134_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram244_left.bind (run row12134Orientation.signs 17 0xa09490a3a073403143ba4398b3a17081847187319031b194a19487a3a89381939183))).map Grid.toRows)
private def box12134_10_gram245_run0 : Option (Grid 12) := box12134_10_gram245_run0Rows.map Grid.ofRows
private theorem box12134_10_gram245_run0_eq : (box12134_10_gram244_left.bind (run row12134Orientation.signs 17 0xa09490a3a073403143ba4398b3a17081847187319031b194a19487a3a89381939183)) = box12134_10_gram245_run0 := by decide +kernel

private theorem box12134_10_gram245_run : box12134_10_gram244_left.bind (run row12134Orientation.signs 17 0xa09490a3a073403143ba4398b3a17081847187319031b194a19487a3a89381939183) = box12134_10_gram245_run0 :=
  box12134_10_gram245_run0_eq

def box12134_10_gram245 : Tree 12 := .close 17 0xa09490a3a073403143ba4398b3a17081847187319031b194a19487a3a89381939183
private theorem box12134_10_gram245_checked : box12134_10_gram245.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram244_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram245_run (by decide +kernel)

private def box12134_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram244_right.bind (run row12134Orientation.signs 8 0x30a1a081a19491a3a8938193a0939183))).map Grid.toRows)
private def box12134_10_gram246_run0 : Option (Grid 12) := box12134_10_gram246_run0Rows.map Grid.ofRows
private theorem box12134_10_gram246_run0_eq : (box12134_10_gram244_right.bind (run row12134Orientation.signs 8 0x30a1a081a19491a3a8938193a0939183)) = box12134_10_gram246_run0 := by decide +kernel

private theorem box12134_10_gram246_run : box12134_10_gram244_right.bind (run row12134Orientation.signs 8 0x30a1a081a19491a3a8938193a0939183) = box12134_10_gram246_run0 :=
  box12134_10_gram246_run0_eq

def box12134_10_gram246 : Tree 12 := .close 8 0x30a1a081a19491a3a8938193a0939183
private theorem box12134_10_gram246_checked : box12134_10_gram246.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram244_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram246_run (by decide +kernel)

def box12134_10_gram244 : Tree 12 := .split 1 0xb4a9 3 9 (184920933208458) box12134_10_gram245 box12134_10_gram246
private theorem box12134_10_gram244_checked : box12134_10_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram243_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram244_run box12134_10_gram244_left_eq box12134_10_gram244_right_eq box12134_10_gram245_checked box12134_10_gram246_checked

private def box12134_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram243_right.bind (run row12134Orientation.signs 10 0x30a1a08181a7a895a19487a395a391a3a893a093))).map Grid.toRows)
private def box12134_10_gram247_run0 : Option (Grid 12) := box12134_10_gram247_run0Rows.map Grid.ofRows
private theorem box12134_10_gram247_run0_eq : (box12134_10_gram243_right.bind (run row12134Orientation.signs 10 0x30a1a08181a7a895a19487a395a391a3a893a093)) = box12134_10_gram247_run0 := by decide +kernel

private theorem box12134_10_gram247_run : box12134_10_gram243_right.bind (run row12134Orientation.signs 10 0x30a1a08181a7a895a19487a395a391a3a893a093) = box12134_10_gram247_run0 :=
  box12134_10_gram247_run0_eq

def box12134_10_gram247 : Tree 12 := .close 10 0x30a1a08181a7a895a19487a395a391a3a893a093
private theorem box12134_10_gram247_checked : box12134_10_gram247.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram243_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram247_run (by decide +kernel)

def box12134_10_gram243 : Tree 12 := .split 5 0xa0737081b3a787a3a983 9 10 (151324207421275) box12134_10_gram244 box12134_10_gram247
private theorem box12134_10_gram243_checked : box12134_10_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram242_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram243_run box12134_10_gram243_left_eq box12134_10_gram243_right_eq box12134_10_gram244_checked box12134_10_gram247_checked

private def box12134_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram242_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_10_gram248_run0 : Option (Grid 12) := box12134_10_gram248_run0Rows.map Grid.ofRows
private theorem box12134_10_gram248_run0_eq : (box12134_10_gram242_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_10_gram248_run0 := by decide +kernel

private theorem box12134_10_gram248_run : box12134_10_gram242_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_10_gram248_run0 :=
  box12134_10_gram248_run0_eq

private def box12134_10_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram248_run0 0 0 9 10 (155478186802074) false).map Grid.toRows)
private def box12134_10_gram248_left : Option (Grid 12) := box12134_10_gram248_leftRows.map Grid.ofRows
private theorem box12134_10_gram248_left_eq : splitChild? row12134Orientation.signs box12134_10_gram248_run0 0 0 9 10 (155478186802074) false = box12134_10_gram248_left := by decide +kernel

private def box12134_10_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram248_run0 0 0 9 10 (155478186802074) true).map Grid.toRows)
private def box12134_10_gram248_right : Option (Grid 12) := box12134_10_gram248_rightRows.map Grid.ofRows
private theorem box12134_10_gram248_right_eq : splitChild? row12134Orientation.signs box12134_10_gram248_run0 0 0 9 10 (155478186802074) true = box12134_10_gram248_right := by decide +kernel

private theorem box12134_10_gram249_run : box12134_10_gram248_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram248_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram248_left

private def box12134_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram248_left 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram249_left : Option (Grid 12) := box12134_10_gram249_leftRows.map Grid.ofRows
private theorem box12134_10_gram249_left_eq : splitChild? row12134Orientation.signs box12134_10_gram248_left 0 0 3 9 (184920933208458) false = box12134_10_gram249_left := by decide +kernel

private def box12134_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram248_left 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram249_right : Option (Grid 12) := box12134_10_gram249_rightRows.map Grid.ofRows
private theorem box12134_10_gram249_right_eq : splitChild? row12134Orientation.signs box12134_10_gram248_left 0 0 3 9 (184920933208458) true = box12134_10_gram249_right := by decide +kernel

private def box12134_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram249_left.bind (run row12134Orientation.signs 2 0xa1949183))).map Grid.toRows)
private def box12134_10_gram250_run0 : Option (Grid 12) := box12134_10_gram250_run0Rows.map Grid.ofRows
private theorem box12134_10_gram250_run0_eq : (box12134_10_gram249_left.bind (run row12134Orientation.signs 2 0xa1949183)) = box12134_10_gram250_run0 := by decide +kernel

private theorem box12134_10_gram250_run : box12134_10_gram249_left.bind (run row12134Orientation.signs 2 0xa1949183) = box12134_10_gram250_run0 :=
  box12134_10_gram250_run0_eq

private def box12134_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram250_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram250_left : Option (Grid 12) := box12134_10_gram250_leftRows.map Grid.ofRows
private theorem box12134_10_gram250_left_eq : splitChild? row12134Orientation.signs box12134_10_gram250_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram250_left := by decide +kernel

private def box12134_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram250_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram250_right : Option (Grid 12) := box12134_10_gram250_rightRows.map Grid.ofRows
private theorem box12134_10_gram250_right_eq : splitChild? row12134Orientation.signs box12134_10_gram250_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram250_right := by decide +kernel

private def box12134_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram250_left.bind (run row12134Orientation.signs 14 0x30a1a081a890a1808193a093903191749783a073708187a381a3a893))).map Grid.toRows)
private def box12134_10_gram251_run0 : Option (Grid 12) := box12134_10_gram251_run0Rows.map Grid.ofRows
private theorem box12134_10_gram251_run0_eq : (box12134_10_gram250_left.bind (run row12134Orientation.signs 14 0x30a1a081a890a1808193a093903191749783a073708187a381a3a893)) = box12134_10_gram251_run0 := by decide +kernel

private theorem box12134_10_gram251_run : box12134_10_gram250_left.bind (run row12134Orientation.signs 14 0x30a1a081a890a1808193a093903191749783a073708187a381a3a893) = box12134_10_gram251_run0 :=
  box12134_10_gram251_run0_eq

def box12134_10_gram251 : Tree 12 := .close 14 0x30a1a081a890a1808193a093903191749783a073708187a381a3a893
private theorem box12134_10_gram251_checked : box12134_10_gram251.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram250_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram251_run (by decide +kernel)

private def box12134_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram250_right.bind (run row12134Orientation.signs 12 0xa320a031a130a0818193a09390319174978387a3a893a073))).map Grid.toRows)
private def box12134_10_gram252_run0 : Option (Grid 12) := box12134_10_gram252_run0Rows.map Grid.ofRows
private theorem box12134_10_gram252_run0_eq : (box12134_10_gram250_right.bind (run row12134Orientation.signs 12 0xa320a031a130a0818193a09390319174978387a3a893a073)) = box12134_10_gram252_run0 := by decide +kernel

private theorem box12134_10_gram252_run : box12134_10_gram250_right.bind (run row12134Orientation.signs 12 0xa320a031a130a0818193a09390319174978387a3a893a073) = box12134_10_gram252_run0 :=
  box12134_10_gram252_run0_eq

def box12134_10_gram252 : Tree 12 := .close 12 0xa320a031a130a0818193a09390319174978387a3a893a073
private theorem box12134_10_gram252_checked : box12134_10_gram252.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram250_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram252_run (by decide +kernel)

def box12134_10_gram250 : Tree 12 := .split 2 0xa1949183 3 10 (-47336463770566) box12134_10_gram251 box12134_10_gram252
private theorem box12134_10_gram250_checked : box12134_10_gram250.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram250_run box12134_10_gram250_left_eq box12134_10_gram250_right_eq box12134_10_gram251_checked box12134_10_gram252_checked

private def box12134_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram249_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183))).map Grid.toRows)
private def box12134_10_gram253_run0 : Option (Grid 12) := box12134_10_gram253_run0Rows.map Grid.ofRows
private theorem box12134_10_gram253_run0_eq : (box12134_10_gram249_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183)) = box12134_10_gram253_run0 := by decide +kernel

private theorem box12134_10_gram253_run : box12134_10_gram249_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183) = box12134_10_gram253_run0 :=
  box12134_10_gram253_run0_eq

def box12134_10_gram253 : Tree 12 := .close 13 0xa320a210a031a04140314310439884a140314398a19481939183
private theorem box12134_10_gram253_checked : box12134_10_gram253.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram249_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram253_run (by decide +kernel)

def box12134_10_gram249 : Tree 12 := .split 0 0x0 3 9 (184920933208458) box12134_10_gram250 box12134_10_gram253
private theorem box12134_10_gram249_checked : box12134_10_gram249.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram248_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram249_run box12134_10_gram249_left_eq box12134_10_gram249_right_eq box12134_10_gram250_checked box12134_10_gram253_checked

private def box12134_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram248_right.bind (run row12134Orientation.signs 25 0xa251a2312130321051a7519721977295a194917451a39783758387a197a5a895a19481a3518395ba53a991a4a894a19492a3))).map Grid.toRows)
private def box12134_10_gram254_run0 : Option (Grid 12) := box12134_10_gram254_run0Rows.map Grid.ofRows
private theorem box12134_10_gram254_run0_eq : (box12134_10_gram248_right.bind (run row12134Orientation.signs 25 0xa251a2312130321051a7519721977295a194917451a39783758387a197a5a895a19481a3518395ba53a991a4a894a19492a3)) = box12134_10_gram254_run0 := by decide +kernel

private theorem box12134_10_gram254_run : box12134_10_gram248_right.bind (run row12134Orientation.signs 25 0xa251a2312130321051a7519721977295a194917451a39783758387a197a5a895a19481a3518395ba53a991a4a894a19492a3) = box12134_10_gram254_run0 :=
  box12134_10_gram254_run0_eq

def box12134_10_gram254 : Tree 12 := .close 25 0xa251a2312130321051a7519721977295a194917451a39783758387a197a5a895a19481a3518395ba53a991a4a894a19492a3
private theorem box12134_10_gram254_checked : box12134_10_gram254.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram248_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram254_run (by decide +kernel)

def box12134_10_gram248 : Tree 12 := .split 1 0xa073 9 10 (155478186802074) box12134_10_gram249 box12134_10_gram254
private theorem box12134_10_gram248_checked : box12134_10_gram248.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram242_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram248_run box12134_10_gram248_left_eq box12134_10_gram248_right_eq box12134_10_gram249_checked box12134_10_gram254_checked

def box12134_10_gram242 : Tree 12 := .split 4 0x9031539881939183 3 10 (-70267208676881) box12134_10_gram243 box12134_10_gram248
private theorem box12134_10_gram242_checked : box12134_10_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram222_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram242_run box12134_10_gram242_left_eq box12134_10_gram242_right_eq box12134_10_gram243_checked box12134_10_gram248_checked

def box12134_10_gram222 : Tree 12 := .split 3 0x95ba91a4a894 3 9 (161990188302143) box12134_10_gram223 box12134_10_gram242
theorem box12134_10_gram222_checked : box12134_10_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram148_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram222_run box12134_10_gram222_left_eq box12134_10_gram222_right_eq box12134_10_gram223_checked box12134_10_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
